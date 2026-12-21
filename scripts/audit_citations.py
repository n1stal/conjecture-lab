#!/usr/bin/env python3
"""Discover citation candidates. Verify the citing artifact before editing catalogue seeds."""

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.error import HTTPError, URLError
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen
import xml.etree.ElementTree as ET

TERMS = (
    "n1stal/conjecture-lab",
    "RokaSwK/conjecture-lab",
    "nist.al/projects/conjecture-lab",
    "palomar-registry.org",
    "Jaime Nistal",
)
OWNERS = {"n1stal", "rokaswk"}
DOI = re.compile(r"10\.\d{4,9}/[^\s<>]+", re.I)
SHA = re.compile(r"[0-9a-f]{40}")
ATOM = {"a": "http://www.w3.org/2005/Atom"}
SOURCES = ("openalex", "crossref", "zenodo", "arxiv", "github")
PAGE_SIZE = 20


def fetch(url, **params):
    if params:
        url += "?" + urlencode(params)
    agent = "Conjecture Lab citation audit/1.0"
    email = os.getenv("CITATION_AUDIT_EMAIL")
    if email:
        agent += f" (mailto:{email})"
    with urlopen(Request(url, headers={"User-Agent": agent}), timeout=25) as response:
        return response.read()


def gh(endpoint, **params):
    args = ["gh", "api", "-X", "GET", endpoint]
    for key, value in params.items():
        args.extend(("-f", f"{key}={value}"))
    result = subprocess.run(args, capture_output=True, text=True, timeout=30)
    if result.returncode:
        # Keep credentials, private URLs and arbitrary CLI diagnostics out of JSON.
        status = re.search(r"HTTP \d{3}", result.stderr)
        raise RuntimeError(status[0] if status else "gh API request failed")
    return json.loads(result.stdout)


def candidate(title, url, **details):
    return {"title": title, "url": url, **details}


def openalex_works(query, page):
    doi = DOI.fullmatch(query)
    base = "https://api.openalex.org/works"
    auth = {"api_key": os.environ["OPENALEX_API_KEY"]} if os.getenv("OPENALEX_API_KEY") else {}
    if doi:
        try:
            work = json.loads(fetch(f"{base}/https://doi.org/{quote(query, safe='/')}", **auth))
        except HTTPError as exc:
            if exc.code == 404:
                return [], 0, False
            raise
        params = {"filter": "cites:" + work["id"].rsplit("/", 1)[-1]}
    else:
        params = {"search": query}
    data = json.loads(fetch(base, **params, **auth, **{"page": page, "per-page": PAGE_SIZE}))
    rows = [
        candidate(r["display_name"], r.get("doi") or r["id"], index_url=r["id"],
                  graph_target=query if doi else None,
                  authors=[s["author"]["display_name"] for s in r.get("authorships", [])])
        for r in data["results"]
    ]
    return rows, data["meta"]["count"], False


def crossref_works(query, page):
    params = {"query.bibliographic": query, "rows": PAGE_SIZE, "offset": (page - 1) * PAGE_SIZE}
    if os.getenv("CITATION_AUDIT_EMAIL"):
        params["mailto"] = os.environ["CITATION_AUDIT_EMAIL"]
    data = json.loads(fetch("https://api.crossref.org/works", **params))["message"]
    rows = []
    for work in data["items"]:
        refs = [r for r in work.get("reference", []) if query.casefold() in
                json.dumps(r, ensure_ascii=False).casefold()]
        rows.append(candidate((work.get("title") or [""])[0], "https://doi.org/" + work["DOI"],
                              deposited_reference_matches=refs))
    return rows, data["total-results"], False


def zenodo_works(query, page):
    data = json.loads(fetch("https://zenodo.org/api/records", q=f'"{query}"',
                            size=PAGE_SIZE, page=page))["hits"]
    rows = []
    for record in data["hits"]:
        metadata = record["metadata"]
        rows.append(candidate(metadata["title"], record["links"]["self_html"],
                              doi=metadata.get("doi"), concept_id=record.get("conceptrecid"),
                              creators=[c["name"] for c in metadata.get("creators", [])],
                              references=metadata.get("references", []),
                              related_identifiers=metadata.get("related_identifiers", [])))
    return rows, data["total"], False


def arxiv_works(query, page):
    data = ET.fromstring(fetch("https://export.arxiv.org/api/query", search_query=f'all:"{query}"',
                               start=(page - 1) * PAGE_SIZE, max_results=PAGE_SIZE))
    rows = [
        candidate(" ".join(r.findtext("a:title", namespaces=ATOM).split()),
                  r.findtext("a:id", namespaces=ATOM).replace("http://", "https://", 1))
        for r in data.findall("a:entry", ATOM)
    ]
    total = int(data.findtext("{http://a9.com/-/spec/opensearch/1.1/}totalResults"))
    return rows, total, False


def github_files(query, page):
    data = gh("search/code", q=f'"{query}" -user:n1stal -user:RokaSwK',
              per_page=PAGE_SIZE, page=page)
    rows = []
    for match in data["items"]:
        repo = match["repository"]
        name = repo["full_name"]
        owner = repo["owner"]
        if (repo["private"] or owner["login"].casefold() in OWNERS
                or owner["type"] == "Bot" or owner["login"].endswith("[bot]")):
            continue
        revision = match["html_url"].split("/blob/", 1)[-1].split("/", 1)[0]
        if not SHA.fullmatch(revision):
            continue
        permalink = f"https://github.com/{name}/blob/{revision}/{quote(match['path'], safe='/')}"
        rows.append(candidate(name + "/" + match["path"], permalink, repository=name,
                              revision=revision, path=match["path"]))
    return rows, data["total_count"], data["incomplete_results"]


SEARCH = dict(zip(SOURCES, (openalex_works, crossref_works, zenodo_works, arxiv_works, github_files)))


def search(source, queries, max_pages):
    found = {}
    runs = []
    for query in queries:
        run = {"query": query, "pages": 0}
        for page in range(1, max_pages + 1):
            try:
                rows, total, incomplete = SEARCH[source](query, page)
            except (URLError, OSError, ValueError, KeyError, TypeError, ET.ParseError,
                    subprocess.TimeoutExpired, RuntimeError) as exc:
                if isinstance(exc, HTTPError):
                    run["error"] = f"HTTP {exc.code}"
                elif isinstance(exc, RuntimeError):
                    run["error"] = str(exc)
                else:
                    run["error"] = type(exc).__name__
                break
            run.update(pages=page, index_total=total, truncated=(total > page * PAGE_SIZE))
            if incomplete:
                run["index_incomplete"] = True
            for row in rows:
                item = found.setdefault(row["url"], {**row, "matched_queries": []})
                if query not in item["matched_queries"]:
                    item["matched_queries"].append(query)
                if row.get("graph_target"):
                    targets = item.setdefault("graph_targets", [])
                    if row["graph_target"] not in targets:
                        targets.append(row["graph_target"])
            if not run["truncated"]:
                break
        runs.append(run)
    return {"requests": runs, "candidates": sorted(found.values(), key=lambda row: row["url"])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", action="append", choices=SOURCES, help="Repeat to select sources")
    parser.add_argument("--term", action="append", help="Replace the defaults with these exact targets")
    parser.add_argument("--doi", action="append", default=[], help="Add a known Lab DOI as a target")
    parser.add_argument("--pages", type=int, default=1, choices=range(1, 6),
                        help="Maximum 20-result pages per query (default: 1)")
    parser.add_argument("--output", type=Path, help="Candidate JSON destination (default: stdout)")
    args = parser.parse_args()
    dois = [re.sub(r"^https?://(?:dx\.)?doi\.org/", "", doi.strip(), flags=re.I) for doi in args.doi]
    if any(not DOI.fullmatch(doi) or any(c in doi for c in ('"', '?', '#')) for doi in dois):
        parser.error("--doi expects a bare DOI or a doi.org URL")
    if args.term and any(not t.strip() or '"' in t for t in args.term):
        parser.error("--term expects nonempty terms without embedded double quotes")
    queries = list(dict.fromkeys([*(args.term or TERMS), *dois]))
    sources = dict.fromkeys(args.source or SOURCES)
    report = {"generated_at": datetime.now(timezone.utc).isoformat(),
              "status": "candidates_only", "sources": {}}
    for source in sources:
        report["sources"][source] = search(source, queries, args.pages)
    serialized = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.write_text(serialized, encoding="utf-8")
    else:
        sys.stdout.write(serialized)
    return int(any("error" in run for source in report["sources"].values()
                   for run in source["requests"]))


if __name__ == "__main__":
    raise SystemExit(main())
