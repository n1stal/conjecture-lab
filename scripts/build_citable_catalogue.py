"""Generate stable human and machine indexes from audited seeds and public registry records."""
import argparse
import json
import re
from pathlib import Path
from urllib.parse import quote, urlencode

from check_publication import table_cell
from sync_index_sources import fetch, search, REPOS, ID

ROOT = Path(__file__).resolve().parents[1]
BASE = "https://github.com/n1stal/conjecture-lab"
REGISTRY = ROOT / "docs/public-registry.json"
SEEDS = ROOT / "docs/catalogue-seeds.json"
SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
SHA = re.compile(r"[0-9a-f]{40}")
STATUS = {
    "local_lean_checked": "Lean checked; not registered",
    "hosted_mechanical_pass": "Hosted mechanical verification passed; not registered",
    "filed": "Submitted; not registered",
    "production_mechanical_pass": "Production mechanical verification passed; awaiting editorial review",
    "production_mechanical_pass_review_failed": "Production mechanical verification passed; editorial service failed",
    "registered": "Publicly registered in Palomar",
}
START = "<!-- BEGIN CITABLE CATALOGUE -->"
END = "<!-- END CITABLE CATALOGUE -->"


def dump(obj):
    return json.dumps(obj, ensure_ascii=False, indent=2) + "\n"


def pinned(commit, path=None):
    assert SHA.fullmatch(commit), commit
    return f"{BASE}/{'blob' if path else 'tree'}/{commit}" + ("/" + quote(path, safe="/") if path else "")


def get_public_records():
    records = {}
    for repo in sorted(REPOS):
        for en in search(repo):
            ident, version = en["id"], en["version"]
            assert ID.fullmatch(ident) and type(version) is int and version > 0
            r = fetch(f"entries/{ident}-v{version}.json")
            assert (r["id"], r["version"]) == (ident, version)
            if r["status"] != "registered" or r["source"]["repository"].lower() not in REPOS:
                continue
            src, f, v = r["source"], r["formalization"], r["verification"]
            assert SHA.fullmatch(src["commit"])
            if ident in records and records[ident]["version"] > version:
                continue
            records[ident] = {
                "id": ident, "version": version, "title": r["title"],
                "scope": r["abstract"], "date": r["first_registered_on"],
                "commit": src["commit"], "project": src.get("project_path", ""),
                "solution_path": f["solution_path"], "theorems": f["theorem_names"],
                "sources": [{k: s[k] for k in ("title", "identifier", "location", "relationship") if k in s}
                            for s in r.get("provenance", {}).get("mathematical_sources", [])],
                "lean_toolchain": f["lean_toolchain"],
                "verification_url": f"https://github.com/{v['repository']}/actions/runs/{v['run_id']}",
                "record_url": "https://palomar-registry.org/entry?" + urlencode({"id": ident, "version": version}),
                "record_data": f"https://data.palomar-registry.org/entries/{ident}-v{version}.json",
            }
    assert records, "Empty registry snapshot: refuse to erase existing entries"
    return sorted(records.values(), key=lambda r:r["id"])


def seed_item(s):
    assert SLUG.fullmatch(s["id"]) and SHA.fullmatch(s["commit"])
    assert s["verification"] in STATUS and s["verification"] != "registered"
    assert all(s[k] for k in ("title", "scope", "source", "location", "proof", "lean", "theorems", "date"))
    sources = [{"url": s["source"], "location": s["location"]}, *s.get("additional_sources", [])]
    assert all(src["url"].startswith("https://") and src["location"].strip() for src in sources)
    assert len({src["url"] for src in sources}) == len(sources)
    return {
        "id": s["id"], "title":s["title"], "statement":s["scope"], "kind":s["kind"],
        "original_sources":sources,
        "commit":s["commit"],"project":s["project"],"publication_date":s["date"],
        "proof_url":pinned(s["commit"],"/".join(v for v in (s["project"],s["proof"]) if v)),
        "lean_url":pinned(s["commit"],"/".join(v for v in (s["project"],s["lean"]) if v)),
        "source_url":pinned(s["commit"]), "theorems":s["theorems"],
        "verification_status":s["verification"],
        "preflight_url":f"{BASE}/actions/runs/{s['preflight']}" if s["preflight"] else None,
        "palomar":None, "priority":s["priority"],
    }


def registered_item(r, alias, item=None):
    sources = [{"url":s["identifier"],"title":s.get("title",""),"location":s.get("location",""),
                "relationship":s.get("relationship","")} for s in r["sources"] if s.get("identifier","").startswith("https://")]
    p = alias.get("proof")
    if item is None:
        item={"id":alias.get("id",r["id"].lower()),"title":r["title"],"statement":r["scope"],
              "kind":alias.get("kind","Registered theorem"),"original_sources":sources,
              "proof_url":pinned(r["commit"],p) if p else None,"priority":alias.get("priority",200),
              "publication_date":r["date"],"preflight_url":None}
    else:
        # Only an exact source match can upgrade a candidate. Preserve user-facing scope notes.
        assert item["commit"] == r["commit"]
    item.update(commit=r["commit"],project=r["project"],source_url=pinned(r["commit"]),
                lean_url=pinned(r["commit"],r["solution_path"]), theorems=r["theorems"],
                verification_status="registered",lean_toolchain=r["lean_toolchain"],
                palomar={"id":r["id"],"version":r["version"],"url":r["record_url"],
                         "data":r["record_data"],"registered_on":r["date"],
                         "verification_url":r["verification_url"]})
    return item


def received_citations(seeds, items):
    """Keep earlier edition pins and add only direct papers and encyclopedia references."""
    data = json.loads((ROOT / "docs/received-citations.json").read_text())
    by_result = {key: {c["url"]: c for c in citations}
                 for key, citations in seeds["received_citations"].items()}
    for source in data["sources"]:
        if source["type"] not in ("paper", "manuscript", "encyclopedia"):
            continue
        for key in source["cites"]:
            work = data["works"][key]
            if not work.get("result") or key not in items:
                continue  # The website also indexes preprints and notebooks.
            records = by_result.setdefault(key, {})
            records.setdefault(source["url"], {
                "title": f"{source['title']}, {source['author']}",
                "url": source["url"],
                "verified_on": data["verified_on"],
                "cited_source": source.get("cited_source") or work.get("url") or items[key]["project_page_url"],
                "note": f"{source['location']}. {source['note']}",
            })
    for key, records in by_result.items():
        items[key]["received_citations"] = list(records.values())


def make_items(seeds, registry):
    items = {s["id"]:seed_item(s) for s in seeds["entries"]}
    assert len(items) == len(seeds["entries"])
    for r in registry:
        match=[i for i in items.values() if i["commit"]==r["commit"] and
               set(i["theorems"])==set(r["theorems"])]
        assert len(match)<=1
        item=registered_item(r,seeds["registered_aliases"].get(r["id"],{}),match[0] if match else None)
        assert SLUG.fullmatch(item["id"])
        if item["id"] in items and not match:
            raise ValueError(f"Ambiguous stable result id: {item['id']}")
        items[item["id"]]=item
    for x in items.values():
        x["citation_key"]="nistal"+x["publication_date"][:4]+x["id"].replace("-","")
        x["landing_url"]=f"{BASE}/blob/main/catalogue/{x['id']}.md"
        x["project_page_url"]=f"https://conjectures.nist.al/results/{x['id']}/"
        x["verification_label"]=STATUS[x["verification_status"]]
        x["received_citations"]=[]
        x["statement_credits"]=seeds.get("statement_credits",{}).get(x["id"],[])
        x["prior_versions"]=seeds.get("prior_versions",{}).get(x["id"],[])
        paper = ROOT / "papers" / x["id"]
        pdf, tex = paper / "paper.pdf", paper / "paper.tex"
        assert pdf.is_file() == tex.is_file(), f"Incomplete manuscript: {x['id']}"
        if pdf.is_file():
            x["paper_pdf_url"] = f"{BASE}/blob/main/papers/{x['id']}/paper.pdf"
            x["paper_tex_url"] = f"{BASE}/blob/main/papers/{x['id']}/paper.tex"
    received_citations(seeds, items)
    return sorted(items.values(),key=lambda x:(x["priority"],x["id"]))


def bib(x):
    # Preserve Unicode names in UTF-8 BibTeX; avoid treating mutable branch links as citation targets.
    title=x["title"].replace("{","").replace("}","")
    url=x["palomar"]["url"] if x["palomar"] else x["source_url"]
    return (f"@misc{{{x['citation_key']},\n  author = {{Nistal, Jaime}},\n  title = {{{{{title}}}}},\n"
            f"  year = {{{x['publication_date'][:4]}}},\n  url = {{{url}}},\n  note = {{Conjecture Lab, source commit {x['commit']}; AI-assisted research and Lean formalization with OpenAI Codex}}\n}}")


def row(x):
    title = table_cell(x["title"])
    status = f"[{x['verification_label']}]({x['palomar']['url']})" if x["palomar"] else x["verification_label"]
    paper = f"[PDF](papers/{x['id']}/paper.pdf) · [LaTeX](papers/{x['id']}/paper.tex)" if x.get("paper_pdf_url") else "—"
    return f"| [{title}](catalogue/{x['id']}.md) | {table_cell(x['kind'])} | {status} | {paper} |"


def render_landing(x):
    out=[f"# {x['title']}","","**Jaime Nistal · AI research and formalization: OpenAI Codex**","",
         f"**Scope.** {x['statement']}","",f"**Status:** {x['verification_label']}.",
         "A registry listing is not independent human peer review.","",
         f"**Immutable source:** [`{x['commit']}`]({x['source_url']})","",
         f"- [Lean source]({x['lean_url']})"]
    if x.get("paper_pdf_url"): out.append(f"- [Paper (PDF)](../papers/{x['id']}/paper.pdf) · [LaTeX source](../papers/{x['id']}/paper.tex)")
    if x["proof_url"]: out.append(f"- [Written proof or audit]({x['proof_url']})")
    if x["preflight_url"]:out.append(f"- [Hosted preflight]({x['preflight_url']})")
    if x["palomar"]:out.extend([f"- [Public Palomar record]({x['palomar']['url']})",f"- [Registry verification]({x['palomar']['verification_url']})"])
    out.extend(["","## Original source and attribution"])
    for s in x["original_sources"]:
        label=s.get("title") or s.get("location") or "Original source"
        out.append(f"- [{label}]({s['url']})"+(f" ({s['location']})" if s.get("location") and s["location"]!=label else ""))
    if x["statement_credits"]:
        out.extend(["","## Statement and platform acknowledgements"])
        for c in x["statement_credits"]:
            out.append(f"- [{c['name']}]({c['url']}) — {c['role']}. {c['note']}")
    if x.get("problem_group", x["id"]) != x["id"]:
        out.extend(["", "## Related proofs of the same original problem", f"- [Combined problem record](problems/{x['problem_group']}.md)"])
    if x["prior_versions"]:
        out.extend(["", "## Earlier verified versions"])
        for v in x["prior_versions"]:
            proof = pinned(v["commit"], "/".join(part for part in (v["project"], v["proof"]) if part))
            out.append(f"- {v['title']}: [proof]({proof})" + (f" · [hosted check]({BASE}/actions/runs/{v['preflight']})" if v.get("preflight") else "") + (f" · [paper]({v['paper']})" if v.get("paper") else ""))
    if x["received_citations"]:
        out.extend(["","## External citations received"])
        for c in x["received_citations"]:
            label = "Catalogue record" if c["cited_source"] == x["project_page_url"] else "Original citation target"
            out.append(f"- [{c['title']}]({c['url']}) (verified {c['verified_on']}). {c['note']} [{label}]({c['cited_source']}).")
    out.extend(["","## Lean declarations","",*(f"- `{n}`" for n in x["theorems"]),"","## Cite this result","","```bibtex",bib(x),"```","","[All results](../results-index.md) · [Machine-readable index](../results.json)"])
    return "\n".join(out)+"\n"


def group_items(items, seeds):
    by_id = {x["id"]: x for x in items}
    owner, groups = {}, {}
    for g in seeds.get("problem_groups", []):
        assert SLUG.fullmatch(g["id"]) and len(g["members"]) >= 2
        assert g["id"] not in by_id and g["id"] not in groups
        assert all(i in by_id and i not in owner for i in g["members"])
        for i in g["members"]: owner[i] = g["id"]
        groups[g["id"]] = dict(g)
    result = []
    seen = set()
    for x in items:
        i = x["id"]
        g = owner.get(i, i)
        x["problem_group"] = g
        if g in seen: continue
        seen.add(g)
        result.append(groups.get(g, dict(id=i, title=x["title"], members=[i], scope=x["kind"])))
    assert len({i for g in result for i in g["members"]}) == len(items)
    return result


def group_row(g, by_id):
    if len(g["members"]) == 1: return row(by_id[g["members"][0]])
    xs = [by_id[i] for i in g["members"]]
    statuses = []
    papers = []
    for j, x in enumerate(xs, 1):
        label = x["verification_label"]
        if x["palomar"]: label = f"[{label}]({x['palomar']['url']})"
        statuses.append(f"[Proof {j}](catalogue/{x['id']}.md): {label}")
        if x.get("paper_pdf_url"):
            papers.append(f"[PDF {j}](papers/{x['id']}/paper.pdf) · [LaTeX {j}](papers/{x['id']}/paper.tex)")
    title = table_cell(g["title"])
    return f"| [{title}](catalogue/problems/{g['id']}.md) | {table_cell(g['scope'])} | {'<br>'.join(statuses)} | {'<br>'.join(papers) or '—'} |"


def group_landing(g, by_id):
    out = [f"# {g['title']}", "", f"**Combined scope.** {g['scope']}", "",
           "This is one original problem record; separate proofs and registrations are preserved below for citation and provenance.", ""]
    for x in (by_id[i] for i in g["members"]):
        out += [f"## [{x['title']}](../{x['id']}.md)", "", f"**Proof scope:** {x['statement']}", "",
                f"**Verification:** {x['verification_label']}.", ""]
        if x["palomar"]: out += [f"[Registry record]({x['palomar']['url']})", ""]
        if x.get("paper_pdf_url"): out += [f"[PDF](../../papers/{x['id']}/paper.pdf) · [LaTeX](../../papers/{x['id']}/paper.tex)", ""]
    return "\n".join(out)


def output(items, seeds):
    groups = group_items(items, seeds)
    by_id = {x["id"]: x for x in items}
    data={"schema_version":1,"project":"Conjecture Lab","author":"Jaime Nistal",
          "ai_contribution":"OpenAI Codex (AI research and formalization)",
          "repository":BASE,"license":"Apache-2.0",
          "status_note":"Lean verification and automated registry review are distinct from independent human peer review.",
          "results":items, "problem_groups":groups}
    summary = f"{len(groups)} problem records; {len(items)} verified proof records. These counts include incomplete progress and previously established results, not a count of novel full resolutions. Multiple proofs of the same original conjecture are grouped; partial progress never implies the full problem is solved."
    table="| Original problem or theorem | Scope and progress | Verification | Paper |\n| --- | --- | --- | --- |\n"+"\n".join(group_row(g, by_id) for g in groups)
    by_group = {g["id"]: g for g in groups}
    featured = seeds.get("featured_problems", [])
    assert featured and len({f["id"] for f in featured}) == len(featured)
    assert all(f["id"] in by_group and f["title"] and f["summary"] for f in featured)
    featured_rows = []
    for f in featured:
        g = by_group[f["id"]]
        if len(g["members"]) > 1:
            featured_rows.append(group_row({**g, "title": f["title"], "scope": f["summary"]}, by_id))
            continue
        x = by_id[g["members"][0]]
        # Keep full status in the catalogue, concise status and exact verifier link here.
        status = f"[Palomar registered]({x['palomar']['url']})" if x["palomar"] else (
            f"[Mechanical pass]({x['preflight_url']})" if x["preflight_url"] else x["verification_label"])
        if x["verification_status"] == "production_mechanical_pass_review_failed":
            status += "; editorial unavailable"
        elif x["verification_status"] == "production_mechanical_pass":
            status += "; editorial pending"
        elif x["preflight_url"] and not x["palomar"]:
            status += "; not registered"
        paper = f"[PDF](papers/{x['id']}/paper.pdf) · [LaTeX](papers/{x['id']}/paper.tex)" if x.get("paper_pdf_url") else "—"
        featured_rows.append(f"| [{table_cell(f['title'])}](catalogue/{x['id']}.md) | {table_cell(f['summary'])} | {status} | {paper} |")
    featured_table = "| Selected result | Main mathematical result | Verification | Paper |\n| --- | --- | --- | --- |\n" + "\n".join(featured_rows)
    front = "\n".join([START, "", "## Research catalogue", "",
        f"The [full catalogue](results-index.md) groups {len(items)} proof records by {len(groups)} problems. "
        "It includes partial results and formalizations of earlier work.",
        "", "<details>", "<summary>Browse selected papers and verification records</summary>",
        "", featured_table, "", "</details>", "", END])
    old=(ROOT/"README.md").read_text()
    if START in old:
        before,rest=old.split(START,1); _,after=rest.split(END,1); readme=before+front+after
    else:
        readme=old.replace("<!-- BEGIN GENERATED RESULTS -->",front+"\n\n<!-- BEGIN GENERATED RESULTS -->",1)
    llms="# Conjecture Lab\n\n> Open mathematics research directed by Jaime Nistal, with AI research and Lean formalization by OpenAI Codex. Cite exact pinned results; do not conflate local Lean checks, hosted verification, registry registration, or human peer review.\n\n## Index\n\n- [Canonical structured results]("+BASE+"/blob/main/results.json)\n- [Human catalogue]("+BASE+"/blob/main/results-index.md)\n- [BibTeX]("+BASE+"/blob/main/CITATIONS.bib)\n\n## Results\n\n"
    llms+="\n".join(f"- [{x['title']}]({x['landing_url']}): {x['statement']} Status: {x['verification_label']}." for x in items)+"\n"
    files={"results.json":dump(data),"results-index.md":"# Research results\n\nExact scopes, original sources, permanent source commits and verification status.\n\n"+summary+"\n\n"+table+"\n\n[JSON](results.json) · [BibTeX](CITATIONS.bib) · [Agent index](llms.txt)\n","CITATIONS.bib":"\n\n".join(bib(x) for x in items)+"\n","llms.txt":llms,"README.md":readme}
    files.update({f"catalogue/{x['id']}.md":render_landing(x) for x in items})
    files.update({f"catalogue/problems/{g['id']}.md":group_landing(g, by_id) for g in groups if len(g["members"]) > 1})
    return files


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--refresh-registry",action="store_true")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if args.refresh_registry and args.check:parser.error("choose one mode")
    if args.refresh_registry:REGISTRY.write_text(dump(get_public_records()))
    seeds=json.loads(SEEDS.read_text())
    registry=json.loads(REGISTRY.read_text())
    items=make_items(seeds,registry)
    files=output(items,seeds)
    # JSON is a strict YAML subset; this machine-readable file keeps credits on main,
    # while each proof's submission metadata remains at its immutable source pin.
    files["docs/statement-provenance.yaml"]=dump({"schema":1,"acknowledgements":seeds.get("statement_credits",{})})
    for path,content in files.items():
        p=ROOT/path
        if args.check:
            assert p.is_file() and p.read_text()==content,f"Stale catalogue: {path}"
        else:
            p.parent.mkdir(exist_ok=True,parents=True)
            p.write_text(content)
    print(f"Citable catalogue: {len(json.loads(files['results.json'])['results'])} verified results")

if __name__=="__main__":
    main()
