# Conjecture Lab citability blueprint

## 1. Give each paper a crawlable landing page

Extend `scripts/build_citable_catalogue.py` so the website, BibTeX and release metadata use the same paper record. Start with the rank-four inverse Z result if a standalone manuscript is available, amnesiac flooding, and the two Clarisse papers. Keep each existing catalogue ID and give each published PDF version a stable landing URL with the PDF beside it. Store the actual manuscript title, authors, publication date, version, PDF path, archive DOI, source commit and Palomar version independently of the catalogue display title. Existing project-page anchors can link to the new pages.

For example, the Clarisse II.1 manuscript has this title and date in its LaTeX front matter. The proposed URL is illustrative.

```html
<link rel="canonical" href="https://nist.al/projects/conjecture-lab/papers/clarisse-ii1-rank-two/v1/">
<meta name="citation_title" content="The sharp Schmidt-two white-noise bound and a spectral entanglement conjecture">
<meta name="citation_author" content="Jaime Nistal">
<meta name="citation_publication_date" content="2026/12/03">
<meta name="citation_pdf_url" content="https://nist.al/projects/conjecture-lab/papers/clarisse-ii1-rank-two/v1/paper.pdf">
```

Render one `citation_author` tag per author in manuscript order. Add `<meta name="citation_doi" content="VERSION_DOI">` when the DOI resolves and identifies those exact bytes. Include a visible title, author list, date, full abstract, PDF link, and a conventional References section in the PDF. Host a text-searchable PDF at the same directory and serve it publicly with HTTP 200 and `application/pdf`. List landing URLs in `sitemap.xml` and link them from the catalogue using ordinary HTML links. Add journal or proceedings tags for versions with actual venue metadata. Document AI contributions and verification status beside the citation. [Google Scholar inclusion guidelines](https://scholar.google.com/intl/en-US/scholar/inclusion.html)

## 2. Mint a DOI for each major manuscript and archive the software separately

1. Use the Zenodo GitHub integration for versioned releases of the workspace. The integration archives the repository as a software record. Generate a release-level `.zenodo.json` if Zenodo-specific metadata is needed. Zenodo uses that file when both it and `CITATION.cff` exist. [Zenodo release archiving](https://help.zenodo.org/docs/vcs/archive-software/vcs-upload/) · [Zenodo metadata precedence](https://help.zenodo.org/docs/vcs/describe-software/)
2. Deposit each major standalone manuscript as its own Zenodo preprint record with PDF, LaTeX source, Lean replay instructions, exact commit, funding and license where applicable. Reuse existing records after verifying the creator, work and version. Reserve a DOI when the manuscript needs to print its own identifier. Use the version DOI in citations and keep the concept DOI for discovery across versions. Use Zenodo's New version operation for a revised manuscript. [Zenodo DOI versioning](https://zenodo.org/help/versioning)
3. Link supporting Lean software with `IsSupplementedBy` and the software record back with `IsSupplementTo`. Link the paper to its own byte-equivalent public edition with `IsIdenticalTo` when appropriate. Record the versioned Palomar and commit URLs where they document or supplement the preprint. Include resolvable bibliographic references using `References`. Verify the published deposit through the DataCite API and open the DOI landing page. [DataCite related identifiers](https://datacite-metadata-schema.readthedocs.io/en/4.6/properties/relatedidentifier/) · [DataCite public API](https://support.datacite.org/docs/rest-api)

Zenodo registers with DataCite. OpenAlex ingests DataCite and repository metadata, with its own matching and refresh cycle. The Crossref works index primarily covers Crossref deposits and may expose references to DataCite works in citing records. Google Scholar inclusion depends on its crawl and indexing criteria. Test each service independently after publication. [Zenodo DOI registration](https://support.zenodo.org/help/en-gb/18-general/49-why-does-my-zenodo-doi-not-work-with-system-x) · [OpenAlex data sources](https://help.openalex.org/data/how-its-built/) · [Google Scholar inclusion guidelines](https://scholar.google.com/intl/en-US/scholar/inclusion.html)

## 3. Generate citation exports from the same record

- Keep root `CITATION.cff` at version 1.2.0 with `type: software`, the repository URL and actual released software `version`, `date-released` and `doi` when available. Validate it with `cffconvert --validate`. Use `preferred-citation` only when there is an actual lab-wide paper to prefer. Include a human author's ORCID after verifying it. Use the manuscript author byline for paper-level citations and disclose AI contributions in the manuscript metadata and text. [CFF 1.2.0 schema guide](https://github.com/citation-file-format/citation-file-format/blob/main/schema-guide.md)
- Keep the existing `CITATIONS.bib` keys. Generate each `cite.bib` from the paper's title, authors, year and versioned DOI. For a preprint use `@misc` with `howpublished = {Preprint}`, `doi` when minted, a version URL in `url`, and exact commit and Palomar record in `note` when applicable. For a theorem without a DOI, use its versioned Palomar URL or pinned proof permalink. Offer equivalent CSL JSON and link both downloads from the page.
- Render JSON-LD for the manuscript page, with the PDF as an encoding. Add a DOI PropertyValue under `identifier` when assigned. Use `citation` for works that the paper cites. Keep incoming citations in `received_citations`. [Schema.org ScholarlyArticle](https://schema.org/ScholarlyArticle)

```json
{
  "@context": "https://schema.org",
  "@type": "ScholarlyArticle",
  "@id": "https://nist.al/projects/conjecture-lab/papers/clarisse-ii1-rank-two/v1/#article",
  "url": "https://nist.al/projects/conjecture-lab/papers/clarisse-ii1-rank-two/v1/",
  "headline": "The sharp Schmidt-two white-noise bound and a spectral entanglement conjecture",
  "author": {"@type": "Person", "name": "Jaime Nistal"},
  "datePublished": "2026-12-03",
  "version": "1",
  "encoding": {
    "@type": "MediaObject",
    "encodingFormat": "application/pdf",
    "contentUrl": "https://nist.al/projects/conjecture-lab/papers/clarisse-ii1-rank-two/v1/paper.pdf"
  }
}
```

## 4. Publish and monitor

Publish `/llms.txt` with direct links to the catalogue, `results.json`, versioned manuscript pages, `CITATIONS.bib` and the verification policy. Offer those same machine-readable links in the visible catalogue. Treat `llms.txt` as an agent navigation file and make the bibliographic record independently crawlable. [llms.txt proposal](https://llmstxt.org/)

In CI, validate metadata and confirm DOI, commit, PDF and Palomar targets resolve. Verify that HTML, PDF, BibTeX and JSON-LD agree on title, authors and date. For the first release, record the DataCite result and exact-title lookups in OpenAlex and Scholar. Schedule `audit_citations.py` on a monthly run and archive candidate JSON as a CI artifact. Add individual titles, Palomar IDs and paper DOIs with `--term` and `--doi` as they are published. A maintainer can then open the citing evidence and update the seed file with verified mappings.
