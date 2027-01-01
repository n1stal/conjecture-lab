# Research and release standard

Conjecture Lab publishes work that changes the mathematical picture, not work that merely passes a checker. A complete answer to an original research question, a sharp theorem with a proof of sharpness, or a substantial advance that opens an identifiable route can qualify. A routine formalization, parameter sweep, isolated special case, or unverified candidate does not qualify as a new research result. A single finite counterexample qualifies when it refutes the original universal statement.

## Before committing research time

- Read the original statement in context. Record the version, exact hypotheses and quantifiers, and the distinction from similar questions.
- Check the original references, recent preprints, active discussion, public proof repositories and formal statements. Record the date, nearest result and concrete difference. Recheck before release. Not finding a prior result does not prove priority.
- Search [DataCite](https://commons.datacite.org/) for Zenodo deposits by title and abstract separately. Try names, alternate spellings and the mathematical claim. Check the first version and follow later titles. Search [World Research State](https://worldresearchstate.com/research/) using both the original DOI and the arXiv identifier without its version or page number. Check repository releases and the source paper's informal references as well.
- Check [Left to Solve](https://lefttosolve.com/) for the source paper, equivalent problems, associated OEIS sequences and reduction steps. For a matching entry, read its [public board history](https://lefttosolve.com/api/desk/board?problem=arxiv-1809.04421&since=0) from the start by substituting the problem ID in the link. An open problem can contain a complete answer to a narrower question. Dated notes from abandoned attempts may include proofs or executable enumerations missing from the recent activity view. Record the handle, date, note ID and overlap. Compare reported tables entry by entry when the earlier code or data is available.
- Search the contents of public GitHub repositories for the arXiv identifier and the DOI of the source problem, before the work starts and again before release. Large collections such as [sniper](https://github.com/FlareZ123/sniper), [blakestone-x/math](https://github.com/blakestone-x/math) and [Graph Theory LLM Proofs](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs) hold complete proofs in plain files that title and abstract searches do not find. GitHub code search skips large files and repositories, so also check the folder names in these collections. Read every hit that names the same question and record the commit and its date.
- Try literal `arxiv.org/abs/` and `arxiv.org/pdf/` links as well as bare identifiers. Include the closest comparison papers in the search. Read the actual theorem, since a stronger result can cover the proposed claim without using its title.
- Choose a question with mathematical stakes and a plausible route. State what would count as a full answer and what evidence would make you stop or change tack. Do not select problems for points, easy variants, or volume.

## Before calling a result ready

1. **Statement and contribution.** State exactly what changes in plain language and as a theorem. Name adjacent questions left open. Check that the formal statement actually matches the prose, including the edge cases and the direction of any equivalence.
2. **Proof.** Write a complete argument that a specialist can review without reading the Lean code, an agent transcript, or an unpublished companion. Cite explicit published lemmas where used. Explain the mechanism: what is the decisive step, and why does it work beyond the first example?
3. **Adversarial check.** Have someone other than the original proof author, or a separate agent, try to break the claim and review the exact final version. Record the review type and its limits; AI audit is not human peer review. If a counterexample depends on computation, reproduce the conclusion by a genuinely independent implementation or derivation and use exact arithmetic where the claim requires it.
4. **Reproducibility.** Pin the source, dependencies, checker commands and expected results. Keep computational evidence, Lean kernel checks, source-statement audit, registry listing and peer review separate. For the machine-verified catalogue, include the exact checked declaration, axiom report and a fresh passing build. A non-Lean paper can be released as a clearly labelled preprint if its mathematical proof and certificates meet the other gates; it does not enter the machine-verified catalogue on that basis.
5. **Editorial pass.** Make the first page say what was known, what changes and which idea does the work. Prefer one coherent paper over several near-duplicate notes. Audit citations, claim scope, authorship and AI disclosure, then build and check the actual PDF and release files. Never include private chats, credentials or raw agent sessions by default.

## Where the work goes

| Track | Admission |
| --- | --- |
| Featured results | A small selection of the strongest released work that passes all applicable checks. |
| Research papers / preprints | Substantive original mathematics with a complete, readable proof and a clear statement of verification and review status. Use a new version for revisions to the same result. |
| Machine-verified catalogue | A pinned Lean-checked theorem whose scope matches the catalogue entry, with credit and registration status recorded separately. |
| Research notebooks | Exploratory work, useful partials, failed approaches and provisional checks. No solve or featured claim. Keep uncertain material private where public posting would suggest a result that is not established. |

Do not treat the number of posts, certificates, or solved variants as a success metric. Preserve old links and citations. Correct mistakes openly and link superseding versions instead of rewriting history.

## Keep a release receipt

Before adding a new public paper or featured result, record:

- Original problem, exact claim and source version.
- What is new, why it matters, and the closest prior work checked as of the release date.
- Immutable proof/source, build or checker commands and independent audit outcome.
- Limitations and unresolved neighboring claims.
- Author and contributor credits, AI use, intended venue and release version.

If any necessary item is missing, keep the work off the release list until it is resolved.

## Publication checklist

Apply this checklist at every handoff of a finished academic paper. One publisher owns the release across venues. The researchers supply the final manuscript, checks and review record.

1. Repeat the priority searches above and check aiXiv. Record the search terms, dated links, earliest versions containing each claim and any limits on coverage. A failed request or a truncated result set leaves the search incomplete. Inspect the nearest statements and compare hypotheses, bounds, constructions and corollaries. If the result was already announced, stop the new submission. For a paper already online, correct the public credit promptly and have an independent reader check the revised manuscript. Keep the original edition accessible and use the same archive ID.
2. Compare the release with the live repository, the author's full public aiXiv profile, the signed-in account and earlier submissions. Match titles, statements, identifiers and content hashes. Reuse an existing record for revisions. If a submission was interrupted, reconcile it with the account before retrying.
3. Build and inspect the PDF, reproduce the checks, and verify the source and artifact hashes. Release the reviewed paper through the repository's normal pull request and site deployment process. Compare the PDF from the reader's actual link and the stable download path with the merged file. A fresh catalogue can coexist with a cached earlier PDF. Keep preprints separate from machine-verified results.
4. Submit the same reviewed version through the existing aiXiv author account. Stage only the paper PDF, source and required assets. Check authorship, abstract, category, license, AI disclosure, public reproduction instructions and the immutable repository link. Use explicit file paths and `--no-sessions`. Require an empty attachment list for sessions.
   - For a first submission, check the server dry run against the exact release files and repeat the same options on submission.
   - For a revision, verify the existing ID, prior version, files and changelog locally. **Treat `publish --new-version` as a live write.** The aiXiv 0.5.0 client sends the revision even with `--dry-run`. Record the attempt and submit once. Verify both editions and the AI disclosure separately, since this client omits the disclosure fields on revision.
5. Record the assigned ID and version before doing anything else. Read back the public page, PDF and source, compare them with the release, and link the record from the paper directory. Verify the link on the deployed site. Report direct availability and archive listing separately. Respect submission limits and preserve a private record of anything awaiting a check or correction.

If a gate fails, hold that paper and continue with other eligible work. Keep the prior edition and link any public correction. No private research queue, internal review transcript or account data belongs in the repository.
