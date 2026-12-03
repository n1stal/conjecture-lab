# Research and publication policy

1. Pin the primary statement and version, including every hypothesis. Record exact computations and incomplete arguments privately, not as public results.
2. Search for prior resolutions before working and again before publishing. Check primary literature, updated preprints, reference chains, problem databases, Lean repositories, and issue threads. Search alternate names and mathematically equivalent statements. Record the date and what sources were checked.
3. Cite and credit prior results, including independently rediscovered ones. A new proof of a known theorem must say what is new about the proof, not claim the theorem was open. If priority remains unclear, say so; a search cannot prove that no proof exists.
4. Machine-check the **exact public statement** in Lean, without `sorry`, custom axioms, or trust shortcuts. A finite witness or a conditional lemma does not justify publishing a general claim. A separate reviewer must compare the theorem declaration to the prose and source hypotheses.
5. Register each approved result with its Lean declarations and source audit, then run the publication gate. Publish only the reviewed scope. Keep draft branches local or private. The [Davis–Astra catalogue](https://github.com/1337isnot1337/solved-conjectures) inspired the research/publication separation.

## Publish a result

1. Add a directory under `results/` and a matching entry in the [publication registry](../results/registry.json). Choose a result kind that describes what the proof settles. The separate `disposition` field records the prior-work finding.
2. For a research result, point `landing` to its README. Lead with the claim, hypotheses and scope. Set `proof` to the written proof’s filename. Link that file, the Lean source, `audit.md` and [reproduction instructions](verification.md). Name every registered Lean declaration. For a known baseline, the audit can serve as its landing page.
3. Import the proof through the default `Proofs` target and run the [full verification](verification.md). Every research entry appears on the front page. Set `featured` to control its position. CI regenerates the views before checking them, and the index workflow commits generated changes on `main`.
4. The index workflow refreshes Palomar and the public `results/*`, `palomar/preflight-*` and `verification/*` branch inventory on relevant main-branch pushes, hourly and on manual dispatch. It lists registered work from the current repository and its historical RokaSwK name. Link the versioned entry from any corresponding result page and update the [filing queue](palomar-queue.md) when the source commit and project path match.

## Living open research

Use one [public notebook](../research/README.md) per original open problem. Record dated arguments, exact assumptions, partial verification, failed routes and unresolved steps. These notes are kept separate from verified results and do not count as full resolutions; preserve them even if the work stalls. New manuscript or registry promotion follows only after source-faithful full resolution, priority audit and independent verification. Contact authors only exceptionally, based on documented prior attempts, centrality, age and citations, substantial whole-problem impact, and a concise mathematical explanation. No automated author outreach.
