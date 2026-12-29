# A nine-position gap or a missing antibody domain?

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Report](CONJECTURE_REPORT.md) · [Reproduction](reproduce.py) · [Independent Audit](REDTEAM_AUDIT.md) · [Interactive Figure](animations/interactive.html) · [Animation](animations/animation.mp4)

**Result.** Across 41 nonredundant human IgG1 antibody clusters in a vaccine-antigen panel (linked to 817 human IEDB B-cell assays across 31 articles) and 143 nonredundant external antibody clusters declaring the 98-position human IgG1 CH1 constant segment (UniProt P01857 positions 1–98, EU Ala118–Val215), incomplete X-ray diffraction models overwhelmingly confine missing Cα coordinates to the nine-position CH1 A–B (CH1-1) loop `SSKSTSGGT` (positions 14–22, EU Ser131–Thr139; 10/14 = 71.43% vaccine, 51/60 = 85.00% external; 0/11 on intact-Fab `5WCA` solvent-exposed surface-matched decoys), whereas incomplete electron microscopy models predominantly omit the entire 98-residue constant domain (19/19 = 100.0% vaccine, 19/23 = 82.61% external; balanced score 85.71% vaccine and 83.80% external, 95% study-bootstrap CI 74.07–92.18%; unconditional all-model balanced score 69.5% vaccine and 56.1% external reflecting higher X-ray completeness, 47.8% vs 17.9%, Fisher *p* = 0.0050). Across all 38 clustered EM models missing ≥90 CH1 residues, the partner light-chain CL constant domain is co-omitted (at most two boundary coordinates retained), consistent with Fv-only modeling when the Fab elbow is flexible, whereas complete EM models exhibit coarser median resolution consistent with rigid-body template docking. Conjecture: in a future independent sample of incomplete human IgG1 Fab depositions under the same rules, both conditional rates will reach ≥60% with their unweighted mean ≥70%. This is a structural-archive data conjecture with no claim of vaccine efficacy, antibody potency, or clinical outcome.

**Prior work.** Builds on qualitative loop-disorder and constant-domain coverage observations of [Dillon et al. (2008)](https://doi.org/10.1074/jbc.M709988200), [Sela-Culang, Alon and Ofran (2012)](https://doi.org/10.4049/jimmunol.1201493), [Teplyakov et al. (2016)](https://doi.org/10.1080/19420862.2016.1190060), [VCAb](https://doi.org/10.1093/bioadv/vbae137), [Mallet et al. (2025)](https://doi.org/10.1093/bioinformatics/btaf157), and [Kung et al. (2025)](https://doi.org/10.1038/s41467-025-63766-8). Public prior work (10 verified DOIs, 8 PMIDs, zero overlap with the 270-item genome catalog) was audited on 20 December 2026 in [prior_work_audit.md](prior_work_audit.md); priority remains provisional.

**Review and reproducibility.** Jaime Nistal directed the work; OpenAI Codex analyzed the RCSB mmCIF, UniProt, and IEDB records, wrote the code and drafted the manuscript. A fresh independent AI audit by Gemini 4 Neon ([REDTEAM_AUDIT.md](REDTEAM_AUDIT.md)) independently audited and checked 26 raw RCSB mmCIF structures from scratch on Colab (26/26 exact matches), confirmed all citations and IEDB counts, and returned `PASS_WITH_REVISIONS` with eight mandatory fixes (foregrounding 100% CL co-omission & rigid-body docking, recomputing surface decoys on intact `5WCA` Fab rather than isolated CH1, documenting pre-cluster exceptions `27UC` and `9NJ3`, fixing `crowe`/`crowejr` author-group parsing and surname collisions, reporting complete-model disparity and unconditional rates, naming `SSKSTSGGT` / EU numbering, adding era/NCS/full-screen sensitivity checks, and fixing code/interactive-reset/zip hygiene). All eight revisions were applied and re-verified end-to-end on Colab (`reproduce.py`, 66.46 s). This computational conjecture preprint is neither Lean-formalized nor human peer-reviewed.

```sh
tectonic paper.tex
python3 reproduce.py
```

Exact release SHA-256:
```
6e4ff8c70c3dd07350507e4e565c58998d134019c085b5163633decfaca5174a  paper.tex
30d17ce9cc2493ce3468b0a39efbce7fdfee5e8cfde00857154dae9e5d5c0bd1  paper.pdf
bcc171fc9071ef6d045a6c42bccefddd4efadd4ed08e64f79fddab9d8d584e67  reproduce.py
0144acb9b56d908768403f92c66e24281c3a394c7db196669e0b91a5e33e8626  REDTEAM_AUDIT.md
```
