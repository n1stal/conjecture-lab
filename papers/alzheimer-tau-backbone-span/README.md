# The KDR arc in the Alzheimer tau fold

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Report](CONJECTURE_REPORT.md) · [Reproduction](reproduce.py) · [Independent Audit](REDTEAM_AUDIT.md) · [Interactive Figure](animations/interactive.html) · [Animation](animations/animation.mp4)

**Result.** Across all 11 matched human brain cryo-EM comparisons of Alzheimer-fold tau assemblies (after removing the reused map 6VI3/EMD-0260), the within-chain Cα centroid span from the 347–349 KDR β-arc to the 368–370 reference is longer in straight filaments (SF) than in paired helical filaments (PHF). The mean shift is +3.525 Å across 9 study groups (two-sided sign-flip p = 0.00390625; BH q = 0.01027 across 1,891 candidate spans; 95% bootstrap CI 3.338–3.705 Å) and +3.555 Å across the 3 depositing laboratory groups (LMB Cambridge, Indiana, UCSF/Gladstone; lab-level two-sided sign-flip p = 0.25). Local density-map registration across 22 primary EMDB maps supports the direction in 11/11 pairs and localizes the change primarily to the KDR β-arc (mean forward CC gain +0.626 at residue 348 versus +0.019 at 369). Because ancestral models imposed PDB 1QRE φ/ψ restraints on 347KDR349 and extra 2₁ screw symmetry on PHFs only, biological inference requires a blinded replication. Conjecture: in at least 9 of the next 10 independent human brain specimens with both assemblies, the SF median span will exceed the PHF median span by at least 2.5 Å (two misses refute the prediction). This is a structural geometry conjecture with no diagnostic or clinical claim.

**Prior work.** [Fitzpatrick et al. (2017)](https://doi.org/10.1038/nature23002) solved the ancestral Alzheimer PHF and SF structures (5O3L/5O3T, 1.2 Å core RMSD) and documented both the 1QRE restraints on 347KDR349 and the PHF-only 2₁ symmetry. [Falcon et al. (2018)](https://doi.org/10.1007/s00401-018-1914-z) established fold conservation across AD cases, [Shi et al. (2021)](https://doi.org/10.1038/s41586-021-03911-7) classified tauopathy folds, and [Sugiyama et al. (2024)](https://doi.org/10.1038/s41598-024-58221-5) compared 5O3L and 5O3T by linking numbers and side-chain orientation concentrated in repeat R3. Public prior work (23 verified DOIs, zero overlap with the 270-item genome catalog) was audited on 20 December 2026 in [prior_work_audit.md](prior_work_audit.md); no matching paired 2.5 Å prospective span prediction surfaced, not a claim of absolute priority.

**Review and reproducibility.** Jaime Nistal directed the work; OpenAI Codex analyzed the public RCSB/EMDB data, wrote the code and drafted the manuscript. A fresh independent AI audit by Claude Opus 5 ([REDTEAM_AUDIT.md](REDTEAM_AUDIT.md)) independently parsed raw mmCIF coordinates from scratch across 41 entries (max deviation 2.8 × 10⁻¹⁴ Å), verified all 23 DOIs and the frozen 253-entry RCSB search, and returned `PASS_WITH_REVISIONS` with ten mandatory fixes (laboratory-level p = 0.25, 9R8 unpublished LMB disclosure, KDR single-landmark localization, 348↔313–315 interface contrast, 1QRE φ/ψ restraints, PHF 2₁ symmetry spread, worst-chain 2.564 Å margin, full 5/6/7 Å density sensitivity, Sugiyama/Falcon audit additions, and end-to-end replay). All ten revisions were implemented, checked, and re-verified byte-for-byte on Colab (`reproduce.py`, 57.68 s across 279 coordinate files and 22 EMDB maps). This computational conjecture preprint is neither Lean-formalized nor human peer-reviewed.

```sh
tectonic paper.tex
python3 reproduce.py
```

Exact release SHA-256:
```
0d6975964856dc175babadaaf7b511e0091cf49e505b3e352923071f52865bfe  paper.tex
af1575da426d1446104c8cdc088c651da58ce09fc808749a46b5a1e350eb6811  paper.pdf
af19b30948c0b7bd7aa77c29636732ebc7d53ab12010c64261728139eaceba51  reproduce.py
9125be252bf2752a4cf40d258145dc192818e1394a4c9f910959b69b1df29a25  REDTEAM_AUDIT.md
```
