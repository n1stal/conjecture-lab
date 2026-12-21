# Half the local staggering

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Report](CONJECTURE_REPORT.md) · [Reproduction](reproduce.py) · [Independent Audit](REDTEAM_AUDIT.md) · [Interactive Explorer](animations/interactive.html) · [Animation](animations/animation.mp4)

**Result.** Using 2,549 experimentally evaluated AME2020 ground-state atomic masses (all extrapolated `#` values excluded; 1,658 complete one-sided stencils), averaging a local three-square odd–even parity contrast with a global $A^{-1/2}$ pairing trend over a smooth symmetry background lowers pooled one-step mass-excess RMSE on 606 held-out heavy nuclei ($Z \ge 68$, $A \ge 42$, $N-Z \ge 5$) from 145.66 keV (single transverse Garvey–Kelson) to 121.25 keV (16.76% reduction; 95% spatial tile bootstrap CI 6.99–24.22%; BH *q* = 0.00733; closer on 323/606 targets, 5.06% median error reduction, with gold $Z=79$ supplying 35.7% of squared-error gain). Three-neighbor published formulas by Fu et al. (127.44 keV) and Jiao (129.09 keV) already meet the 10% threshold against single GK; the half rule's 6.18–7.84 keV margin over them comes entirely from odd-$A$ nuclei, while standard two-sided averaged GK reaches 67.35 keV when outward neighbors are available. On 24 newly experimental AME2026 frontier masses, the half rule scored 154.63 keV versus 224.96 keV for single GK, behind global-only (142.51 keV) and AME2020 `#` extrapolations (148.53 keV). Conjecture (narrowed after observing AME2026): on new measured heavy ground states meeting the one-sided domain cut, the frozen half rule achieves pooled $\mathrm{RMSE}_{\mathrm{half}}/\mathrm{RMSE}_{\mathrm{GK}} \le 0.90$ against single transverse GK; 64 explicit AME2026 gap forecasts are published for experimental falsification.

**Prior work.** Builds on local mass cancellation relations of [Garvey et al. (1969)](https://doi.org/10.1103/RevModPhys.41.S1), [Barea et al. (2008)](https://doi.org/10.1103/PhysRevC.77.041304), [Morales et al. (2009)](https://arxiv.org/pdf/0904.0419), [Stoitsov et al. (2007)](https://arxiv.org/pdf/nucl-th/0611047), [Fu et al. (2011)](https://doi.org/10.1088/1742-6596/403/1/012045), [Cheng et al. (2015)](https://doi.org/10.1103/PhysRevC.91.024314), [Wu, Changizi and Qi (2016)](https://doi.org/10.1103/PhysRevC.93.034334), [Jiao (2018)](https://doi.org/10.1142/S0217732318501560), and [Bentley et al. (2026)](https://arxiv.org/abs/2603.07015), evaluated on [AME2020](https://doi.org/10.1088/1674-1137/abddaf), [NUBASE2020](https://doi.org/10.1088/1674-1137/abddae), and AME2026 data. Public prior work (17 verified DOIs and 6 arXiv IDs, zero overlap with the 270-item genome catalog) was audited on 20 December 2026 in [prior_work_audit.md](prior_work_audit.md); priority remains provisional.

**Review and reproducibility.** Jaime Nistal directed the work; OpenAI Codex analyzed the official IAEA/AMDC mass evaluations, wrote the code and drafted the manuscript. A fresh independent AI audit by Claude Fable 5.2 ([REDTEAM_AUDIT.md](REDTEAM_AUDIT.md)) independently verified the 3×3 stencil algebra, downloaded and hashed all five mass tables, confirmed zero `#` leakage and exact numerical agreement (2,549 / 1,658 / 606; 121.25 / 145.66 / 134.61 / 123.17 keV), verified all 23 references, and returned `PASS_WITH_REVISIONS` with seven mandatory fixes (evaluating Fu 2011 & full odd-$A$ Jiao 2018, adding AME `#` extrapolations, disclosing global-only frontier advantage and post-outcome narrowing, reporting two-sided Barea GK 67.35 keV, reporting win counts/medians/gold concentration/failing strata, fixing `interactive.html` to open on unmeasured ²⁵²Bk at 78,537.41 keV, and five citation/caption fixes). All seven revisions were applied and re-verified on Colab (`reproduce.py`, 11.73 s; 16/16 checksums). This computational conjecture preprint is neither Lean-formalized nor human peer-reviewed.

```sh
tectonic paper.tex
python3 reproduce.py
```

Exact release SHA-256:
```
5c5f311b6c5fbadfdb809e4668056e2ba680401f495d98367844039aaf322792  paper.tex
251789115d81ae7c1e090a9e7d598cf100b91fd905fc189fc4d5fb1453d5394a  paper.pdf
870eb08146a2f0afa222ef05da5cd74db9b9f0620e610f228d10473fbc4f613a  reproduce.py
f2ce7cf4918911576d4f2e587fec2376c4581188a51ab5126bcd3ef7f21ce975  REDTEAM_AUDIT.md
```
