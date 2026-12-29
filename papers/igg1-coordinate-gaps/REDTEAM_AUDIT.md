# Independent Adversarial Red-Team Scientific Audit — Science Lane 3A (`igg1-coordinate-gaps`)

**Reviewer:** Independent Red-Team Auditor (separate model family from author/generator)  
**Audit Date:** 2026-12-20  
**Target Directory:** `/Users/jaime/.t3/projects/lefttosolve/.run-work/conjecture_lab_science/lane3a_vaccines/`  
**Files Audited:** `CONJECTURE_REPORT.md`, `plain_language.md`, `prior_work_audit.md`, `analysis_decision.md`, `metrics.json`, `panel.json`, `surface.json`, `screen.json`, `data_manifest.json`, `reproduce.py`, `meta.json`, `igg1-coordinate-gaps.zip`, `figures/01_coverage.png`, `figures/02_controls.png`, `animations/interactive.html`, `animations/animation.mp4`, and `../claude_conjectures_270.json`.

---

## Executive Verdict: `PASS_WITH_REVISIONS`

**Bottom Line:** The core empirical observation and computational pipeline are **factually sound and reproducible**—every one of **26 independently fetched RCSB mmCIF files** parsed from scratch matched `panel.json` 100% identically, all **10 cited DOIs / 8 PMIDs / 3 PMCIDs** are real and accurately cited, IEDB counts (`817` B-cell, `0` T-cell) reproduce verbatim, catalog overlap with `claude_conjectures_270.json` is `0/270`, and the primary empirical contrast survives every stress test (including intact-Fab SASA controls, NCS copy-selection changes, author-group de-splitting, and uncurated 129-entry discovery scoring).

However, the manuscript is **NOT ready for publication as-is**. Our adversarial audit uncovered **eight concrete, verifiable defects** spanning a **factual misstatement about 98/98 omissions**, a **major biostructural flaw in the `5WCA` isolated-domain SASA decoy control** (2 of 6 decoys sit on the buried obligate CH1–CL dimer interface), an **inconsistent author-group parsing bug** (`crowe` vs `crowejr` inflating vaccine permutation significance by 2.09×, plus 8 multi-PI surname collisions), **insufficient mechanistic candor** (100% of EM domain-scale misses are Fv-only/VH-only truncations that simultaneously omit the light-chain CL domain, while complete EM models have *worse* resolution consistent with rigid-body template docking), **under-reported selection conditioning** (`47.8%` complete external X-ray vs `17.9%` complete external EM, omitted entirely from `plain_language.md` and `meta.json`), and **minor figure/code/UI issues**. All are cleanly fixable without invalidating the conjecture.

---

## 1. Independent From-Scratch Verification of Raw Primary Data

### 1.1 UniProt `P01857` Sequence & Structural Feature Verification
Independently fetched `https://rest.uniprot.org/uniprotkb/P01857.fasta` and `.json` (`IGHG1_HUMAN`, SV=2, length 399 aa) on Colab (`lts-v2`):

- **Positions `1–98` (`P01857`):**  
  `ASTKGPSVFPLAPSSKSTSGGTAALGCLVKDYFPEPVTVSWNSGALTSGVHTFPAVLQSSGLYSLSSVVTVPSSSLGTQTYICNVNHKPSNTKVDKKV`  
  Confirmed exact human IgG1 **CH1 domain** (`UniProt Region 1–98: CH1`, EU numbering **`Ala118–Val215`**).
- **Positions `14–22` (`P01857`, 1-indexed, target window $W$):**  
  Exact 9-residue sequence is **`SSKSTSGGT`** (EU numbering **`Ser131–Thr139`**)—the **CH1 A–B loop** (also termed the **CH1-1 loop**; UniProt annotates `1–21` as `Disordered` and flanking β-strands at `7–14` and `22–35`).  
  *(Note: `SKSTSGGTA` would be positions `15–23` / EU `132–140`, shifted by +1; the report's `14–22` window matches Dillon et al. 2008's `Ser131–Thr139` exactly.)*
- **Defect noted:** `CONJECTURE_REPORT.md` **never prints the sequence `SSKSTSGGT`, EU numbering `Ser131–Thr139`, or the standard domain/loop name ("CH1 A–B loop" / "CH1-1 loop")** in the main text (only `prior_work_audit.md` mentions `Ser131–Thr139` and `CH1-1 loop`).

### 1.2 Independent From-Scratch RCSB mmCIF Verification (26 PDB Entries)
Without reusing any code from `reproduce.py`, we independently downloaded **26 raw `.cif.gz` files** directly from `https://files.rcsb.org/download/<ID>.cif.gz` spanning all four cells, every vaccine X-ray counterexample, every external EM counterexample, pre-cluster vaccine EM anomalies, 2026 PDB accessions, and the surface-control reference `5WCA`. We independently parsed `_entity_poly.pdbx_seq_one_letter_code_can`, `_entity_poly_seq` (checking for microheterogeneity), `_struct_asym`, `_exptl`, `_refine`, `_em_3d_reconstruction`, and raw `_atom_site` (model 1, `CA`, `occupancy > 0`, lexicographically first `(entity_id, label_asym_id)`), and cross-checked light-chain CL coordinates and NCS copies:

| PDB | Cell / Role | Method | Res (Å) | Year | First Copy `(ent, asym)` | Missing $M$ (`n`) | Light Chain Modeled / Len | Exact Match to `panel.json` |
|---|---|---|---:|---:|---|---|---|:---:|
| `5WCA` | SASA Ref | X-ray | 1.369 | 2017 | `(1, A)` | `[]` (`0`) | `211/213` (full LC) | N/A (ref) |
| `4KVN` | Vac X hit | X-ray | 3.10 | 2013 | `(2, B)` | `[16..21]` (`6`) | `213/215` (full LC) | **Exact** |
| `4UBD` | Vac X hit | X-ray | 3.50 | 2014 | `(3, M)` | `[14..20]` (`7`) | `213/215` (full LC) | **Exact** |
| `5K9O` | Vac X miss | X-ray | 3.387 | 2016 | `(1, A)` | `[1]` (`1`) | `213/219` (full LC) | **Exact** |
| `5KAQ` | Vac X miss | X-ray | 3.514 | 2016 | `(2, C)` | `[1]` (`1`) | `213/214` (full LC) | **Exact** |
| `5GJS` | Vac X miss | X-ray | 2.90 | 2016 | `(4, D)` | `[14..21, 78]` (`9`) | `207/214` (full LC) | **Exact** |
| `7SEM` | Vac X miss | X-ray | 2.20 | 2021 | `(1, A)` | `[15..23, 78, 79]` (`11`) | `204/216` (full LC) | **Exact** |
| `3WHE` | Vac X comp | X-ray | 4.00 | 2013 | `(2, M)` | `[]` (`0`) | `212/220` (full LC) | **Exact** |
| `27RI` | Vac EM hit | EM | 2.77 | 2026 | `(1, A)` | `[1..98]` (`98`) | `107/214` (**VL only**) | **Exact** |
| `27UC` | Vac EM pre | EM | 3.20 | 2026 | `(1, A)` | `[3..98]` (`96`) | `108/211` (**VL only**) | **Exact** |
| `9NJ3` | Vac EM pre | EM | 2.48 | 2025 | `(2, D)` | `[2..98]` (`97`) | `110/217` (**VL only**) | **Exact** |
| `7MPG` | Vac EM pre | EM | 3.40 | 2021 | `(2, D)` | `[15..20]` (`6`) | `213/235` (full LC) | **Exact** |
| `8TQK` | Vac EM hit | EM | 3.20 | 2023 | `(1, A)` | `[1..98]` (`98`) | `105/214` (**VL only**) | **Exact** |
| `8DZW` | Vac EM comp | EM | 2.46 | 2022 | `(3, E)` | `[]` (`0`) | `216/216` (full LC) | **Exact** |
| `4OSU` | Ext X hit | X-ray | 1.87 | 2014 | `(1, A)` | `[15..20]` (`6`) | `212/215` (full LC) | **Exact** |
| `6FY3` | Ext X miss | X-ray | 2.60 | 2018 | `(1, A)` | `48 pos` (`48`) | `202/218` (full LC)* | **Exact** |
| `7Y0V` | Ext X miss | X-ray | 2.48 | 2022 | `(1, A)` | `[98]` (`1`) | `210/213` (full LC) | **Exact** |
| `5MP6` | Ext X miss | X-ray | 1.959 | 2016 | `(1, A)` | `[14..26]` (`13`) | `208/225` (full LC)* | **Exact** |
| `1N8Z` | Ext X comp | X-ray | 2.52 | 2002 | `(2, B)` | `[]` (`0`) | `214/214` (full LC) | **Exact** |
| `8HC6` | Ext EM miss | EM | 4.69 | 2022 | `(2, B)` | `[16..21]` (`6`) | `215/215` (full LC) | **Exact** |
| `9OJ9` | Ext EM miss | EM | 2.50 | 2025 | `(5, E)` | `[15..20]` (`6`) | `213/214` (full LC) | **Exact** |
| `8TJO` | Ext EM miss | EM | 3.61 | 2023 | `(2, C)` | `[16..22, 74..79]` (`13`) | `206/236` (full LC) | **Exact** |
| `9D7H` | Ext EM miss | EM | 3.59 | 2024 | `(4, H)` | `60 pos` (`60`) | `192/229` (full LC) | **Exact** |
| `37YD` | Ext EM hit | EM | 2.63 | 2026 | `(2, AA)` | `[1..98]` (`98`) | `104/236` (**VL only**) | **Exact** |
| `7PC2` | Ext EM hit | EM | 2.80 | 2021 | `(5, M)` | `[1..98]` (`98`) | `98/206` (**VL only**) | **Exact** |
| `9O7H` | Ext EM comp | EM | 4.80 | 2025 | `(3, D)` | `[]` (`0`) | `214/214` (full LC) | **Exact** |

\*In `6FY3` and `5MP6`, the second NCS heavy-chain copy (`D` and `C`, respectively) has **0 missing CH1 residues**! (See Finding 8 below.)

- **Result:** **25/25 panel entries + `5WCA` matched `panel.json` with 0 discrepancies** on chain choice, entity choice, resolution, and gap mask $M$. Zero `_entity_poly_seq` microheterogeneity artifacts and zero `occupancy == 0` CA masking artifacts were detected in any of the 26 entries.
- **Boundary-failure anatomy verified:** In `5K9O` (missing `[1]`), the disorder begins in VH (`label_seq` 120–122 = `V-S-S` elbow linker) and extends 1 residue into CH1 (`pos 1 = Ala118`); in `5KAQ` (same study `PMID 27453470`, McDermott lab), only `Ala118` is missing at the elbow junction. In `7Y0V` (missing `[98]`), C-terminal hinge disorder starts at `pos 98 = Val215` and continues through `EPKSC` (`99–103`).

### 1.3 Independent IEDB & Archive Manifest Verification
- Direct queries to `https://query-api.iedb.org/bcell_search` and `tcell_search` (`NCBITaxon:9606`) across all 42 vaccine PMIDs reproduced **100% identically**: `817` B-cell assay records across `31` articles (`759 Positive`, `39 Positive-Intermediate`, `13 Positive-Low`, `4 Positive-High`, `2 Negative`, `54` PDB IDs) and `0` T-cell records.
- SHA-256 checksums for `screen.json`, `panel.json`, `surface.json`, and `claude_conjectures_270.json` all verified; `igg1-coordinate-gaps.zip` is byte-for-byte identical to all 15 files on disk; all relative Markdown links resolve; `EXTERNAL_IDS` (`540`) is verified disjoint from `DISCOVERY_IDS` (`662`) and strictly sorted in ascending SHA-256 order (`6NMU: 004d6eb5...` to `9IB3: 7bf27024...`). The single dropped external exact match (`209 -> 208`) is `5K9J` (`PMID 27453470`, shared with vaccine entries `5K9K`/`5K9O`/`5K9Q`/`5KAQ`).

---

## 2. Independent Statistical Recomputation

Recomputing directly from `panel.json`:

- **Table 1 & Primary Scores:** Every count, rate, balanced score (`85.7143%` vaccine, `83.8043%` external), exact marginal binomial CI (`[41.90, 91.61]%`, `[82.35, 100.00]%`, `[73.43, 92.90]%`, `[61.22, 95.05]%`), and median resolution matches `metrics.json` and `CONJECTURE_REPORT.md` to reported precision.
- **Table 2 (Adversarial Controls) & Prose Checks:** Every one of the 12 Table 2 rows, family-omission scores (`90.00%`, `81.82%`, `87.50%`, `85.71%`), within-family matched pairs (`11` pairs, `86.36%`), `has_pmid` (`84.62%` / `84.01%`), `external_new_groups` (`40/47` X, `14/18` EM, `81.44%`), and IEDB direct-linked subset (`23` clusters, `9/13` X, `4/4` EM, `84.62%`) matches `metrics.json` exactly.
- **Table 3 (Exact Randomization, Sign Tests & BH-FDR):** Multivariate hypergeometric enumeration (`comb(l,i)*comb(b,j)*comb(o,e-i-j)` over `comb(n,e)`), paired sign tests, and 10-test Benjamini–Hochberg `q`-values match `metrics.json` to `0.000e+00` max difference.
- **Minor reproducibility note (order dependence):** `reproduce.py`'s `cluster()` emits representatives in `connected_components` label order rather than sorted by `pdb`. Consequently, re-running `bootstrap()` (same seed `41071`) or `linear_sum_assignment()` directly from `panel.json` (sorted by `pdb`) produces tiny Monte Carlo CI shifts (`[74.07, 92.18]%` vs `[73.85, 92.24]%` for external study bootstrap) and swaps equal-cost ties in `external.matched`/`recent` (with identical `favorable=19/9`, `p`, and balanced score). Sorting `cluster()` output by `pdb` makes the pipeline strictly order-invariant.

---

## 3. Substantive Red-Team Findings & Flaws

### Finding 1 (CRITICAL — Mechanistic Honesty): 100% of EM Domain-Scale Misses Are Fv-Only / VH-Only Truncations (Light-Chain CL Also Omitted), While Complete EM Models Are Lower-Resolution Template Dockings
We audited light-chain constant domain (CL) coordinate coverage across **every single EM `blank` entry** in `panel.json`:
- **Clustered representatives (`38/38` = 100%):** All `19/19` Vaccine EM `blank` models and `17/19` External EM `blank` models contain a canonical human $\kappa/\lambda$ CL sequence in `_entity_poly` with **`0` CL C$\alpha$ coordinates modeled**. The remaining `2/19` External EM `blank` models also omit CL: `8H3M` declares a full-length `449 aa` IgG1 heavy chain with only `30` VH residues (`27–112`) and no light chain deposited; `8TNI` (bispecific Fab) models only VL (`1–121` of `353 aa`) and VH (`1–144` of `247 aa`).
- **Pre-cluster records (`60/60` = 100%):** Including all unselected EM `blank` records (`13` Vaccine + `9` External), **not a single EM `blank` deposition in the entire 274-record panel models CL while omitting CH1**.
- **When EM *does* build CH1, it shows the exact same `14–22` loop gap as X-ray:** Look at the non-blank incomplete EM models (`7MPG` `[15..20]`, `8HC6` `[16..21]`, `9OJ9` `[15..20]`, `8TJO` `[16..22, 74..79]`)—all model full CL (`206–215 aa`) and exhibit the exact same `14–22` CH1 A–B loop omission seen in X-ray!
- **Resolution inversion in complete EM models (smoking gun for template docking):**
  - Vaccine EM: **complete** models (`n=3`) have *worse* median resolution (**3.40 Å**) than **incomplete** models (`n=19`, **3.04 Å**).
  - External EM: **complete** models (`n=5`, including `9O7H` at **4.80 Å**, plus pre-cluster `6E5P` at **8.80 Å**!) have *worse* median resolution (**3.60 Å**) than **incomplete** models (`n=23`, **3.27 Å**).
  - Why? High-resolution single-particle cryo-EM refinements focus masks on the antigen + Fv interface because **Fab elbow-angle flexibility** averages out the constant module (`CH1–CL`); depositors routinely **truncate the atomic coordinate file to Fv-only while retaining the full expressed Fab construct in `_entity_poly`**. Conversely, lower-resolution EM studies often rigid-body dock a complete crystal/AlphaFold Fab model into low-res map density (producing 0 gaps).
- **Natural same-antibody X-ray vs EM pairs inside `panel.json`:** We found **12 exact-VH-hash antibodies** (`6` Vaccine, `6` External) solved by *both* methods—e.g., RSV F antibody D25 (`4JHW` X-ray 3.60 Å: `0` missing vs `27RI` EM 2.77 Å: `98` missing) and `4JPV` (X-ray 2.827 Å: `7` missing in `14–22`) vs `7PC2`/`9BIO` (EM 2.80/2.83 Å: `98` missing). Even at **equal or better nominal resolution for the exact same antibody**, EM drops `CH1+CL` entirely.
- **Critique of manuscript:** `CONJECTURE_REPORT.md` never explicitly names **Fv-only truncation**, **simultaneous CL omission**, **Fab elbow flexibility**, or the **complete-EM resolution inversion**—burying generic caveats in Limitations. Without stating this upfront in the Executive Summary and Discussion, the title (*"A nine-position gap or a missing antibody domain?"*) over-mystifies a well-understood cryo-EM modeling/deposition convention.

### Finding 2 (CRITICAL — Major Structural Flaw in Surface Decoy Control): Isolated-CH1 SASA Exposes the Buried Obligate CH1–CL Dimer Interface, and 5/6 Decoys Are Rigid β-Sheet Patches
`reproduce.py` computes Shrake–Rupley SASA on the **isolated CH1 domain** of `5WCA` (`coords(inspect_id('5WCA'))[0][-1]`), deleting the light chain (`B`/`L`, CL) and VH domain. Because CH1 is an **obligate heterodimer with CL**, stripping CL falsely exposes the packed CH1–CL interface! Independently recomputing Shrake–Rupley SASA, partner contacts (<4.5 Å), Cα B-factors, and centroid distances on **intact `5WCA` Fab (chains A+B)**:

| Patch (`5WCA` CH1) | Iso SASA (Å²) | Intact Fab SASA (Å²) | % Buried by Fab | Proj Area (Å²) | Mean Cα B (Å²) | Dist to Ctr (Å) | Partner Contacts | X-ray Any-Miss (Vac / Ext) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Target `14–22` (A–B loop)** | **702.23** | **601.35** | **14.4%** | **58.33** | **40.18** | **18.44** | **3/9** | **12/14 / 59/60** |
| Decoy 1 `[53..59, 62, 63]` | 704.53 | **426.66** | **39.4%** | 61.43 | 13.54 | 14.55 | **7/9 (CL)** | 0/14 / 0/60 |
| Decoy 2 `[4, 5, 86, 88..93]` | 694.99 | 626.99 | 9.8% | 61.99 | 14.42 | 15.29 | 2/9 (VH) | 0/14 / 0/60 |
| Decoy 3 `[4, 5, 87..93]` | 655.30 | 587.30 | 10.4% | 60.14 | 14.56 | 15.50 | 2/9 (VH) | 0/14 / 0/60 |
| **Decoy 4 `[72..80]` (E–F loop)** | **671.26** | **658.46** | **1.9%** | **62.33** | **29.87** | **18.24** | **0/9** | **2/14 / 4/60** |
| Decoy 5 `[54..59, 61..63]` | 642.93 | **446.71** | **30.5%** | 61.19 | 13.78 | 15.81 | **6/9 (CL)** | 0/14 / 0/60 |
| Decoy 6 `[3, 4, 33, 86, 88, 89, 91..93]` | 757.12 | 641.87 | 15.2% | 62.61 | 14.00 | 15.76 | 4/9 (VH) | 0/14 / 0/60 |

*(For reference, `5WCA` CH1 Cα B-factor median = `15.37 Å²`, mean = `18.96 Å²`.)*

Three concrete flaws emerge:
1. **Invalid buried interface decoys:** Decoys 1 and 5 have `7/9` and `6/9` residues directly contacting the CL light chain, losing `39.4%` and `30.5%` of their exposed area in the real Fab (`426.7` and `446.7 Å²`—**26–29% below** the target's `601.4 Å²`, violating the paper's own ±10% SASA tolerance).
2. **Rigid β-sheet decoys vs protruding flexible loop:** 5 of 6 decoys (1, 2, 3, 5, 6) are multi-strand β-sheet patches `2.6–3.9 Å` closer to the domain centroid with rigid crystal B-factors (`13.5–14.6 Å²`, ~2.8–3.0× lower than `40.2 Å²` for `14–22`). Only **Decoy 4 (`[72..80]`, the CH1 E–F loop)** is a genuinely solvent-exposed protruding loop (`1.9%` buried, `B = 29.9 Å²`, `18.24 Å` from centroid)—and **it actually IS the #2 most frequently gapped region** (`2/14` Vaccine X-ray: `5GJS`, `7SEM`; `4/60` External X-ray: `4IOF`, `5XXY`, `8VWE`, `6FY3`; plus External EM `8TJO`). It scored `0.0%` solely because strict subset scoring ($M \subseteq \text{decoy}$) requires *zero* missingness in `14–22`, and whenever the E–F loop is disordered, the even-more-flexible A–B loop (`14–22`) is already missing too.
3. **Single-arm negative control plotted on a two-arm metric (`50.00%` / `41.30%`):** Because the EM arm (`100%` / `82.61%`) is held fixed and not randomized, a `0.00%` X-ray decoy rate appears as **`50%` and `41%`** in Table 2 and Figure 2.
- **Silver lining / fixability:** When we independently re-ran the patch search on **intact `5WCA` Fab SASA** (`target = 601.35 Å²`, `area = 58.33 Å²`), we found **11 genuinely exposed patches** (closest match `[74..82]`, SASA `618.49 Å²`, area `59.07 Å²`), and **all 11 still yield `0.00%` under $M \subseteq \text{patch}$** (`max any-missing = 14.3%` Vac / `6.7%` Ext). Recomputing `surface.json` on the intact Fab fixes the biostructural error while preserving the negative control.

### Finding 3 (MAJOR — Factual Inaccuracy in Main Text): The "All 98 of 98" Claim Is False Before Clustering
- `CONJECTURE_REPORT.md` line 61: *"Every model meeting the 90-position criterion actually lacked all 98 Cα coordinates."*
- `CONJECTURE_REPORT.md` line 117: *"The observed domain-scale cases all lose 98 of 98 positions."*
- **Contradiction in `panel.json`:** Before clustering, **two vaccine EM models** satisfy `|M| >= 90` without losing all 98 positions:
  - `27UC` (RSV F, EM, 3.20 Å, `selected=False`): misses **96/98** (`[3..98]`; positions 1 and 2 are modeled with B-factors `214.72` and `206.51`).
  - `9NJ3` (HA, EM, 2.48 Å, `selected=False`): misses **97/98** (`[2..98]`; position 1 is modeled).
  - Indeed, `metrics.json` itself records `vaccine.before_cluster.EM: blank = 32, omitted = 30` (and `local = 1` from `7MPG`).
- **Fix:** Qualify lines 61 and 117 accurately as **"Every clustered representative meeting the 90-position criterion..."** and disclose the two pre-cluster `96–97/98` boundary cases (`27UC`, `9NJ3`).

### Finding 4 (MAJOR — Code Bug & Statistical Error): Author-Group Splitting (`crowe` vs `crowejr`) and 8 Multi-PI Surname Collisions
- In `reproduce.py` line 169: `group = re.sub('[^a-z]', '', z['author'].lower().split(',')[0]) or 'unattributed'`.
- This splits James E. Crowe Jr. into **two separate groups** in the primary Vaccine analysis:
  - `crowe` (`Crowe, J.E.`): `5TPN` (X-ray, 3.141 Å, hit)
  - `crowejr` (`Crowe Jr., J.E.`): `8TQK` (EM, 3.20 Å, hit; plus `8DZW` complete)
- Remarkably, the author caught this exact bug for the post-hoc `external_new_groups` check (`reproduce.py` line 286, `.removesuffix('jr')`, and line 83 of `CONJECTURE_REPORT.md`), **yet failed to fix `collect()` itself!**
- **Impact:** Merging `crowe` and `crowejr` reduces Vaccine incomplete author groups from **`23` to `22`**, reduces `one_per_group` EM count from `11` to `10` (since `5TPN` at `3.141 Å` beats `8TQK` at `3.20 Å`), keeps `one_per_group` balanced score at `91.67%` (`10/12` X, `10/10` EM), and **increases `vaccine_group_permutation` p-value by 2.09×**—from **`7.3960×10⁻⁷`** (`1 / 1,352,078`) to **`1.5464×10⁻⁶`** (`1 / 646,646`), also shifting the BH `q`-value!
- **8 Surname Collisions:** Stripping initials merges distinct PIs with common surnames across **8 groups**: `chen` (`Chen, B.` / `Chen, X.`), `gao` (`Gao, F.` / `Gao, Y.`), `liu` (`Liu, H.` / `Liu, L.J.`), `tang` (`Tang, W.J.` / `Tang, X.`—falsely collapsing External X-ray `4IOF` and External EM `8HC6` into one lab!), `wu` (`Wu, X.` / `Wu, Y.`), `yang` (`Yang, B.` / `Yang, X.`), `zhou` (`Zhou, L.` / `Zhou, T.`), and `zhu` (`Zhu, J.` / `Zhu, Y.`). Normalizing to `(surname_no_suffix, first_initial)` fixes both the split and all 8 collisions.

### Finding 5 (MAJOR — Conditioning on $M \ne \varnothing$ & Missing Context in Summaries): Complete-Model Disparity (`47.8%` vs `17.9%`) Is Under-Reported
- In the External panel, **47.8% (`55/115`)** of X-ray clusters are **completely intact** ($M = \varnothing$) compared to only **17.9% (`5/28`)** of EM clusters (**two-sided Fisher exact $p = 0.00496$**). In Vaccine, `26.3%` (`5/19`) X-ray vs `13.6%` (`3/22`) EM are complete ($p = 0.436$).
- Consequently, conditioning on $M \ne \varnothing$ nearly doubles the X-ray local-gap rate in the external panel:
  - **Unconditional** X-ray local-only rate: `51/115 = 44.3%` (Vaccine: `10/19 = 52.6%`).
  - **Unconditional** EM blank rate: `19/28 = 67.9%` (Vaccine: `19/22 = 86.4%`).
  - **Unconditional** balanced mean: **`56.1%`** External (`69.5%` Vaccine), versus conditional **`83.8%`** (`85.7%`).
- **Reporting gap:** While Table 1 includes the `Complete` column, `CONJECTURE_REPORT.md` line 61 discusses unconditional *blank* rates (`19/22` vs `0/19`; `19/28` vs `0/115`) without ever quoting the unconditional *local* rates or the `47.8%` vs `17.9%` completeness gap. Worse, **`plain_language.md`** (paragraph 5), **`meta.json` (`citation_abstract`)**, and **`figures/01_coverage.png`** completely omit the external complete-model counts (`55` X-ray and `5` EM)!

### Finding 6 (MODERATE — Confounding & Diagnostic Overstatement): Era Shift (6.5–7.5 Years), Shared Labs (`25.9%`), and Post-Selection Vaccine CV AUC = `1.000`
1. **Severe era shift between methods:** Incomplete X-ray clusters have median deposition year **`2016.5`** in *both* panels (`2013–2025` Vaccine; `2006–2025` External) versus **`2024.0`** (Vaccine) and **`2023.0`** (External; **23/23 deposited in `2021–2026`**) for incomplete EM clusters—a **6.5–7.5 year** era gap! This is why ±3-year matching collapses Vaccine to just **4 pairs** (`p = 0.125`, non-significant) and External to **10 pairs** (`p = 0.0039`). Deposition-year medians should be reported alongside resolution medians.
2. **Shared lab concentration in External panel:** `37/143` (`25.9%`) of selected External clusters belong to 7 last-author groups already in the discovery set (`kwong` 20, `mascola` 6, `wilson` 5, `zhou` 3, `chen` 1, `connors` 1, `kanekiyo` 1). The author's `external_new_groups` sensitivity check (`81.44%`, `40/47` X, `14/18` EM) appropriately shows the result holds without them, but the `25.9%` overlap fraction itself should be stated transparently.
3. **Post-selection inflation of Vaccine LOGO CV (`AUC = 1.000`) & resolution baseline artifact (`AUC = 0.299`):** In the discovery Vaccine panel, the 3-level feature `score = I(|M|>=90) - I(M<=W)` was defined *after* observing discovery outcomes where 100% of EM reps have `score = +1` and 0% of X-ray reps have `score = +1`. Thus `AUC = 1.000` on Vaccine is a trivial post-selection tautology, not out-of-sample generalization (only External `AUC = 0.900` is out-of-panel). Meanwhile, the resolution comparator's `AUC = 0.299` (<0.5) on Vaccine is a classic small-sample leave-one-group-out class-prior-shift artifact when a feature is uninformative (incomplete Vaccine X-ray and EM have nearly identical resolutions: mean `3.09 ± 0.47 Å` vs `3.20 ± 0.57 Å`; even LOGO Logistic Regression gives `AUC = 0.132`).

### Finding 7 (MODERATE — Manual Curation Transparency): Excluded 63 Discovery Exact Matches Contain Two X-Ray Fv-Only Blanks (`4R8W`, `6II8`)
We audited all **63 excluded exact-match discovery entries** (`129 - 66`) directly on Colab:
- **Reassuring robustness check:** Scoring **all 129 unclustered discovery exact matches** (with zero manual exclusions) gives **`85.67%`** balanced (`37/46 = 80.43%` X-ray, `40/44 = 90.91%` EM), virtually identical to the curated 66 (`85.98%` unclustered: `15/20 = 75.00%` X-ray, `32/33 = 96.97%` EM). Thus manual curation did **not** cherry-pick or artificially inflate the discovery balanced score.
- **Important nuance currently hidden:** The excluded nonseasonal H7 HA crystal complexes contain **two genuine X-ray Fv-only blanks**—`4R8W` (2.795 Å, H7 HA + Fab CT149, `97/98` missing, VL-only LC `1–110/216`) and `6II8` (3.32 Å, H7 HA + Fab L4B-18, `98/98` missing, VL-only LC `1–107/213`)—plus `3` excluded EM local-only structures (`8VUE`, `9MML`, `9MMV`). Reporting the full 129-entry sensitivity check and acknowledging that Fv-only truncation occasionally occurs in X-ray crystals too (`4R8W`, `6II8`) eliminates any suspicion of post-hoc curation bias.

### Finding 8 (MODERATE — Within-Deposition NCS Copy Heterogeneity): 21 of 274 X-Ray Structures Have Copies in Different Categories
Auditing all matching CH1 chains across all 274 depositions revealed **21 X-ray structures** where NCS copies in the same asymmetric unit fall into different gap categories—including dramatic examples like `6FY3` (chain `A`: `48` missing vs chain `D`: **`0` missing**), `5MP6` (chain `A`: `13` missing vs chain `C`: **`0` missing**), `8GPK` (`A`: `0` vs `C`: `46`), `3C09` (`B`: `6` vs `E`: `28`), and `6OUS` (`4, 6, 0, 5, 12, 5`).
- **Sensitivity verification:** Re-scoring clustered representatives under alternative copy-selection rules shows the headline result is **robust**:
  - Lexicographically first copy (author): Vaccine **`85.71%`** (`10/14`, `19/19`) | External **`83.80%`** (`51/60`, `19/23`).
  - Most-complete copy (`fewest_missing`): Vaccine **`84.62%`** (`9/13`, `19/19`) | External **`85.16%`** (`50/57`, `19/23`).
  - Least-complete copy (`most_missing`): Vaccine **`83.33%`** (`10/15`, `19/19`) | External **`81.88%`** (`56/69`, `19/23`).
- Reporting this NCS copy-selection sensitivity check directly strengthens the methodology and illustrates crystal-packing dependence of local X-ray gaps!

---

## 4. Prior-Work, Citation & Catalog Audit

### 4.1 Independent Verification of Every Cited DOI, PMID, and PMCID
All **10 DOIs**, **8 PMIDs**, and **3 PMCIDs** cited across `CONJECTURE_REPORT.md` and `prior_work_audit.md` were independently verified via Crossref REST API and Europe PMC REST API:

| Citation | DOI / ID Verified | Status |
|---|---|---|
| Sela-Culang, Alon & Ofran (2012), *J. Immunol.* | `10.4049/jimmunol.1201493` · PMID `23066154` | **Verified** |
| Teplyakov et al. (2016), *mAbs* | `10.1080/19420862.2016.1190060` · `PMC4968113` | **Verified** |
| Dillon et al. (2008), *J. Biol. Chem.* | `10.1074/jbc.M709988200` · PMID `18339626` · `PMC3259628` | **Verified** (confirmed `Ser131–Thr139` IgG1 CH1 disorder) |
| Davies et al. (2023), *Mol. Immunol.* | `10.1016/j.molimm.2023.05.006` · PMID `37267832` | **Verified** |
| Guo et al. (2024), *Bioinformatics Advances* (VCAb) | `10.1093/bioadv/vbae137` · PMID `39399372` | **Verified** |
| Mallet et al. (2025), *Bioinformatics* (CrAI) | `10.1093/bioinformatics/btaf157` · PMID `40203077` | **Verified** |
| Mallet et al. (2025) Correction | `10.1093/bioinformatics/btaf369` · PMID `40613660` | **Verified** |
| Kung et al. (2025), *Nature Communications* | `10.1038/s41467-025-63766-8` · PMID `41027970` · `PMC12484979` | **Verified** |
| Sudhamsu (2025), *Structural Dynamics* (abstract) | `10.1063/4.0000613` | **Verified** (correctly distinguished as meeting abstract) |
| Pintilie et al. (2020), *Nature Methods* (Q-scores) | `10.1038/s41592-020-0731-1` · PMID `32042190` | **Verified** (minor: legacy URL `/pubmed/32042190/` in `prior_work_audit.md`) |

- **Novelty assessment:** Accurate and commendably restrained. Prior work qualitatively documented both the CH1 A–B loop disorder in crystals (`Dillon 2008`, `Sela-Culang 2012`, `Teplyakov 2016`) and constant-domain omission in cryo-EM (`Mallet 2025`, `Kung 2025`), and `VCAb` tracks constant-domain coverage, but no screened paper published this exact conditional gap-shape forecast across matched X-ray and cryo-EM panels.
- **Catalog overlap (`claude_conjectures_270.json`):** Verified all `270` entries (`SHA-256: 830ee261d75e19a70643e9977a160f000cc2d3035b5d391e44ad400f83aa4fb1`). **0/270 (0%) overlap.**

---

## 5. Visual, Interactive & Code Hygiene Inspection

- **`figures/01_coverage.png`:** High-resolution, clean, readable, accurate counts. **Defects:** Omits complete-model counts (`5`, `3`, `55`, `5`) from panel headers (masking the `47.8%` vs `17.9%` completeness gap); dotted vertical brackets at `14–22` have low contrast over the solid blue EM strips in panels B & D.
- **`figures/02_controls.png`:** Clean visual hierarchy. **Defects:** (1) Plots `Surface controls` at **`50%` / `41%`** without showing that the X-ray decoy arm is **`0%`** while the EM arm was left unrandomized; (2) Plots Vaccine `Matched year + resolution` at **`100%`** with no sample-size annotation (`n = 4 pairs`, `p = 0.125`, non-significant!), visually over-emphasizing an underpowered check; (3) Rounds dot labels to integers (`86%`, `85%`, `41%`) without noting rounding relative to Table 2 (`85.71%`, `84.62%`, `41.30%`).
- **`animations/interactive.html`:** Verified embedded gap arrays match `panel.json` 100% identically (`14`, `19`, `60`, `23`). **Minor UI bug:** Clicking the `"Return to 14–22"` button also resets `family.selectedIndex = 0` (jumping away from External panel back to Vaccine panel). Also omits complete-model counts in the footer/header.
- **`animations/animation.mp4`:** 10 s / 200 frames verified; smooth, crisp, accurate counts, clear disclaimer. No defects.
- **`reproduce.py`:** Clean and self-contained, but contains 5 fixable code defects:
  1. Line 18: pins `imageio-ffmpeg==0.6.0` instead of `0.8.2` reported in `metrics.json` and `CONJECTURE_REPORT.md` line 137.
  2. Line 77: checks `_refine.ls_d_res_high` before `_em_3d_reconstruction.resolution` even for EM records (harmless here—verified all 20 EM records carrying both fields have identical values—but fragile for future depositions where refinement and FSC resolutions differ).
  3. Line 107–129: isolated-CH1 SASA on `5WCA` omits CL and VH (Finding 2).
  4. Line 169: `group` regex fails to strip `jr` (`crowe` vs `crowejr`) and omits first initial (8 PI collisions; Finding 4).
  5. Line 139: `cluster()` should sort returned representatives by `r['pdb']` so bootstrap and assignment tie-breaking are deterministic relative to `panel.json`. (Also line 318: `terminal_trim` leaves `omitted` checked against `== 98` after trimming to 94 residues.)

---

## 6. Mandatory Revisions Before Publication (`PASS_WITH_REVISIONS`)

The following **8 concrete fixes** are **mandatory** before publishing to `github.com/n1stal/conjecture-lab`:

1. **Foreground the Fv-only truncation & template-docking mechanism (`CONJECTURE_REPORT.md`, `plain_language.md`, `meta.json`):** Explicitly report that **100% (`38/38` clustered, `60/60` pre-cluster)** of EM domain-scale misses simultaneously omit the light-chain CL domain (i.e., Fv-only/VH-only atomic model truncations driven by Fab elbow flexibility and focused refinement while declaring full Fab sequences in `_entity_poly`), note that complete EM models have *worse* median resolution (`3.40 Å` / `3.60 Å`, consistent with rigid-body template docking), and note that the few EM models that build CH1 (`7MPG`, `8HC6`, `9OJ9`, `8TJO`) reproduce the same `14–22` loop gap.
2. **Recompute `5WCA` surface controls on the intact Fab (including CL + VH) and clarify the single-arm control (`reproduce.py`, `surface.json`, `metrics.json`, `CONJECTURE_REPORT.md`, `figures/02_controls.png`):** Fix `exposed()`/`match()` to compute SASA on the intact `5WCA` Fab (eliminating the buried CH1–CL interface decoys `Decoy 1` and `Decoy 5`), note that rigid β-sheet patches differ in B-factor/protrusion from the A–B loop (`40.2 Å²`) while the protruding E–F loop (`[72..80]`) shows secondary gaps (`2/14`, `4/60`) masked by strict subset scoring, and label the control explicitly with its X-ray arm (`0.00%` X-ray decoy; `50.00%` / `41.30%` combined with fixed EM arm) in both Table 2 and Figure 2.
3. **Correct the inaccurate "all 98 of 98" statements (`CONJECTURE_REPORT.md` lines 61 & 117):** Change *"Every model meeting the 90-position criterion..."* / *"The observed domain-scale cases all lose 98 of 98 positions"* to **"Every clustered representative..."**, and explicitly cite the two pre-cluster `96–97/98` EM cases (`27UC`, `9NJ3`).
4. **Fix author-group normalization in `collect()` and recompute group-level statistics (`reproduce.py`, `metrics.json`, `CONJECTURE_REPORT.md`):** Normalize suffixes (`jr`, `sr`, `ii`, `iii`) and include first initial (e.g. `crowe_j`, `tang_w` vs `tang_x`) in `collect()` so `Crowe, J.E.` and `Crowe Jr., J.E.` are not split (correcting Vaccine group count `23 -> 22` and `vaccine_group_permutation` `p = 7.40×10⁻⁷ -> 1.55×10⁻⁶`, plus BH `q`-values) and the 8 distinct-PI surname collisions are resolved.
5. **Report complete-model disparities and unconditional rates transparently across all artifacts (`CONJECTURE_REPORT.md`, `plain_language.md`, `meta.json`, `figures/01_coverage.png`):** State the `47.8%` (`55/115`) vs `17.9%` (`5/28`) external completeness gap (`Fisher p = 0.0050`) and unconditional local-gap rates (`44.3%` external X-ray, `52.6%` vaccine X-ray; unconditional balanced `56.1%` / `69.5%`) in prose, add complete-model counts to `plain_language.md`, `meta.json` (`citation_abstract`), and `figures/01_coverage.png` panel headers.
6. **Identify the biological sequence & numbering in the main report (`CONJECTURE_REPORT.md`):** State explicitly that P01857 `1–98` is the human IgG1 **CH1 domain** (EU `Ala118–Val215`) and positions `14–22` are **`SSKSTSGGT`** (EU **`Ser131–Thr139`**, the **CH1 A–B / CH1-1 loop**).
7. **Report era confounding, post-selection CV caveat, NCS copy sensitivity, and full-129 discovery transparency (`CONJECTURE_REPORT.md`, `figures/02_controls.png`):**
   - Report median deposition years by method (`2016.5` X-ray vs `2024.0`/`2023.0` EM) and annotate pair counts (`n = 13/21`, `n = 4/10`, marking Vaccine `n = 4, p = 0.125`) on Figure 2.
   - Explicitly caveat that Vaccine LOGO CV `AUC = 1.000` reflects post-selection of the 3-level feature on the discovery set (whereas External `AUC = 0.900` is out-of-panel), and note the `25.9%` (`37/143`) shared-lab fraction in External.
   - Add one sentence reporting robustness to NCS copy selection (`fewest_missing`: `84.62%`/`85.16%`; `most_missing`: `83.33%`/`81.88%`) and full unclustered 129-entry discovery scoring (`85.67%`, noting the 2 excluded H7 HA X-ray Fv-only blanks `4R8W`/`6II8`).
8. **Code, URL, UI & archive hygiene (`reproduce.py`, `animations/interactive.html`, `prior_work_audit.md`, `igg1-coordinate-gaps.zip`):**
   - Fix `reproduce.py` line 18 (`imageio-ffmpeg==0.8.2`), line 77 (method-specific resolution field lookup), and `cluster()` deterministic PDB sorting.
   - Fix `interactive.html` `"Return to 14–22"` button so it does not reset the selected panel dropdown.
   - Fix legacy PubMed URL in `prior_work_audit.md` line 23 (`/pubmed/32042190/` -> `/32042190/`).
   - Re-run `reproduce.py`, update `CONJECTURE_REPORT.md`/`meta.json`/`metrics.json`/`data_manifest.json`, and rebuild `igg1-coordinate-gaps.zip` so all checksums and archive files match cleanly.

---

**Audit Scripts Executed (Scratch — outside lane directory):**
- Local full statistical, manifest, HTML, zip, and catalog audit (`local_audit.py`, `cross_check_numbers.py`, `doi_audit.py`).
- Independent Colab (`lts-v2`) from-scratch UniProt + 26-PDB RCSB mmCIF + intact-Fab `5WCA` SASA + full-274 CL/NCS/author forensic audit (`colab_independent_audit.py`, `colab_deep_probe.py`, `colab_4pdb_check.py`).
