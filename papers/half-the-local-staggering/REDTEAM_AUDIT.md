# Red-team audit: Science Lane 4, `half-the-local-staggering`

Independent adversarial review, 2026-12-20. Nothing in the author's files was edited. This file is the only thing written to the lane directory.

Audited versions (SHA-256 prefixes): `CONJECTURE_REPORT.md` 02f1ebe2613880d7, `plain_language.md` fab160f22c2272e1, `prior_work_audit.md` 41d56f4f5a846578, `meta.json` 81a86818dbb00cf4, `metrics.json` b8259904ee2f6e5e, `data_manifest.json` 4ff2c8bad650de2f, `reproduce.py` cb51e2b248d2e3aa, `figures/chart.png` fad17d3b8feca145, `figures/tests.png` ff601072ca1216de, `figures/transfer.png` 23e298f43abe4c98, `animations/interactive.html` 6b977d3941444dba, `animations/animation.mp4` 30bee3be96866a41.

## Bottom line

**Verdict: PASS_WITH_REVISIONS, seven mandatory fixes (section 8).**

The numbers are clean. I rebuilt every headline figure from the raw IAEA tables with my own code, on Colab and locally, and found no arithmetic, sign, parsing or leakage error. AME2026 is a real release and no estimated (`#`) mass is used anywhere as an input. All 17 DOIs and 6 arXiv identifiers resolve to the stated papers, and the equations attributed to them are there.

What needs fixing is what the paper leaves out, and how the surviving conjecture is framed:

1. **Two published comparators that the paper cites were never run.** Fu et al. (2011) and the odd-A equation of Jiao (2018) are fixed-coefficient formulas that need three neighbours, not eight. On the 606 heavy holdout targets they score **127.44** and **129.09 keV** against the half rule's 121.25. Both already clear the conjecture's 10% bar against single Garvey–Kelson (ratios 0.875 and 0.886), and both beat the paper's own "smooth" and "global only" controls. The retained conjecture therefore does not separate the half rule from formulas published in 2011 and 2018.
2. **On the 24 masses measured after the rule's data, the half rule ranks behind every comparator that has a global parity term, and behind AME2020's own extrapolated values** (154.63 keV against 136.46 to 152.85). In that test and in the retrospective 2016 → 2020 hindcast, dropping the local term entirely gave a lower error than the half rule. The title names the ingredient that did not help at the measurement frontier, and the text never says so in words.
3. **The 17% headline is a tail effect.** The half rule is the closer of the two on 323 of the 606 heavy targets (53%), and the median error improves by 5%. One element, gold, with 4% of the targets, supplies 36% of the pooled gain. The manuscript reports the per-target win count where it is favourable (17 of 24) and not here.
4. **The interactive page shows different forecast numbers from the report** (252Bk: 78,556.4 keV there, 78,537.41 keV in the report), and opens on a "forecast" for 136Sn that AME2026 has already measured.

None of this is fatal. No stated number is wrong, the manuscript is unusually candid about its own negative results, and each fix is an added row, an added sentence, or a regenerated file.

## 1. Scope and method

I treated every number in the manuscript as unverified and tried to break it from five directions.

| Attack | What I did |
| --- | --- |
| Algebra | Expanded the rule by hand into its nine mass coefficients and compared with the stated matrix, then checked the closed form against the weight-matrix form on all 1,658 stencils. |
| Independent recomputation | Wrote a new script from scratch (own fixed-width parsers, own stencil builder, own least-squares fits, own block bootstrap, an exact rather than Monte Carlo sign-flip test). It shares no code with `reproduce.py`. |
| Two execution environments | Ran that script on Colab (`colab_sci.py run --session lts-v2`, remote files under `/content/conjecture_lab_science/lane4_redteam/`) and locally. The Colab run lost its connection once on the shared session, was retried automatically by the wrapper, and exited 0. I did not stop or modify the session. The two runs agree on all 932 reported values with zero differences. |
| Data provenance | Downloaded all five mass tables myself from `www-nds.iaea.org` (from my machine and from the Colab VM) and the 2026 tables again from the AMDC primary site, and compared hashes. |
| Reproducibility | Re-ran the author's `reproduce.py` in an empty directory on a different platform (macOS arm64, Python 3.14.9, numpy 2.5.5) and diffed its outputs against the shipped files. |
| Prior work | Resolved every DOI through Crossref and every arXiv identifier through the arXiv API, downloaded the six open-access PDFs, and read the cited equations and tables. |
| Comparators | Added the comparators a hostile referee would ask for: published formulas, AME's own extrapolations, the two-sided GK average, and equal-support variants. |
| Media | Inspected all three figures at full resolution, sampled frames from the animation, read the interactive page's script, and ran the author's own UI test. |

## 2. What survived the attack

Everything in this section was reproduced independently and matches the manuscript.

### 2.1 Algebra and sign conventions

The mass part of "observed minus predicted" is D00 − ¼C = D00 − ¼D11 + ⅛D10 + ⅛D01. Expanding the four unit differences gives, entry by entry (rows i, columns j):

| | j = 0 | j = 1 | j = 2 |
| --- | --- | --- | --- |
| i = 0 | 1 | −7/8 | −1/8 |
| i = 1 | −7/8 | +1/2 | +3/8 |
| i = 2 | −1/8 | +3/8 | −1/4 |

This is the stated W exactly. Every row and column sums to zero, the squared norm is 101/32, and the prediction weights (−W off the target) sum to 1. The GK vector is correct and has squared norm 6. D00 equals the unit proton–neutron double difference at (Z+1, N) in the positive-binding convention, so the sign (−1)^(A+1) is right. The "why half" derivation (C/2 = u) is right. The largest difference between the closed-form rule and the weight-matrix form over all 1,658 stencils is 5.8 × 10⁻¹¹ keV. In the code, the `np.diff` layout, the design matrix, and the error sign (prediction minus evaluation) are all consistent with the text.

One geometric point in the author's favour: inside a one-sided 3 × 3 block, the transverse relation is the only six-mass Garvey–Kelson relation that contains the target. The longitudinal relation does not fit. So "single transverse GK" is the only GK prediction available from the same footprint, not a cherry-picked weak one.

### 2.2 Data provenance and the AME2026 question

| File | My download matches the pinned SHA-256 |
| --- | --- |
| `mass_1.mas20.txt` | yes (e8599c6d…) |
| `nubase_4.mas20.txt` | yes (1585a5ee…) |
| `mass16.txt` | yes (2167f57a…) |
| `mass_1.mas26.txt` | yes (475e2b8e…) |
| `nubase_1.mas26.txt` | yes (ba2a259f…) |
| `covariance.zip` | yes (34683516…) |

AME2026 is genuine. Four independent lines of evidence: the file header is dated 24 Oct 2026 and cites Chinese Physics C 50, 120002/120003; the copies on the AMDC primary site (`amdc.impcas.ac.cn/masstables/Ame2026/`) are byte-identical to the IAEA mirror; both DOIs are registered at Crossref (10.1088/1674-1137/aebceb and aebced); and the AME2026 values for 65Cr, 74Ni, 88As, 104Y, 106Zr, 133In, 152Ce and 170Dy agree with the individual measurements tabulated in Bentley et al. (arXiv:2603.07015, Table V).

### 2.3 Parsing, counts and `#` leakage

| Quantity | Manuscript | Mine |
| --- | --- | --- |
| AME2020 rows / estimated / eligible | 3,558 / 1,008 / 2,549 | same |
| NUBASE2020 rows / ground states | 5,843 / 3,558 | same |
| AME2026 rows / estimated / eligible | 3,723 / 1,036 / 2,686 | same |
| AME2016 rows | 3,436 | same (2,497 eligible by my count; the manuscript does not state this) |
| Complete stencils / development / buffer / heavy | 1,658 / 1,007 / 45 / 606 | same |
| Distinct masses used | 2,112 | same |
| Target ranges | Z 15–98, N 24–156, A 42–254 | same |

The AME-eligible and NUBASE-eligible sets are identical in both editions. Development stencils (inputs up to Z = 67) and heavy stencils (Z ≥ 68) share no raw mass.

Leakage checks, all passed: none of the 1,658 scored stencils contains a `#` value; all 62 forecast targets are `#` in AME2020; all of their inputs are experimental in AME2020; all 24 scored temporal targets are experimental with positive uncertainty in both 2026 tables; the 64 current forecasts use only eligible 2026 inputs.

### 2.4 Headline errors (keV)

| Model | Heavy RMSE, manuscript | Heavy RMSE, mine |
| --- | --- | --- |
| Frozen half rule | 121.25 | 121.2518 |
| Transverse GK | 145.66 | 145.6615 |
| Smooth curve | 134.61 | 134.6066 |
| Calibrated diagonal | 123.17 | 123.1657 |
| Three squares | 140.61 | 140.6117 |
| Global parity only | 133.71 | 133.7057 |
| Local parity only | 127.50 | 127.4972 |
| Contrast refit | 120.73 | 120.7302 |
| Unrestricted four-term | 121.22 | 121.2184 |

Development RMSEs, MAEs, biases and fitted coefficients (1.063904, 1444.109782, 0.253085 and 64,648.345717, −99,018.240408, 3,059.244296) also match. Reduction against GK: 16.7578%.

### 2.5 Statistics

| Comparison (heavy, 28 tiles) | Manuscript | Mine (independent RNG, exact sign-flip p) |
| --- | --- | --- |
| vs GK | 24.41 keV, 8.86 to 40.36, p 0.0044, 18 tiles | 24.41, 8.79 to 40.43, p 0.00426, 18 tiles |
| vs smooth | 13.35, 5.12 to 23.50, p 0.0021 | 13.35, 5.11 to 23.52, p 0.00210 |
| vs diagonal | 1.91, −2.61 to 6.40, p 0.424 | 1.91, −2.69 to 6.45, p 0.4235 |
| vs global only | 12.45, 4.85 to 21.81, p 0.0018 | 12.45, 4.86 to 21.84, p 0.00173 |
| vs local only | 6.25, −0.59 to 12.20, p 0.124 | 6.25, −0.54 to 12.20, p 0.122 |

My p-values come from enumerating all 2²⁸ sign assignments, so they carry no Monte Carlo error. The coarser 8 × 12 tiling, the seven Z-band blocks, the nine disjoint-support subsets (7 of 9 won), the shuffle null (0 of 5,000 permutations at or below the observed RMSE), the three-row noise table, the 271.86 keV development 90th percentile and its 96.4% / 91.7% coverage all reproduce.

I looked for a statistical fallacy in the pooled GK comparison and did not find one. In pooled RMSE the half rule does beat a single transverse GK prediction in the heavy interior, under three different blockings. How that gain is distributed across targets is a separate matter (F5). The manuscript already states the two real weaknesses: the tile sign count alone is not significant (18 of 28, p = 0.185), and the interval crosses the 10% target. My bootstrap puts the probability of a reduction of at least 10% at 0.91.

### 2.6 Everything else that reproduced

- Blocked refits, rectangles and strips: all eight RMSEs match.
- Recursive islands: 1,218 patches, 10,962 occurrences, 1,635 distinct targets, 303.79 against 382.14, the heavy tie 299.25 against 299.11, and all five depth rows.
- Parity, precision and shell subset tables: every cell.
- Covariance check: 848,253 rows, 99 covered stencils (the same set), medians 3.8984 and 4.4099 keV, and the reversal on the 19 heavy cases (151.75 against 139.79 unweighted; 152.95 against 140.47 weighted).
- Edition transfer: 62 gaps, 24 newly experimental (6 heavy), 154.63 / 224.96 / 141.70 / 152.85, 17 of 24 closer than GK; hindcast 164.43 / 284.02 / 133.53 / 222.73 on 11 cases; 643-case repeat 117.62 against 144.47; below A = 42, 438.15 against 554.35.
- Forecasts: 64 gaps (25 heavy); the five-row table including 252Bk at 78,537.41 keV with 12.39 and 22.36 keV input uncertainties.
- AIC and BIC rows spot-checked by hand.
- Shipped CSVs against my recomputation: `experimental.csv` exact; `one_step.csv` within 1.3 × 10⁻⁹ keV; `predictions.csv`, `forecasts_2026.csv`, `temporal_2026.csv` within 5 × 10⁻⁸ keV.
- An automated comparison of every table cell and inline number in `CONJECTURE_REPORT.md` against `metrics.json` found no mismatch. `plain_language.md` and `meta.json` agree with `metrics.json` as well. `plain_language.md` is 636 words.

### 2.7 Clean re-run of `reproduce.py`

The script ran to completion from an empty directory in 17.6 s, fetched all six raw files from the pinned sources, and regenerated every output.

| Output | Result |
| --- | --- |
| Six raw files | byte-identical |
| `experimental.csv`, `predictions.csv`, `forecasts_2026.csv`, `temporal_2026.csv`, `hindcast.csv`, `covariance_test.csv` | byte-identical |
| `one_step.csv`, `island_errors.csv` | differ only in the last printed digit (largest difference 1.0 × 10⁻⁸ keV) |
| `metrics.json` | all 1,645 differing numeric values agree to 5.2 × 10⁻¹⁰ relative, apart from run time, CPU count and library versions |
| Figures, animation, HTML | different bytes, as expected under matplotlib 3.11.2 instead of 3.10.0 |

The shipped artifact hashes match the author's Colab log, and all 14 hashes in `data_manifest.json` match the shipped files.

## 3. Findings that require changes

### F1. Published comparators were omitted, and they already meet the conjecture's target (major)

**What the manuscript says.** "The publication-based fixed comparators are GK and the Jiao relation on its even-A domain." Jiao is described as "an important even-A competitor". The prior-work audit says of Fu et al. (2011): "No Fu coefficients were used."

**What the cited papers contain.** Jiao (2018, arXiv:1706.08686) gives two formulas, not one. Eq. 3 is 13000/A keV for even A ≥ 42. Eq. 7 is 82900/A keV, introduced with "We obtained the odd-A nuclear masses through Eq. (7). For odd-A nuclei (A > 100): compared with AME2012, RMSD ≈ 151 keV". The same paper's Eq. 2 quotes the Fu et al. formulas for A ≥ 100: a constant 74 keV for one parity and 74 + 69861/A keV for the other. Both are zero-refit formulas on the same four-mass square the manuscript uses, and they need only three measured neighbours. Jiao describes the odd-A equation as the less precise of the two ("our paper lacks precise empirical local formula for odd-A nuclei"), which is a reason to show it, not to leave it out.

Translated into the manuscript's convention (D00 is the double difference at mass number A + 1, where A is the target's mass number):

- Jiao: D̂00 = 13000/A for even A, 82900/A for odd A.
- Fu, as quoted by Jiao: D̂00 = 74 for even A, 74 + 69861/(A + 1) for odd A.

Every heavy holdout target has A between 154 and 254, so both formulas are applied strictly inside their stated domains.

**What they score on the 606 heavy targets (keV).**

| Method | Neighbours used | Fitted on | RMSE | MAE | Bias | RMSE ÷ GK |
| --- | --- | --- | --- | --- | --- | --- |
| Frozen half rule | 8 | Z ≤ 65 | 121.25 | 95.20 | −17.67 | 0.832 |
| Calibrated diagonal (author) | 6 | Z ≤ 65 | 123.17 | 97.37 | −12.45 | 0.846 |
| **Fu et al. 2011** | 3 | published | **127.44** | 99.13 | −5.73 | **0.875** |
| Local parity only (author) | 8 | Z ≤ 65 | 127.50 | 97.37 | −18.80 | 0.875 |
| **Jiao 2018, Eqs. 3 and 7** | 3 | published | **129.09** | 100.53 | −12.27 | **0.886** |
| Global parity only (author) | 3 | Z ≤ 65 | 133.71 | 108.60 | −16.54 | 0.918 |
| Smooth curve (author) | 3 | Z ≤ 65 | 134.61 | 109.68 | −14.38 | 0.924 |
| Transverse GK | 5 | none | 145.66 | 109.69 | −8.59 | 1.000 |

By target parity:

| Subset | n | Half | Fu | Jiao | GK |
| --- | --- | --- | --- | --- | --- |
| Even A | 303 | 110.67 | 106.75 | 108.71 | 137.17 |
| Odd A | 303 | 130.98 | 145.20 | 146.67 | 153.68 |
| Even–even | 163 | 105.80 | 101.77 | 103.69 | 132.16 |
| Even–odd | 154 | 125.22 | 142.26 | 143.86 | 145.14 |
| Odd–even | 149 | 136.69 | 148.18 | 149.53 | 162.04 |
| Odd–odd | 140 | 116.07 | 112.28 | 114.28 | 142.79 |
| σ ≤ 10 keV | 98 | 146.96 | 147.37 | 151.34 | 162.32 |
| σ ≤ 50 keV | 476 | 120.89 | 122.47 | 123.98 | 150.99 |

Paired tile tests, half rule against each (28 tiles, exact sign-flip):

| Comparator | RMSE saved | 95% interval | p | Tiles won |
| --- | --- | --- | --- | --- |
| Fu et al. 2011 | 6.18 keV (4.9%) | 0.69 to 12.79 | 0.044 | 17 |
| Jiao 2018 | 7.84 keV (6.1%) | 2.25 to 14.47 | 0.014 | 17 |

**Why it matters.**

1. The retained conjecture is "at least 10% lower RMSE than single transverse GK". Formulas published in 2011 and 2018 already achieve 12.5% and 11.4% on the same targets with three neighbours and no local contrast. A future test that confirms the conjecture would equally confirm Fu's formula. The target does not test the paper's contribution.
2. The paper's evidence that the local term adds anything rests on beating its own "smooth" and "global only" controls by 13.35 and 12.45 keV (p ≈ 0.002). Those controls were calibrated on Z ≤ 65 and transfer poorly to the heavy region. Against the best published global formula the margin halves to 6.18 keV with p = 0.044, uncorrected and post hoc.
3. The whole margin comes from odd-A targets. On even-A targets both published formulas beat the half rule. The manuscript reports this for Jiao; it is true for Fu as well.
4. The statement that the Jiao relation is a comparator "on its even-A domain" presents a two-equation paper as a one-equation paper.

**Fairness to the author.** The published coefficients were fitted on tables that include the heavy region. The half rule's were fitted only on Z ≤ 65. When I refit Jiao's functional form on the development region alone, it drops to 140.79 keV on the heavy holdout. So the half rule beats these formulas despite a calibration handicap, and that is worth saying in the paper. It does not change the fact that an analyst today can get within 5% of the half rule from three neighbours and a 2011 formula.

**Limit of my check.** I could not read the Fu et al. full text (subscription). The coefficients above are as quoted in Jiao's Eq. 2, and Jiao's surrounding text ("the difference … is 69900/A keV") is consistent with them. The sign and parity mapping is confirmed empirically: the formulas give biases of −6 and −12 keV, where a wrong mapping would give errors of several hundred keV. The author should confirm the coefficients against Fu et al. directly or cite them as quoted.

### F2. At the measurement frontier the rule is not better than simpler alternatives, and the local term hurt (major)

The 24 newly measured AME2026 masses are the only test in the paper that predicts something that was not in the table used to build the rule. Ranked by RMSE (keV, prediction minus AME2026):

| Method | All 24 | MAE | Bias | Heavy 6 |
| --- | --- | --- | --- | --- |
| Jiao 2018, Eqs. 3 and 7 | 136.46 | 109.96 | −3.96 | 101.71 |
| Smooth curve (author) | 141.70 | 109.20 | −41.09 | 76.64 |
| Global parity only (author) | 142.51 | 110.67 | −41.92 | 79.79 |
| Fu et al. 2011 | 144.71 | 110.10 | −53.65 | 96.22 |
| **AME2020's own `#` extrapolation** | **148.53** | 121.26 | −3.79 | 146.11 |
| Calibrated diagonal (author) | 152.85 | 112.28 | −35.19 | 60.60 |
| **Frozen half rule** | **154.63** | 115.86 | −50.38 | 90.60 |
| Local parity only (author) | 192.68 | 147.78 | −58.84 | 121.98 |
| All-available GK average | 218.05 | 175.48 | −30.01 | 102.14 |
| Three squares (author) | 220.51 | 160.25 | −33.47 | 108.57 |
| Transverse GK | 224.96 | 169.11 | −29.75 | 111.48 |

The half rule ranks behind every method that contains a global parity term and behind the evaluators' own extrapolations. It ranks ahead only of the purely local estimators.

Three caveats apply, and they cut both ways:

- Eight of the 24 have A < 100, outside Fu's stated domain, and three (49Ar, 65Cr, 83Zn) are odd-A with A ≤ 100, outside Jiao Eq. 7's. On the 16 targets with A ≥ 100 the picture is a tie: global only 127.68, smooth 128.98, AME2020 `#` 129.09, Jiao 132.70, half 136.58, Fu 137.10, GK 176.46.
- None of the differences among the non-GK methods is statistically distinguishable. Half against smooth: −12.93 keV, 95% interval −34.53 to +9.50, p = 0.36. Half against AME2020 `#`: −6.10 keV, interval −77.76 to +59.41, p = 0.87, and the half rule is the closer of the two on 15 of 24.
- Four nuclides (49Ar, 133In, 106Zr, 65Cr) carry 72% of the half rule's squared error.

What is robust: the half rule beats single GK on these 24 (70.33 keV, interval 36.49 to 101.58, exact p = 0.0044), and no single-nuclide deletion raises the ratio above 0.72. What is also robust: no single-nuclide deletion makes the half rule beat the smooth curve.

**The local term.** The manuscript's edition-transfer table has a "Global" column that is lower than the "Half" column in all four rows, and a "Local" column that is the worst non-GK entry in all four. The text never says this. Pooling the two transfer tests (35 nuclides, of which only 6 are heavy):

| Local weight | 0 (global only) | 0.25 | 0.5 (the rule) | 0.75 | 1 (local only) |
| --- | --- | --- | --- | --- | --- |
| 2016 → 2020, n = 11 | 133.53 | 144.09 | 164.43 | 191.45 | 222.73 |
| 2020 → 2026, n = 24 | 142.51 | 144.60 | 154.63 | 171.22 | 192.68 |
| Pooled, n = 35 | 139.75 | 144.44 | 157.78 | 177.83 | 202.61 |

In both tests the error at weight ½ is higher than at weight 0 and keeps rising beyond it. On a grid of 0.05 from −0.2 to 1 the best weight is −0.10 for the 11, 0.05 for the 24, and 0.00 pooled. A nuclide-level sign-flip test gives p = 0.13 for half against global only and p = 0.006 for local only against global only. In the heavy interior the pattern is the opposite (optimum near 0.6). The honest reading is that the local contrast helps when a known mass is hidden inside a well-mapped region and has so far hurt when predicting a real gap. The plain-language summary draws exactly this distinction for the smooth curve; the main text should draw it for the local term, because the local term is the paper's title.

**The incumbent is missing.** The "Significance if true" paragraph describes an analyst estimating the next mass. For exactly these nuclides the analyst already has AME's extrapolated value. The paper never compares against it. On the 24 it scores 148.53 keV with a bias of −3.79 keV, and 19 of 24 fall inside its own quoted uncertainty. On the 11 hindcast targets AME2016's `#` values score 194.46 keV against the half rule's 164.43 and global only's 133.53. The comparison is mixed and inconclusive, which is itself the finding: there is no evidence yet that the rule improves on what evaluators already publish.

### F3. The surviving conjecture is the weaker half of the one that was locked (moderate, disclosed)

`work/lock.md` committed to two targets: at least 10% lower RMSE than transverse GK **and** lower RMSE than the three-parameter smooth baseline. Both held on the AME2020 holdout. The smooth target then failed on the AME2026 cases (154.63 against 141.70 overall; 90.60 against 76.64 on the heavy six), and the manuscript dropped it.

The manuscript discloses this in the "Scope after attempted falsification" paragraph, which is to its credit. Three things still need saying:

1. The narrowing was made after seeing the outcome, and the part retained is the part that passed. The AME2026 cases therefore cannot count as independent support for the retained conjecture. Only future data can.
2. The same 24 cases that removed the smooth target also show that the retained target is met by every method with a global anchor, including the AME2020 extrapolations (ratios to GK from 0.61 to 0.69).
3. The lock is an internal file with no external timestamp. The manuscript says so. I found nothing that contradicts the stated order: the three exploration scripts in `work/` are all restricted to inputs with Z below 68, and file times are consistent with exploration, then lock, then scoring.

### F4. The 121 against 146 comparison needs its two-sided context (moderate)

All 606 heavy holdout targets are measured nuclei, and most have measured neighbours on every side. The standard way to estimate such a mass from its neighbours is to average all available Garvey–Kelson estimates (Barea et al., Phys. Rev. C 77, 041304, 2008; up to 12 per nucleus).

| Estimator on the same 606 heavy targets | RMSE (keV) |
| --- | --- |
| All-available GK average (mean 10.5 estimates per target) | **67.35** |
| Frozen half rule, eight inward neighbours | 121.25 |
| Single transverse GK, five inward neighbours | 145.66 |

On the 428 targets where all 12 estimates exist, the average scores 60.03 against the half rule's 118.74.

The manuscript's task is one-sided by construction, and the prior-work audit notes that the comparator is "the single accessible corner equation, not a multi-orientation average". A reader of the abstract or of Figure 1 does not see that. Without the number, "121 against 146 keV" can be read as competitive accuracy for these nuclei. It is not: it is the accuracy available when the outward neighbours are deliberately withheld.

Again in fairness: at the real frontier the outward neighbours do not exist. For the 24 temporal targets only 1 to 5 GK estimates are available, and their average (218.05 keV) barely improves on the single transverse one (224.96). Single GK is therefore a fair representative of GK at the frontier. The comparator choice is defensible where the rule is meant to be used and merely needs the interior context stated.

### F5. The pooled gain is a tail effect concentrated in a few nuclides, and the target is missed in identifiable strata (moderate)

The primary metric is pooled RMSE, as the checkpoint specified, and on that metric the result stands. But RMSE is driven by the largest errors, and the manuscript does not show how the gain is distributed.

**Typical targets.** On the 606 heavy targets:

| Metric | Half | GK | Ratio |
| --- | --- | --- | --- |
| RMSE | 121.25 | 145.66 | 0.832 |
| Mean absolute error | 95.20 | 109.69 | 0.868 |
| Median absolute error | 80.90 | 85.21 | 0.949 |
| Targets on which the method is the closer one | 323 (53.3%) | 283 (46.7%) | |

The half rule is the closer of the two on barely more than half of the targets, and the median error improves by 5%, not 17%. For the 24 temporal cases the manuscript reports the equivalent count ("closer on 17 of 24") and Figure 3 headlines it. For the heavy holdout, where the count is 323 of 606, it is not reported. Against the smooth curve the advantage is broader: closer on 384 of 606, median 80.90 against 93.29.

**Where the gain comes from.**

| Heavy stratum | n | Half | GK | Ratio | Target ≤ 0.90 | Share of pooled squared-error gain |
| --- | --- | --- | --- | --- | --- | --- |
| Z 68–69 | 41 | 119.93 | 129.75 | 0.924 | missed | 2.5% |
| Z 70–74 | 102 | 107.46 | 124.54 | 0.863 | met | 10.2% |
| Z 75–79 | 123 | 147.91 | 200.19 | 0.739 | met | 56.7% |
| Z 80–84 | 142 | 121.87 | 143.92 | 0.847 | met | 21.1% |
| Z 85–89 | 137 | 116.33 | 119.28 | 0.975 | missed | 2.4% |
| Z 90–94 | 47 | 91.92 | 115.70 | 0.794 | met | 5.9% |
| Z 95–98 | 14 | 80.42 | 98.81 | 0.814 | met | 1.2% |
| All nine masses σ ≤ 10 keV | 98 | 146.96 | 162.32 | 0.905 | missed | |

- Gold alone (Z = 79, 25 targets, 4% of the sample) supplies 36% of the pooled gain. Seven consecutive isotopes, 181Au to 187Au, are seven of the eight largest GK errors in the whole holdout. Along that chain the GK error alternates in sign between −584 and +623 keV, and the half rule's error alternates with it at 50 to 70% of the size. This is a region known for shape coexistence; I did not investigate the cause.
- The ten targets with the largest individual gains account for 44% of the net pooled gain, and the top thirty for 84%.
- Without gold the pooled ratio is 0.870. Without the whole Z 75–79 band it is 0.886. Dropping the 20 targets (3.3%) on which either method makes its largest error gives 0.902, just outside the target.
- In the nine disjoint-support subsets (Z mod 3, N mod 3) the ratio ranges from 0.66 to 1.07 and meets the target in five of nine. All three subsets with Z mod 3 = 2 miss it.
- The best-measured subset (σ ≤ 10 keV) misses it too. There the smooth curve (146.54) and the diagonal fit (138.83) beat the half rule, and Fu's formula (147.37) is within half a keV of it.

The claim is explicitly about a pooled RMSE ratio, so none of this contradicts it. But it tells the reader two things the manuscript does not. The typical improvement over GK is about 5%. And a prospective sample of 30 cases will pass or fail largely on whether it happens to contain a few nuclides like the light gold chain.

A related point on "half": the development optimum of the local weight is 0.50, the heavy-holdout optimum is about 0.60, and the heavy RMSE stays within 1.1 keV of its minimum for any weight from 0.45 to 0.75. A one-parameter shrinkage of the GK diagonal toward the global curve (D̂00 = g + λ(D11 − g) with λ = 0.312 from the development region) reaches 123.50 keV using six masses. The two extra masses and the specific contrast add about 2 keV, with p = 0.42 against the author's own diagonal fit. The manuscript already concedes this ("more directly than it supports a unique physical weight of one half"). I list it because it reinforces F1: almost all of the gain over GK comes from anchoring to a global parity curve, which is what Fu and Jiao already do.

### F6. The interactive page disagrees with the report (moderate)

`animations/interactive.html` embeds the 62 AME2020-input forecasts. The report and the plain-language summary present the 64 AME2026-input forecasts as current.

| Item | Interactive page | Report and `forecasts_2026.csv` |
| --- | --- | --- |
| 252Bk forecast | 78,556.4 keV, input σ 16.2 | 78,537.41 keV, input σ 12.39 |
| Nucleus selected on load | 136Sn, shown as "forecast −56149.8 keV · input σ 45.8 keV" | AME2026 lists 136Sn as measured: −56,073.989 ± 29.156 keV |
| Open circles | 62, of which 24 are now measured | 64 current gaps |

The page's legend does say "AME2020 forecast" and its footer says "Some targets have been measured since AME2020", so nothing on it is false. But the flagship forecast appears with two different values across one publication, and the first thing the page displays is a forecast for a nucleus whose measured value sits 76 keV away in the paper's own data, with no indication of that.

The scores the page computes are correct: 606 targets, 121.25 and 145.66 keV, 16.8% at the default; 133.71 at 0% and 127.50 at 100%.

### F7. Small inaccuracies and omissions (minor)

1. The main report's "Data and computation" section links AME2020 and NUBASE2020 only. AME2026, NUBASE2026 and AME2016 drive the edition-transfer section and the forecasts, yet they appear only as file names in the receipt table and in the separate audit file.
2. "p = 0.0050199, q = 0.025099 within a separate family of five, 17 tiles" follows a table whose column is "Tiles won" and a sentence saying "closer on 17 of 24". There are 17 tiles in total and the rule won 12 of them (`metrics.json`: `tiles` 17, `tiles_won` 12, tile sign p = 0.14). As written it reads as 17 tiles won.
3. Figure 2 caption: "held-out RMSE after removing either half of the staggering estimate". The two end bars do not remove a half; each uses one estimate at full weight (3000P or C/2). The on-panel text is accurate; the caption is not.
4. Figure 2, right panel, shows only the all-chart recursive curves, where the rule leads at every depth. The heavy-region tie (299.25 against 299.11) is in the text and table but not in the figure or its caption.
5. Animation caption "Each colored cell uses eight neighbors." At 0% local weight the blend is the global-only estimate, which uses three.
6. Prior-work audit: the Stoitsov et al. title is truncated. The registered title is "Empirical Proton-Neutron Interactions and Nuclear Density Functional Theory: Global, Regional, and Local Comparisons".
7. Typography: "-127.01 keV", "-232.54 keV" and the negative table entries use a hyphen, while "−58,614 ± 58 keV" and "−99,018.240408" use a minus sign.
8. The magic-number gridlines in Figure 1 are unlabelled.
9. Two processed-file hashes in `data_manifest.json` (`one_step.csv`, `island_errors.csv`) are platform-dependent in the last printed digit, so they will not verify on another machine even though the values agree to 10⁻⁸ keV.

## 4. Direct answers to the questions in the brief

**Is the weight matrix right?** Yes, every entry and sign. See 2.1.

**Is AME2026 real, and is there any `#` leakage?** It is real, and there is none. See 2.2 and 2.3.

**Do 2,549 / 1,658 / 606 and 121.25 / 145.66 / 134.61 / 123.17 reproduce?** Yes, exactly.

**Is the comparator fair (eight neighbours against five)?** Partly.

- Against GK itself the comparison is fair in the sense that matters: no other GK relation fits the footprint, and at the real frontier averaging the few available GK relations does not help. The manuscript states the eight-against-five difference and the 6 against 101/32 noise-norm difference.
- The author did run the equal-support controls a referee would ask for first. "Three squares" (homogeneous, all eight neighbours, no global term) scores 140.61. "Calibrated diagonal" scores 123.17 and ties the rule (1.91 keV, p = 0.42). "Unrestricted four-term" scores 121.22. My additional variants agree: a 12-parameter per-parity three-squares fit reaches 125.62, three squares plus a parity term 133.83, a five-term fit 120.27, the GK-preserving family D11 + b(D01 − D10) 143.84. The rule sits at the optimum of its linear family on the development data, and extra flexibility buys at most about 1 keV.
- The unfairness is on the other side. The paper compares itself against a weak baseline and against controls it calibrated itself, and omits the stronger published formulas (F1), the evaluators' extrapolations (F2) and the two-sided average (F4).

**How strong are the 24 AME2026 cases?** Strong enough to show that single GK is poor at the frontier. Too weak to rank the other methods, and only six fall in the conjecture's own Z ≥ 68 domain. See F2.

**Does the smooth curve beating the half rule weaken the core thesis?** Yes, materially. Together with the hindcast it means the paper has no out-of-time evidence that local information helps, and some that it hurts. The surviving claim is about interpolation-like prediction relative to one weak baseline.

**Is the narrowed conjecture informative or trivial?** It is falsifiable and not vacuous, but weakly informative. It can fail (it misses in two of seven Z bands and in the best-measured subset). It cannot distinguish the half rule from the calibrated diagonal (123.17, ratio 0.846), from Fu 2011 (0.875) or from Jiao 2018 (0.886), all of which meet it on the same data. I am not asking the author to move the numerical target after the fact; that would be a second post hoc change. I am asking them to say plainly that the target is also met by prior art and by a simpler fit, so that a future "confirmed" is not read as support for the half weight. The outcome on a small prospective sample will also be decided by a few large-error nuclides rather than by typical ones (F5).

There is also a practical problem. The test protocol calls for 30 new heavy cases. Twenty-six heavy gaps were eligible in AME2020 and six were measured by AME2026. Twenty-five are eligible now. At the observed rate the protocol needs several evaluation cycles. The paper should state the expected time scale.

**Should the title or abstract be sharper?** Yes. The title can stay as a name, but the subtitle "A one-sided rule for predicting neutron-rich atomic masses" promises frontier prediction, which is where the rule has not outperformed simpler options. The abstract in `meta.json` and the "Significance if true" paragraph should carry the three facts in the bottom line of this audit.

**Are any DOIs fabricated or mismatched?** No. See section 5.

**Do the plotted numbers match `metrics.json`?** Yes, all of them. See section 6.

## 5. Citation ledger

Every identifier was resolved at Crossref or the arXiv API on 2026-12-20. "Content" means I read the cited equation or table in the open-access PDF.

| Reference as cited | Identifier | Resolves to the stated work | Content check |
| --- | --- | --- | --- |
| Garvey et al. 1969 | 10.1103/RevModPhys.41.S1 | yes (Rev. Mod. Phys. 41, S1) | not read |
| Morales et al. 2009 | 10.1016/j.nuclphysa.2009.07.001, arXiv:0904.0419 | yes (Nucl. Phys. A 828, 113) | Eq. 1 gives D00 = D11 after translation: confirmed |
| Stoitsov et al. 2007 | 10.1103/PhysRevLett.98.132502, arXiv:nucl-th/0611047 | yes (title truncated in the audit file) | Eq. 3 and SkP values 30 and −45 MeV: confirmed |
| Fu et al. 2011 | 10.1103/PhysRevC.84.034311 | yes | abstract only; coefficients seen via Jiao Eq. 2 |
| Bao et al. 2013 | 10.1103/PhysRevC.88.064325 | yes | abstract consistent |
| Cheng et al. 2014a | 10.1103/PhysRevC.89.061304 | yes | abstract consistent |
| Cheng et al. 2014b | 10.1103/PhysRevC.90.064304 | yes | abstract consistent |
| Cheng et al. 2015 | 10.1103/PhysRevC.91.024314 | yes | abstract consistent |
| Wu, Changizi, Qi 2016 | 10.1103/PhysRevC.93.034334, arXiv:1603.07290 | yes | Eqs. 1–5 and Fig. 4: confirmed |
| Cheng et al. 2017 | 10.1088/1361-6471/aa8a25 | yes (J. Phys. G 44, 115102) | abstract consistent |
| Jiao 2018 | 10.1142/S0217732318501560, arXiv:1706.08686 | yes (Mod. Phys. Lett. A 33, 1850156) | Eqs. 3–5 confirmed; **Eq. 7 and Eq. 2 not mentioned by the author** |
| Bentley et al. 2026 | arXiv:2603.07015 | yes (submitted 2026-03-07) | Section III, Eqs. 3–5, Fig. 2, Tables II–III: confirmed |
| AME2016 II | 10.1088/1674-1137/41/3/030003 | yes | data file hash matched |
| AME2020 II | 10.1088/1674-1137/abddaf | yes | data file hash matched |
| NUBASE2020 | 10.1088/1674-1137/abddae | yes | data file hash matched |
| AME2026 II | 10.1088/1674-1137/aebceb | yes (Chin. Phys. C 50, 120003) | data file hash matched |
| NUBASE2026 | 10.1088/1674-1137/aebced | yes (Chin. Phys. C 50, 120001) | data file hash matched |
| Hukkanen et al. 2023 | 10.1103/PhysRevC.107.014306, arXiv:2210.10674 | yes | Table I and Section III F: 120Rh −58,614(58) keV confirmed |

The supplied catalog hash (830ee261…) and its 270 entries were checked: no nuclear-physics overlap, as the author states. The IMP announcement page and both AMDC file-list pages cited in the audit file return 200 and say what the author says they say.

No fabricated, dead or mismatched identifier. The one substantive defect is the incomplete description of Jiao (2018) and the unused Fu et al. coefficients (F1).

## 6. Figures and media ledger

| Item | Checked against `metrics.json` | Result |
| --- | --- | --- |
| `chart.png`, bars | 145.7, 134.6, 123.2, 121.3 | match |
| `chart.png`, callout | "16.8% lower RMSE", "7.0–24.2%", "1,658 one-step tests", 62 circles | match |
| `tests.png`, stencil | printed weights equal −W exactly | match |
| `tests.png`, bars | 133.7, 121.3, 127.5, 145.7 | match |
| `tests.png`, depth curves | five depths, four methods | match |
| `transfer.png` | 225.0, 154.6, 152.8, 141.7; "17 of 24"; 24 dumbbells | match |
| All three figures | 4080 × 2280 px at 300 dpi | fine |
| `animation.mp4` | h264, 1600 × 900, 20 fps, 200 frames, 10.0 s; 133.7 at 0%, 127.5 at 100%, GK 145.7 | match |
| `interactive.html` | no external requests, reduced-motion CSS, static fallback, author's UI test passes; computed scores correct | scores match; forecasts inconsistent with report (F6) |

Caption and labelling defects are items 3, 4, 5 and 8 of F7.

## 7. Limits of this audit

- The Fu et al. (2011) coefficients come from Jiao's quotation, not from Fu's paper.
- The claim that the checkpoint was written before the heavy region was scored cannot be verified from outside. I found no evidence against it.
- I did not audit the atomic mass evaluations themselves, or the covariance archive beyond reproducing the author's use of it.
- The reviewer comparators in this audit are post hoc. They can only make the paper more conservative, but their p-values are uncorrected.
- For context only, and not controlled: Bentley et al. (Table V) list predictions of 13 post-2020 masses by several global models. On the eight that are also in this paper's 24 (65Cr, 74Ni, 88As, 104Y, 106Zr, 133In, 152Ce, 170Dy), the machine-learning-corrected ensemble they call FMTE has a mean absolute deviation of about 73 keV, against about 155 keV for the half rule and 193 keV for single GK. I did not verify what that ensemble was trained on.
- My audit scripts and downloads are in a temporary session directory and may not persist. Appendix A gives every formula needed to reproduce the reviewer numbers.

## 8. Mandatory fixes

All new numbers must come from `reproduce.py` and `metrics.json`, not be pasted from this audit. The values below are what a correct implementation should produce: point estimates to 0.01 keV, bootstrap intervals and Monte Carlo p-values to resampling noise.

**M1. Add the omitted published comparators and correct the sentences that describe them.**

- a. In `reproduce.py`, add two fixed predictors of D00 in keV, with A the target mass number. Jiao (2018): 13000/A for even A (Eq. 3), 82900/A for odd A (Eq. 7). Fu et al. (2011): 74 for even A, 74 + 69861/(A + 1) for odd A. Confirm the Fu coefficients against the original paper or label them "as quoted in Jiao (2018), Eq. 2". Label both as comparators added after review, not part of the checkpoint.
- b. Add both as rows (values below are Jiao first, Fu second) to the Results table (heavy RMSE 129.09 and 127.44), to the paired-comparison table (7.84 keV, 2.25 to 14.47, p ≈ 0.014; 6.18 keV, 0.69 to 12.79, p ≈ 0.044; recompute the BH column for the enlarged family), to the parity table (odd A 146.67 and 145.20; even A 108.71 and 106.75), and to the edition-transfer table (2020 → 2026: 136.46 and 144.71; heavy six: 101.71 and 96.22; 2016 → 2020: 194.37 and 184.06). State the domain caveats: A ≥ 100 for Fu, A > 100 for Jiao's odd-A equation. Of the 24 temporal targets, 3 fall outside Jiao's range and 8 outside Fu's; of the 11 hindcast targets, 2 and 6.
- c. Replace "The publication-based fixed comparators are GK and the Jiao relation on its even-A domain." Replace "provides an important even-A competitor" in the prior-work paragraph. In `prior_work_audit.md`, extend the Jiao row to Eq. 7 and Eq. 2, and replace "No Fu coefficients were used" with what was done.
- d. In the Conjecture section and the Executive summary, state that both published three-neighbour formulas already satisfy RMSE ÷ RMSE(GK) ≤ 0.90 on the heavy holdout (0.875 and 0.886), that the half rule's margin over them is 6 to 8 keV, and that the margin comes from odd-A targets only. State also that their coefficients were fitted on tables that include the heavy region while the rule's were not.
- e. Carry one sentence of this into `plain_language.md` (where "A simpler published rule edged ours out on heavy nuclei with an even total" currently understates it) and into the `citation_abstract` in `meta.json`.

*Accepted when:* the two rows appear in all four tables with values matching the above, and no sentence in any file describes Jiao as even-A only or GK and even-A Jiao as the only published comparators.

**M2. Add the evaluators' own extrapolations to the out-of-time test.**

- a. Score the AME2020 `#` values of the 24 temporal targets against AME2026 (RMSE 148.53, MAE 121.26, bias −3.79 keV; heavy six 146.11; the rule is closer on 15 of 24; paired difference −6.10 keV, interval about −78 to +59). Score the AME2016 `#` values of the 11 hindcast targets against AME2020 (194.46).
- b. Add them as a column of the edition-transfer table, with one sentence saying the comparison is inconclusive.
- c. Amend "No estimated mass is read as a number" to say that estimated values are read only as this comparator and never as inputs. Keep the existing input guard.

*Accepted when:* the column exists and the Data section sentence is amended.

**M3. Say in words what the out-of-time tests show about the local term, and bring the framing into line.**

- a. In the Executive summary and the Edition-transfer section, add the statement that in both transfer tests the version with no local term had lower RMSE than the half rule (133.53 against 164.43 on 11; 142.51 against 154.63 on 24), that the local-only version was the worst non-GK variant in both, and that only 6 of these 35 cases are heavy.
- b. In "Scope after attempted falsification", add that the narrowing was decided after seeing the AME2026 outcome, that the retained target is the one that passed, and that those 24 cases are therefore not independent support for it.
- c. Rewrite "Significance if true" in the report and `significance_if_true` in `meta.json` so that they name the alternatives an analyst already has (the published three-neighbour formulas within about 5%, and AME's extrapolations) and do not imply an accuracy advantage at the frontier.
- d. Add one sentence to the `citation_abstract` in `meta.json` covering a.

*Accepted when:* each of the four statements is present. A sharper subtitle is recommended (R1) but not required if a to d are done.

**M4. Give the two-sided context for the heavy holdout.**

Compute the average of all available transverse and longitudinal GK estimates for each heavy target (definition in Appendix A) and report it once, in the Results section and in "Alternative explanations and limits": 67.35 keV RMSE on the same 606 targets, mean 10.5 estimates per target. Cite Barea et al., Phys. Rev. C 77, 041304 (2008), doi:10.1103/PhysRevC.77.041304. State that the one-sided comparison applies where outward neighbours are missing, and that on the 24 temporal targets the all-available average (218.05) is no better than the single relation (224.96).

*Accepted when:* the number, the citation and both statements appear.

**M5. Show how the gain is distributed and where the 10% target is missed.**

- a. Next to the headline, report the per-target count (the half rule is closer than GK on 323 of 606 heavy targets) and the median absolute errors (80.90 against 85.21 keV), in the same way the 24-case test reports "17 of 24".
- b. Add the seven Z-band ratios (0.924, 0.863, 0.739, 0.847, 0.975, 0.794, 0.814) as a table or a sentence. State that the Z 75–79 band carries 57% of the pooled squared-error gain and gold alone 36%, and give the pooled ratio without gold (0.870).
- c. State that the σ ≤ 10 keV subset misses the target (9.5% reduction, ratio 0.905), and give the range of the ratio over the nine disjoint-support subsets (0.66 to 1.07, target met in five).

*Accepted when:* the win count, the medians, the concentration and the strata that miss the target all appear in the text.

**M6. Make the interactive page consistent with the report.**

Either regenerate `interactive.html` from the 64 AME2026-input forecasts, or keep the 62 and mark each of the 24 that AME2026 has measured, showing the measured value and the forecast error. In both cases 252Bk must show the same value as the report (78,537.41 keV, 12.39 keV) or be explicitly labelled as the superseded AME2020-input forecast. Do not open on a nucleus that has since been measured without showing its measured value. If the open circles in Figure 1 stay at the 62 AME2020 gaps, say in its caption that 24 of them have since been measured.

*Accepted when:* no forecast value on the page contradicts the report without an on-page explanation.

**M7. Correct the small inaccuracies.**

- a. Link AME2026, NUBASE2026 and AME2016 (URL and DOI) in "Data and computation".
- b. Change "17 tiles" in the temporal paired test to "12 of 17 tiles won".
- c. Change the Figure 2 caption to describe the end bars as using only the global or only the local estimate at full weight, and add that the right panel shows the all-chart masks while the heavy masks tie (299.25 against 299.11).
- d. Change the animation caption to "up to eight neighbors" or equivalent.
- e. Give the full Stoitsov et al. title in `prior_work_audit.md`.

*Accepted when:* each of the five is changed.

## 9. Recommended, not blocking

- **R1.** A subtitle that states the result, for example "An eight-neighbour rule that beats single-corner Garvey–Kelson on held-out heavy masses but not a smooth curve on newly measured ones".
- **R2.** Report the weight scan: development optimum 0.50, heavy optimum near 0.60, pooled out-of-time optimum 0.
- **R3.** Report the one-parameter shrunk-GK comparator (123.50 keV with λ = 0.312), which shows with six masses and one parameter where the gain comes from.
- **R4.** State the expected time scale of the 30-case prospective test, given six heavy cases in the last evaluation interval and 25 eligible gaps now.
- **R5.** Note that every estimator in the manuscript is biased low on the 24 temporal cases (mean error −30 to −59 keV), while AME's extrapolations are nearly unbiased (−4 keV).
- **R6.** Note the coverage cost of the eight-neighbour requirement, which is modest: 62 of the 78 AME2020 gaps that a three-neighbour formula can address, and 24 of the 28 that were later measured.
- **R7.** Use a minus sign consistently, label the magic-number gridlines, and round the two platform-dependent CSVs so their manifest hashes verify everywhere.
- **R8.** Mention the Bentley et al. Table V context from section 7, with its caveat.

## Appendix A. Definitions of the reviewer comparators

All predict D00 in keV and are converted to a mass by M̂00 = M10 + M01 − M11 + D̂00. A is the target mass number, S and P are the manuscript's functions, and "development" means the 1,007 targets with Z ≤ 65.

| Name | Definition | Heavy RMSE |
| --- | --- | --- |
| Fu et al. 2011 | 74 (even A); 74 + 69861/(A + 1) (odd A) | 127.44 |
| Jiao 2018 | 13000/A (even A); 82900/A (odd A) | 129.09 |
| Jiao form, refit | a/A (even), b/A (odd), fitted on development: a = 13,562.9, b = 69,360.4 | 140.79 |
| Shrunk GK | g + λ(D11 − g), g = 1.06S + 3000P, λ = 0.3124 fitted on development | 123.50 |
| GK-preserving family | D11 + b(D01 − D10), b = −0.0381 fitted on development | 143.84 |
| Three squares by parity | D11, D01, D10 fitted separately in each of four parity classes (12 coefficients) | 125.62 |
| Three squares plus parity | D11, D01, D10, P (4 coefficients) | 133.83 |
| Five-term | S, P, D11, D01, D10 (5 coefficients) | 120.27 |
| Local smooth, global parity | ½D11 + ¼(D01 + D10) + 3000P | 142.88 |
| All-available GK average | Mean of every solution for the target from the transverse and longitudinal six-mass relations (Morales et al., Eqs. 1 and 2, each solved at each of its six positions) whose other five masses are eligible AME2020 values; at most 12 | 67.35 |
| AME `#` extrapolation | The estimated mass excess printed in the earlier edition for the target | temporal only |

Statistics: tile block bootstrap over (⌊Z/5⌋, ⌊N/8⌋) tiles with 50,000 resamples and my own seed; sign-flip p-values by exact enumeration of all tile sign assignments (28 heavy tiles, 17 temporal tiles); the pooled 35-case comparison uses a nuclide-level sign-flip with 200,000 draws.

## Appendix B. The 24 out-of-time cases

Signed errors in keV, prediction from AME2020 inputs minus the AME2026 evaluation. A dagger marks a published formula applied outside its stated mass range.

| Nuclide | AME2026 mass excess | AME2020 `#` (unc.) | Half | GK | Smooth | Global | Jiao | Fu | AME2020 `#` error |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 49Ar | −16,974.48 ± 3.99 | −17,060 (400) | −396.8 | −534.6 | −292.6 | −302.3 | +195.0† | −25.6† | −85.5 |
| 54K | −5,413.61 ± 13.04 | −5,150 (400) | +67.3 | +259.4 | −76.1 | −69.8 | −131.2 | −297.9† | +263.6 |
| 65Cr | −28,208.44 ± 44.71 | −28,310 (200) | −244.0 | −342.9 | −219.4 | −229.1 | +60.8† | −82.1† | −101.6 |
| 68Fe | −44,100.94 ± 5.59 | −43,897 (193) | −38.7 | −156.3 | −127.4 | −122.6 | −159.2 | −276.3† | +203.9 |
| 74Ni | −48,448.02 ± 2.77 | −48,700 (200) | −102.4 | −340.7 | +75.1 | +79.5 | +51.5 | −50.1† | −252.0 |
| 83Zn | −36,310.74 ± 16.95 | −36,290 (300) | −5.2 | +5.4 | +1.0 | −8.2 | +158.6† | +65.5† | +20.7 |
| 88As | −50,681.62 ± 3.24 | −50,450 (200) | +122.1 | +55.7 | +111.1 | +114.7 | +103.2 | +29.5† | +231.6 |
| 98Kr | −44,248.76 ± 52.16 | −44,120 (300) | +164.2 | +319.4 | +204.8 | +208.1 | +205.9 | +147.3† | +128.8 |
| 104Y | −53,995.52 ± 15.84 | −54,080 (200) | −30.1 | −6.2 | −83.0 | −79.8 | −77.1 | −128.1 | −84.5 |
| 106Zr | −58,582.31 ± 4.94 | −58,749 (200) | −254.2 | −267.3 | −281.7 | −278.7 | −274.5 | −323.1 | −166.7 |
| 112Mo | −57,466.87 ± 7.78 | −57,480 (200) | +20.6 | −22.9 | +79.2 | +82.1 | +90.5 | +48.4 | −13.1 |
| 120Rh | −58,613.65 ± 58.68 | −58,620 (200) | −127.4 | −232.9 | −19.7 | −16.9 | −3.6 | −37.9 | −6.4 |
| 133In | −57,678.11 ± 40.99 | −57,690 (200) | +360.0 | +474.8 | +312.2 | +304.5 | +330.0 | +302.0 | −11.9 |
| 136Sn | −56,073.99 ± 29.16 | −56,170 (200) | −75.8 | −49.8 | −40.3 | −37.8 | −16.2 | −37.8 | −96.0 |
| 138Sb | −54,380.51 ± 67.07 | −54,650 (300) | −148.0 | −90.1 | −119.8 | −117.2 | −94.8 | −115.0 | −269.5 |
| 149Cs | −43,407.56 ± 21.44 | −43,300 (400) | +38.4 | +242.9 | −3.4 | −10.7 | −6.2 | −22.8 | +107.6 |
| 152Ce | −58,880.80 ± 2.00 | −58,980 (200) | −54.8 | +47.7 | −99.6 | −97.2 | −69.1 | −80.7 | −99.2 |
| 170Dy | −53,714.66 ± 6.52 | −53,710 (200) | −72.7 | +7.1 | −121.1 | −118.9 | −85.2 | −87.7 | +4.7 |
| 179Yb | −46,790.43 ± 27.02 | −46,640 (200) | +13.0 | +91.1 | −12.5 | −19.2 | −41.0 | −42.1 | +150.4 |
| 189W | −35,642.20 ± 32.74 | −35,809 (200) | −117.5 | +129.2 | −156.3 | −162.8 | −191.0 | −187.9 | −166.8 |
| 198Ir | −25,759.54 ± 25.15 | −25,710 (200) | −14.8 | +39.4 | +34.0 | +36.1 | +76.4 | +84.7 | +49.5 |
| 204Au | −20,638.83 ± 2.61 | −20,390 (200) | −144.6 | −48.4 | −81.9 | −79.9 | −38.5 | −28.2 | +248.8 |
| 241U | 56,236.11 ± 44.71 | 56,197 (196) | −88.7 | −181.7 | −19.6 | −25.3 | −74.9 | −56.2 | −39.1 |
| 243Np | 59,914.33 ± 10.01 | 59,806 (32) | −79.3 | −112.4 | −49.0 | −54.7 | −104.8 | −85.7 | −108.3 |
| **RMSE** | | | **154.63** | **224.96** | **141.70** | **142.51** | **136.46** | **144.71** | **148.53** |

The last six rows (179Yb to 243Np) are the heavy cases inside the conjecture's domain.

## VERDICT

**PASS_WITH_REVISIONS**

The computation is correct, reproducible and honestly sourced. I could not break any number, the data are genuine, there is no leakage of estimated masses, and every reference is real. Publication should wait for the seven mandatory fixes in section 8:

1. **M1.** Run and report the published Fu et al. (2011) and full Jiao (2018) formulas (heavy holdout 127.44 and 129.09 keV), and correct the sentences that present GK and even-A Jiao as the only published comparators. State that both already meet the conjecture's 10% target.
2. **M2.** Add AME's own `#` extrapolations as a comparator on the 24 temporal targets (148.53 keV) and the 11 hindcast targets (194.46 keV).
3. **M3.** State that the no-local-term version beat the half rule in both edition-transfer tests, that the conjecture was narrowed after seeing the AME2026 outcome, and rewrite the significance statements in the report and `meta.json` accordingly.
4. **M4.** Report the two-sided all-available GK average on the same 606 heavy targets (67.35 keV), with the Barea et al. (2008) citation.
5. **M5.** Report the per-target win count (323 of 606), the medians (80.90 against 85.21 keV) and the concentration of the gain (gold 36%, Z 75–79 57%), and name the strata where the 10% target is missed (Z 68–69, Z 85–89, σ ≤ 10 keV).
6. **M6.** Make `interactive.html` consistent with the report's forecasts (252Bk, 136Sn, the 24 measured targets).
7. **M7.** Correct the five small inaccuracies: missing 2026 and 2016 data citations in the main report, "17 tiles", the Figure 2 caption, the animation caption, the truncated Stoitsov title.

There is no fatal flaw. Once these are in, the paper is an accurate and modest result: a transparent eight-neighbour interpolation rule that beats a single Garvey–Kelson corner prediction in pooled RMSE in the heavy interior, mostly by shrinking that method's largest errors; is about 5% better there than fixed formulas published in 2011 and 2018; and has not yet shown an advantage on newly measured masses.
