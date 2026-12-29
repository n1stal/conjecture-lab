# A nine-position gap or a missing antibody domain?

**Jaime Nistal · 20 December 2026 · Computational conjecture**  
`igg1-coordinate-gaps` · Structural immunology · Antibody fragments · Vaccine-antigen complexes · Structural data quality

## Executive summary

**When electron microscopy (EM) models omitted most of the first heavy-chain constant domain (CH1), the light-chain constant domain (CL) was also absent as a unit.** This held for all 38 affected cluster representatives and all 60 affected deposits before clustering. No mapped light-chain constant sequence had more than two Cα coordinates, and one entry had no light chain deposited. The simplest interpretation is that many depositors built only the variable fragment (Fv), or just the heavy-chain variable portion, when motion at the Fab elbow blurred the constant module. Complete EM models had coarser median resolution than incomplete ones in both panels. Rigid-body docking of complete templates could help explain this inversion. These files show which coordinates were deposited. They cannot establish the fitting procedure used in each experiment.

Among incomplete models, X-ray gaps often fell entirely within one nine-position loop. The mean of that rate and the EM domain-omission rate was **85.71%** in vaccine-antigen complexes and **83.80%** in a separately sampled antibody panel. The denominator matters. Of 115 external X-ray representatives, 55 were complete (47.8%), compared with 5 of 28 EM representatives (17.9%, two-sided Fisher p = 0.0050). Counting all representatives reduces the external mean to **56.1%** and the vaccine mean to **69.5%**.

The forecast concerns deposited structures. It cannot predict neutralization, antigenic change, fusion stability, physical disorder or clinical efficacy.

## Conjecture

**Among future incomplete Fab models declaring the same 98-position human IgG1 constant segment, the fraction with gaps confined to positions 14–22 in X-ray models and the fraction missing at least 90 positions in EM models will each reach 60%, with their unweighted mean at least 70%.**

Write \(M\) for the set of positions in \(U=\{1,\ldots,98\}\) without a positive-occupancy Cα in model 1 and \(W=\{14,\ldots,22\}\). The first 98 positions of [UniProt P01857](https://rest.uniprot.org/uniprotkb/P01857.fasta) form human IgG1 CH1, EU Ala118–Val215. The window is **`SSKSTSGGT`**, the CH1 A–B or CH1-1 loop region (positions 14–22, EU Ser131–Thr139). The two conditional probabilities are

\[
L=P(M\subseteq W\mid M\ne\varnothing,\mathrm{X\text{-}ray}),\qquad
D=P(|M|\ge90\mid M\ne\varnothing,\mathrm{EM}).
\]

The joint prediction is \(\min(L,D)\ge0.60\) and \(S=(L+D)/2\ge0.70\). Each method has half the weight. Every other incomplete model counts as a miss for its method. Complete models do not enter this conditional score. All denominators are reported below.

**Significance if true.** If the pattern replicates, structural immunology datasets could distinguish local omissions from domain-scale omissions before filtering by coordinate completeness or training models of antibody flexibility. A single “missing” flag obscures the scale of the omission. An analysis that requires all constant-domain coordinates may select a different mix of studies and methods.

## Prior work and novelty

The [literature audit](prior_work_audit.md) was conducted on 2026-12-20. [Dillon et al. (2008)](https://doi.org/10.1074/jbc.M709988200) identified the disordered stretch that anchors this window. [Sela-Culang, Alon and Ofran (2012)](https://doi.org/10.4049/jimmunol.1201493) compared 141 crystal structures and highlighted the first CH1 loop. [Teplyakov et al. (2016)](https://doi.org/10.1080/19420862.2016.1190060) independently described a recurrent gap in human Fabs. [VCAb](https://doi.org/10.1093/bioadv/vbae137) already measures constant-domain coverage. [Mallet et al. (2025)](https://doi.org/10.1093/bioinformatics/btaf157) discuss missing Fab constant regions in EM, and [Kung et al. (2025)](https://doi.org/10.1038/s41467-025-63766-8) discuss poor local resolution and masking.

Both qualitative observations are established. The candidate contribution is a joint quantitative forecast for the **shape of the gap conditional on incompleteness**, with the scored sequence held fixed and a separately scored panel. No matching forecast appeared in the screened literature or the 270 supplied catalog titles. That search cannot establish priority. Neither the selection thresholds nor this manuscript have undergone independent peer review.

## Data and computational methods

**Discovery sampling.** The [RCSB search queries](data_manifest.json) combined antibody terms with respiratory-virus and influenza HA terms. The 662 experimental entries returned are a broad search frame. We parsed [RCSB mmCIF records](https://files.rcsb.org/download/4KVN.cif.gz) and required a declared canonical polymer containing the exact first 98 residues of human IGHG1 after at least 90 upstream residues. This establishes the identity of the segment, without assuming a human donor or human origin for the entire antibody. There were 129 exact matches across the search frame. The fixed, manually curated list in `GROUPS` contains 66 relevant complexes, including influenza H1/H3/B HA and RSV, human metapneumovirus and parainfluenza F. The curation used titles and entity annotations. Free Fabs, scaffolds, unrelated hits and nonseasonal HA subtypes were outside the intended vaccine panel. This is a convenience sample, with no claim of exhaustive inclusion. Vaccine association describes the antigen context, without implying that every donor received a vaccine.

**Why the original test changed.** In the broader exact-match pilot, only 13 of 53 EM entries versus 74 of 76 diffraction entries had a first observed copy missing at most 25 positions. An analysis limited to the retained loop would have selected markedly different subsets. We dropped the loop-only comparison as the main hypothesis. The [decision note](analysis_decision.md) records the replacement rule before external gap scoring. It is an internal record, without independent time certification. We did not use the small exploratory map-quality sample for inference.

**External check.** A separate RCSB title query used the Fab/antibody and target terms in `ext_screen()`. We removed all 662 discovery IDs, sorted the remainder by SHA-256 of each uppercase ID and took the first 540. RCSB word matching also returned unrelated titles, including many HIV antibody studies. We retained the broad sampling frame as specified. The panel mixes free antibodies and complexes and serves as an archive check across contexts. It does not establish transport to a new vaccine family or to another archive. The same 98-residue requirement gave 209 exact matches. We required X-ray diffraction or EM with reported resolution and excluded records sharing a study identifier or ≥90% upstream-sequence similarity with the vaccine list. The resulting panel had 208 records before clustering.

**Unit of observation.** For multiple copies, use the lexicographically first matching entity and label asym ID even when its coordinates are absent. Map mmCIF label sequence numbers by the exact offset of the constant segment, retaining positive occupancies and counting each position once. Use the EM reconstruction resolution for EM and the high-resolution refinement limit for X-ray. Use all matching upstream heavy segments in each deposition for deduplication. Connect two deposits if any such pair has \(1-d_{\rm edit}/\max(n_1,n_2)\ge0.90\), with unit insertion, deletion and substitution costs. Each connected component contributes the best nominal resolution, breaking ties by PDB ID. Sort representatives by accession for deterministic resampling and pair assignment. This conservative proxy can merge distinct antibodies or separate clonal relatives. It gives one vote per component and at most one per deposition. The [panel](panel.json) includes structure IDs, chains, component representatives, gap masks and upstream hashes. No antigen coordinates or antigen sequence features entered the score.

**Light-chain coverage.** We aligned human kappa and lambda constant-domain references [P01834](https://rest.uniprot.org/uniprotkb/P01834.fasta) and [P0DOY2](https://rest.uniprot.org/uniprotkb/P0DOY2.fasta) to the other polymer entities of each EM deposit using local alignment. Matches earned 2, mismatches cost 1, and gap opening and extension cost 6 and 1. We required paired positions covering ≥80% of a reference and identical pairs at ≥70% of its length. We looked for any model-1 Cα of positive occupancy at the paired positions in any mapped copy. A deposition with multiple Fabs thus counts as having CL coordinates if any mapped CL is built. We distinguish unmatched declarations from declared sequence lacking coordinates. The [independent audit](REDTEAM_AUDIT.md) manually checked atypical records.

**Surface controls.** We corrected an earlier calculation that stripped the partners from CH1, exposing a buried interface. On the intact [5WCA Fab](https://files.rcsb.org/download/5WCA.cif.gz) we used all nonhydrogen protein atoms in label chains A and B for occlusion, including VH, VL and CL. Only the first heavy-chain constant domain contributes to the patch areas. This is the highest-resolution complete crystal copy from the pilot, outside the vaccine panel. We used a 1.4 Å probe, 960 sphere points per atom and radii of 1.70, 1.55, 1.52 and 1.80 Å for C, N, O and S. A nine-Cα patch’s projected footprint is the convex-hull area in its first two principal axes. We searched near individual Cα atoms and pair midpoints within 16 Å, varying minimum exposed area per position from 0 to 80 Å² by 10. We excluded the two terminal positions at both ends and positions 11–25. We required connectivity at 8 Å and agreement within 10% on each area. Overlapping [matched patches](surface.json) receive no independent statistical votes. The composite control changes only the X-ray window and fixes the EM criterion. We also report the X-ray arm by itself, any overlap with a gap and a separate scan of every disjoint contiguous nine-position window.

**Uncertainty and prediction.** Study blocks use the primary PubMed identifier with the accession as fallback if absent. The last author's normalized surname and first initial approximate a research group. We strip Jr., Sr., II and III suffixes. This brings both spellings of James E. Crowe Jr. together and separates eight sets of same-surname authors with different first initials. It cannot perfectly identify laboratories. We sort cluster representatives by accession before resampling and matching. We resampled whole blocks 20,000 times with replacement, discarded draws lacking either method and took percentile limits. For one representative per study or author group, choose the best resolution among incomplete cluster representatives. The one-sided exact test permutes method labels at fixed counts, using the total number of correctly assigned patterns as the statistic. Its null distribution enumerates the multivariate hypergeometric allocations of local, domain-scale and other patterns. The external test carries greater weight because the rule was chosen after the initial screen.

For paired sensitivity checks, maximize the count of distinct X-ray/EM pairs within 0.30 Å, then minimize the total absolute resolution difference plus 0.001 times the year difference. Repeat with deposition years within three years. Compare signed scores \(I(|M|\ge90)-I(M\subseteq W)\) between methods with a two-sided exact sign test on non-ties. For surface controls, compare each study’s X-ray local-only rate to its mean decoy rate with the same two-sided sign test. Apply Benjamini–Hochberg to the ten reported tests jointly. The tests overlap and this adjustment does not account for exploratory hypothesis selection.

For leave-one-last-author-group-out prediction, train only on other groups. Estimate EM probability by the fraction of EM models in each of the three signed-score categories, adding one success and one failure. Compare with similarly smoothed fractions among the nine nearest nominal resolutions. The task predicts **method** for incomplete models as a diagnostic of potential confounding. A classifier can learn to assign the residual category. The stricter fixed rule always gives that category zero credit.

## What the missing coordinates mean

A Fab contains paired heavy and light variable domains (Fv) connected at a flexible elbow to paired constant domains (CH1–CL). Across EM particles, changing elbow angles can blur the latter pair when the reconstruction is aligned on the target and Fv. Authors may focus refinement on the better-resolved region and omit the constant domains while retaining a longer declared construct. The [CrAI study](https://doi.org/10.1093/bioinformatics/btaf157) and [Kung et al.](https://doi.org/10.1038/s41467-025-63766-8) describe missing or poorly resolved constant regions. [Lin et al.](https://doi.org/10.1038/s41598-024-62045-8) illustrate how a complete rigid template can also be fitted into an antibody reconstruction.

The independent audit correctly identified domain co-omission in 38/38 clustered EM representatives and 60/60 deposits before clustering. The literal zero-coordinate claim was too strong. Of 38 representatives, 33 had a mapped light-chain constant sequence with zero positive-occupancy Cα positions. Four retained only boundary positions. In `6MJZ` these were the first two, and in `9CB1`, `8FR6` and `9CQ4` the first position alone. One record, `8H3M`, declared no light chain. Before clustering, 52 had a mapped CL with zero coordinates, seven retained one or two positions, and the same one lacked a light-chain declaration. No mapped copy retained a Cα beyond its second aligned position. In the atypical bispecific construct `8TNI`, CL aligned at the far end of a longer sequence and had no coordinates. Missing a declaration is distinct from leaving out declared residues.

Where EM did retain substantial CH1 coordinates, the same short loop could be absent. In the pre-cluster vaccine entry `7MPG` and external `9OJ9`, positions 15–20 were missing. `8HC6` lacked 16–21. `8TJO` lacked both 16–22 and 74–79, so it failed the strict local-only rule. These are examples of a common location for local gaps across methods. The contrast between methods chiefly concerns the scale of omission.

| EM panel | Complete models | Median resolution, complete | Median resolution, incomplete |
|---|---:|---:|---:|
| Vaccine | 3 | 3.40 Å | 3.04 Å |
| External | 5 | 3.60 Å | 3.27 Å |

The complete groups had **coarser** median resolution. For example, `9O7H` is complete at 4.80 Å. The resolution inversion is consistent with rigid-body docking, but the complete groups are small, global resolution is an imperfect measure of local support, and there is no per-deposit validation of the fitting pipeline. One informative comparison is `4JHW` versus `27RI`. The same upstream heavy sequence accompanies 0 missing CH1 positions at 3.60 Å by X-ray and 98 at 2.77 Å by EM. Specimen preparation and other experimental conditions were not controlled.

## Quantitative evidence

**Table 1. Conditional scores and complete-model counts**

| Panel and method | Clusters | Complete | Incomplete | Confined to 14–22 | Missing ≥90 | Other gaps | Hit rate among incomplete |
|---|---:|---:|---:|---:|---:|---:|---:|
| Vaccine X-ray | 19 | 5 | 14 | 10 | 0 | 4 | 71.43% |
| Vaccine EM | 22 | 3 | 19 | 0 | 19 | 0 | 100% |
| External X-ray | 115 | 55 | 60 | 51 | 0 | 9 | 85.00% |
| External EM | 28 | 5 | 23 | 2 | 19 | 2 | 82.61% |

The vaccine score was **85.71%** (95% study-block bootstrap interval 75.00%–100.00%). The external score was **83.80%** (74.07%–92.18%). Last-author block intervals were 75.00%–100.00% and 73.33%–91.93%. The joint point prediction cleared both cutoffs in the separate panel. These are descriptive intervals on the mean score. Exact marginal binomial intervals, treating cluster representatives as independent, were 41.90–91.61% for vaccine X-ray and 82.35–100.00% for vaccine EM. In the external panel they were 73.43–92.90% and 61.22–95.05%. These marginal intervals do not adjust for study dependence. In particular, the vaccine X-ray estimate is imprecise.

**All representatives.** Vaccine completeness was 5/19 (26.3%) for X-ray and 3/22 (13.6%) for EM (two-sided Fisher p = 0.436). External completeness was 55/115 (47.8%) and 5/28 (17.9%) respectively (p = 0.0050). The two completeness comparisons are descriptive additions with their own two-test BH adjustment. The corresponding q-values are 0.43619 and 0.0099199.

| Panel | X-ray local only, all | EM missing ≥90, all | Mean over all models | Mean among incomplete models |
|---|---:|---:|---:|---:|
| Vaccine | 10/19 (52.6%) | 19/22 (86.4%) | 69.5% | 85.7% |
| External | 51/115 (44.3%) | 19/28 (67.9%) | 56.1% | 83.8% |

Every **clustered representative** meeting the 90-position criterion lacked all 98 Cα coordinates. Before clustering, `27UC` retained positions 1–2 (96/98 missing), and `9NJ3` retained position 1 (97/98 missing). Of the 32 vaccine EM records passing that criterion before clustering, 30 lacked all 98 positions.

![Individual gap masks in both panels](figures/01_coverage.png)

**Figure 1.** Each row is one incomplete representative. Reading across a row shows the locations of the missing coordinates. Horizontal strips of uninterrupted color indicate whole-segment omission. The two left-edge marks in the vaccine X-ray panel are real failures of the rule, each missing only the first position.

**Human immunology cross-check.** We queried [IEDB B-cell](https://query-api.iedb.org/bcell_search?limit=1) and [T-cell](https://query-api.iedb.org/tcell_search?limit=1) records by the vaccine list’s PubMed identifiers, restricted to human hosts. The B-cell search returned 817 distinct assay IDs from 31 articles. The qualitative categories comprised 759 positive, 39 positive-intermediate, 13 positive-low, 4 positive-high and 2 negative records. No T-cell records matched that intersection. A missing database match does not constitute a negative assay. Article linkage alone does not equate an assay with a specific model. Restricting to the 23 cluster representatives whose PDB ID also appeared directly in the B-cell records gave 9/13 X-ray and 4/4 EM hits among incomplete models, for a score of 84.62%. No assay outcome was used to assign a structural label.

## Adversarial controls and ablations

**Table 2. Sensitivity of the two-method score and the separate X-ray control**

| Check | Vaccine complexes | External panel |
|---|---:|---:|
| Before clustering | 85.98% | 80.28% |
| 85% sequence similarity | 85.71% | 87.73% |
| 95% sequence similarity | 85.71% | 84.05% |
| Exact duplicates only | 83.21% | 83.04% |
| One incomplete model per study | 91.67% | 83.07% |
| One incomplete model per author group | 91.67% | 81.97% |
| Leave one author group out, range | 84.62%–90.91% | 82.85%–85.68% |
| Ignore first and last two positions | 91.67% | 84.52% |
| Most complete matching copy | 84.62% | 85.16% |
| Least complete matching copy | 83.33% | 81.88% |
| Matched resolution | 84.62% (13 pairs) | 80.95% (21 pairs) |
| Matched resolution and year | 100.00% (4 pairs) | 85.00% (10 pairs) |
| Surface control, X-ray decoy arm alone | 0.00% | 0.00% |
| Surface control, composite with fixed EM arm | 50.00% | 41.30% |

![Robustness checks with the prediction threshold and study-bootstrap intervals](figures/02_controls.png)

**Figure 2.** The two orange rows distinguish the X-ray decoy hit rate from the combined control with the EM criterion held fixed. Pair counts show the loss of overlap when matching both year and resolution.

**Surface exposure and size.** On intact 5WCA the target exposed 601.35 Å² with a projected footprint of 58.33 Å². Of 2,067 candidate patches, 11 met the geometric and area criteria. In the isolated-domain calculation the window had appeared to expose 702.23 Å². Two original decoys (1 and 5) sit against CL. Restoring the partner domains leaves them with only 426.66 and 446.71 Å² of exposed area, outside tolerance. In the corrected test **0.00%** of incomplete X-ray representatives in either panel had a nonempty gap set contained inside a matched patch. The unchanged EM arm contributes the entire 50.00% and 41.30% composite scores. The best disjoint contiguous nine-position window captured 14.29% and 1.67% respectively.

**Where the strict test misses real gaps.** The protruding E–F loop (72–80, original decoy 4) overlapped gaps in 2/14 vaccine X-ray representatives (`5GJS`, `7SEM`) and 4/60 external representatives (`4IOF`, `5XXY`, `8VWE`, `6FY3`). All six also had gaps in the A–B window, so none counted as an E–F-only match. The A–B window intersected gaps in 12/14 and 59/60. The A–B and E–F loops have mean Cα B-factors of 40.2 and 29.9 Å² respectively, and distances of 17.82 and 17.64 Å between the patch Cα centroid and the CH1 Cα centroid. The earlier multi-strand β-sheet controls tended to lie closer to the core and have lower B-factors. Surface area alone cannot match flexibility, loop topology or crystal contacts.

**Resolution and time.** Incomplete vaccine X-ray and EM models had median nominal resolutions of 3.05 and 3.04 Å. The external medians were 2.435 and 3.27 Å. Median deposition years were 2016.5 versus 2024.0 for vaccine models and 2016.5 versus 2023.0 externally. These 7.5- and 6.5-year shifts leave substantial scope for changes in software and modeling practice. At matched resolution 13/13 vaccine pairs favored the predicted ordering. Externally 19/21 favored it with two ties. The three-year caliper left just four favorable vaccine pairs (two-sided p = 0.125, inconclusive). Nine of ten external pairs favored the ordering with one tie.

**Study and antigen dependence.** Omitting HA, RSV F, hMPV F or parainfluenza F in turn gave 90.00%, 81.82%, 87.50% and 85.71%. This is a deletion diagnostic. Only one of two incomplete hMPV X-ray models met the local criterion, and no parainfluenza X-ray model was retained. We make no claim about every family.

**Shared authors and nuisance variables.** Under the original surname-only definition, 37/143 external representatives (25.9%) shared a group with the vaccine list. The corrected surname-and-first-initial key gives 35/143 (24.48%). After removing those representatives, 40/47 X-ray and 14/18 EM cases matched, for a score of 81.44%. Restricting to resolution pairs within the same vaccine antigen category gave 86.36% (11 pairs). Limiting to records with a PubMed identifier gave 84.62% and 84.01%. These additional sensitivity checks were performed after external scoring.

**Alternative copies and noncrystallographic symmetry (NCS).** Across 274 eligible deposits, 21 had matching copies in different gap categories. Choosing the most complete matching copy per representative yielded 84.62% and 85.16%. Choosing the least complete yielded 83.33% and 81.88%. For example, `6FY3` has 48 missing positions in chain A but none in D, and `5MP6` has 13 in A but none in C. The copy analysis holds cluster membership and representative deposit fixed. It includes all matching copies in a deposition, so a difference can reflect packing, modeling or a different matching antibody.

**Manual selection.** Scoring all 129 exact discovery matches before curation and clustering gave 37/46 X-ray and 40/44 EM hits (85.67%). The 66 curated entries scored 85.98% before clustering. Two excluded H7 HA crystal structures, `4R8W` and `6II8`, are Fv-only exceptions with 97 and 98 missing CH1 positions. Partial Fab modeling is not exclusive to EM. Three excluded EM deposits, `8VUE`, `9MML` and `9MMV`, have local-only gaps.

**Post-selection diagnostic.** With 22 vaccine and 55 external last-author groups, the pooled leave-one-group-out ROC AUCs for the gap feature were 1.000 and 0.900 (Brier losses 0.0103 and 0.0487). The nine-neighbor resolution comparator gave AUCs 0.299 and 0.735 (losses 0.3020 and 0.1709). A perfect discovery AUC is a consequence of choosing the feature after seeing the discovery masks. Holding out an author cannot remove this information. The resolution-only comparator is also vulnerable to changes in class proportions across small training folds. Only the external panel evaluates the previously fixed rule outside the discovery sample. Even there, the classifier’s probabilities were refitted in each training fold. These AUCs diagnose method information, without measuring biological predictability.

**Table 3. Exact tests and adjusted probabilities**

| Randomization or sign test | Vaccine p | Vaccine BH q | External p | External BH q |
|---|---:|---:|---:|---:|
| One representative per study | 5.7525e-8 | 1.4381e-7 | 1.2405e-13 | 6.2023e-13 |
| One per author group | 1.5464e-6 | 3.0929e-6 | 4.8831e-9 | 1.6277e-8 |
| Resolution pairs | 0.00024414 | 0.00034877 | 3.8147e-6 | 6.3578e-6 |
| Resolution and year pairs | 0.125 | 0.125 | 0.0039063 | 0.0043403 |
| Surface controls by study | 0.0019531 | 0.0024414 | 2.8422e-14 | 2.8422e-13 |

The study-level exact test had 25 matching patterns among 27 vaccine representatives and 63 among 75 external representatives. Its assignment counts and the unrounded estimates are in [metrics.json](metrics.json). Exchangeability under the null is an assumption. Small p-values measure association under that assumption. Forecast calibration requires fresh data.

## Alternative explanations and limitations

* Selection starts before coordinate analysis. Authors who declare only a variable fragment cannot enter this panel. Among records that declare the full sequence, the decision to mask a region or omit a domain can depend on the scientific question. Conditioning on a gap can amplify associations. Full-panel counts therefore matter as much as conditional percentages.
* Crystallization contacts, particle flexibility, focused refinement, restraints and template use can all change what is modeled. A coordinate can be included even where experimental support is weak. Contact with a partner could alter the true exposed area. The decoy geometry uses one intact reference Fab, and spatial patches may span several strands. The contiguous-window analysis addresses only the latter difference.
* Nominal resolutions are imperfectly comparable across methods. Neither the time-matched analysis nor author grouping eliminates laboratory, era, target-size or case-mix effects. The external set shares the archive and some author groups with discovery. A PubMed identifier may be missing, and name variants may split one lab or merge unrelated groups.
* The score is conditional on one sequence and curation convention. The data cannot show that a loop is physically absent, explain why individual depositors omitted it or establish an antigen-specific mechanism. Every clustered representative passing the domain-scale threshold loses all 98 positions. The two pre-cluster exceptions are insufficient to calibrate a boundary between 90 and 98.
* No neutralization, drift, stability or vaccine outcome is a model input or endpoint. Human assay linkage supplies context only. The analysis cannot support vaccine design recommendations.

## Prospective falsification

Freeze the sequence, chain choice, clustering and two cutoffs before opening an independent release window. Accumulate 100 new incomplete clusters per method with groups and antibody clusters disjoint from discovery and external panels. Record all complete models screened along the way. The numerical forecast misses if either count is below 60 or their sum is below 140. Publish all exceptions and report joint uncertainty. A miss with confidence limits crossing the threshold would call for a larger replication before inferring a stable population violation.

A separate blinded structural experiment can test why the pattern arises. Use a panel of already purified, noninfectious antibody–protein standards with the same constant sequence. Have independent facilities collect paired diffraction and EM data for identical material, where feasible. Give each modeling team the declared sequence and a prespecified reporting standard, with the comparison and other teams’ models withheld. Archive masks, withheld data and justifications for omitting segments. Score both the normal workflow and a blinded re-reading under shared inclusion criteria. Compare local support using method-appropriate independent data, including EM half-maps. If the archive pattern disappears under harmonized interpretation while the same samples are held fixed, a method-intrinsic explanation loses support. The archival forecast and this mechanistic experiment answer different questions.

## Reproducibility receipt

All analysis and rendering ran on Colab. Initial screening used the approved `sci-gpu` fallback while `lts-v2` was occupied. The complete analysis and final replay ran on `lts-v2` (AMD EPYC 7B12, eight logical CPUs, x86-64). The revised replay took 66.46 seconds with cached mmCIF downloads, including rendering and excluding queue and packaging time.

From the lane directory on the configured host, run

```sh
python3 ../colab_sci.py run --session lts-v2 --timeout 600 reproduce.py
python3 ../colab_sci.py download --session lts-v2 /content/conjecture_lab_science/lane3a_vaccines/results.zip results.zip
```

The [script](reproduce.py) also runs in a Colab Python environment with the listed packages. It installs an absent Gemmi or imageio-ffmpeg into a lane-local dependency directory. For a fresh replay use a clean `LANE_HOME` subdirectory. The script embeds both accession lists. It fetches current raw files for those IDs if the cache is empty. Archive revisions, IEDB revisions or differences in the numerical stack can change a result. Compare the downloaded record hashes with the study’s [data manifest](data_manifest.json) before treating any replay as identical. The original search responses include query IDs and may change even when the accession sets agree. The final [metrics](metrics.json) give full-precision estimates. Display values are rounded.

The [eight-page paper](paper.pdf) is compiled from [paper.tex](paper.tex) with pdfLaTeX. The [bundle receipt](SHA256SUMS) covers the paper, analysis, figures and supporting files.

**Software.** Python 3.13.18, Gemmi 0.7.3, Biopython 1.89, NumPy 2.4.6, SciPy 1.16.3, scikit-learn 1.6.1, requests 2.34.2, Matplotlib 3.10.0, Pillow 13.0.0 and imageio-ffmpeg 0.8.2.

| Pinned data | SHA-256 |
|---|---|
| [Search frames](screen.json) | `3e61aa3af9b3f7333bf32cfc2b47776e246bd2afb32a0412dc6127d4dabd9e0f` |
| [Eligible records](panel.json) | `35568a4ef5ab508681c797538009e3755eeadf2773c7484b61f6d10e6fb82ef0` |
| [Surface controls](surface.json) | `60ee6c6b18a27c2e7f506fbbf61ce2f0ccab1f264410dd4b4bd7ee9a983fd970` |

The [interactive display](animations/interactive.html) lets readers move the window while holding the EM criterion fixed. The [movie](animations/animation.mp4) reveals actual model masks in order of missing count. Frames do not represent molecular motion.

**Authorship and AI.** Jaime Nistal is the designated author. OpenAI Codex performed the database queries, code generation, computation, manuscript drafting and figure preparation. A [separate AI audit](REDTEAM_AUDIT.md) examined the original package, including 25 panel records and the reference Fab. Its verdict was `PASS_WITH_REVISIONS`. This revision corrects the surface geometry, group definition and reporting problems. The audit refers to the earlier package. Its literal CL count and surname-only overlap are reconciled above. It has no human peer review or formal verification. No laboratory experiment was performed.
