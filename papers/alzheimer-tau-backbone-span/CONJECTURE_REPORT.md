# The KDR arc in the Alzheimer tau fold

**Jaime Nistal · Conjecture Lab · 20 December 2026**  
Computational conjecture · Neuroscience / Alzheimer’s disease / structural biology / cryo-EM  
Slug `alzheimer-tau-backbone-span` · Awaiting human peer review

## One testable prediction

**In at least nine of the next ten independent human brain specimens containing both Alzheimer-fold assemblies, the within-chain Cα centroid distance from the 347–349 KDR β-arc to the 368–370 reference will be at least 2.5 Å longer in straight filaments than in paired helical filaments.**

Let $x_i$ denote the Cα position of residue $i$ in a single tau chain, in conventional 441-residue numbering. Define

$$
c_j = (x_{j-1}+x_j+x_{j+1})/3, \qquad D=\lVert c_{348}-c_{369}\rVert_2.
$$

A reconstruction contributes the median $D$ across eligible chains. For each new specimen let $\Delta$ be the straight filament (SF) median minus the paired helical filament (PHF) median. Lock one reconstruction of each type before measuring. The prospective criterion is $\sum_{i=1}^{10} \mathbf{1}[\Delta_i \ge 2.5\,\mathrm{Å}] \ge 9$. This is a prediction for a specified replication batch. It does not estimate a population success rate.

**Significance if true.** If the shift persists in blinded fits without inherited local restraints or extra symmetry, it would link the packing of two tau strands to the position of a specific turn within each chain. The prediction concerns structure. The measurement cannot establish a clinical diagnosis or a causal effect on neurons.

## Executive summary

In all 11 comparisons of human brain reconstructions, the KDR β-arc at residues 347–349 lay farther from a relatively stable 368–370 reference in straight filaments than in paired helical filaments. The mean difference was 3.525 Å across nine study groups (two-sided sign-flip p = 0.00390625) and 3.555 Å across three laboratory groups (p = 0.25). Shared modeling templates and assembly-specific symmetry limit the evidence for a biological difference. A blinded study in new specimens could test the proposed 2.5 Å criterion.

The small study-group p-value assumes that each study group can change sign independently under the null. Five groups share one laboratory network and three others share a second. **Three laboratory groups are too few to establish independent replication.** Across the 22 maps, local alignment raised the mean cross-correlation by 0.626 at the KDR turn and only 0.019 at the reference. The density signal supports a relative displacement, with uncertain magnitude. The worst choice of chains leaves only 0.064 Å above the proposed minimum.

The first cutoff for classifying the Alzheimer fold failed on P301L. Applying the narrower human-tissue cutoff to two laboratory V337M PHFs also gave errors. We retained these counterexamples.

![Backbone landmarks and the tissue panel](figures/01_backbone.png)

## Prior work and novelty audit

Verified 2026-12-20. Fitzpatrick et al. [1, DOI 10.1038/nature23002](https://doi.org/10.1038/nature23002) compared the two protofilament cores directly. Falcon et al. [2, DOI 10.1007/s00401-018-1914-z](https://doi.org/10.1007/s00401-018-1914-z) extended the shared fold across cases. The assemblies differ in their packing interfaces. The two windows here lie outside those interfaces. Shi et al. [11, DOI 10.1038/s41586-021-03911-7](https://doi.org/10.1038/s41586-021-03911-7) classified folds across tauopathies. Sugiyama et al. [13, DOI 10.1038/s41598-024-58221-5](https://doi.org/10.1038/s41598-024-58221-5) already compared 5O3L and 5O3T using linking numbers and highlighted a change in repeat R3. They also found a consistent change in side-chain orientation relative to the Cα backbone at the contact region. Both windows in the proposed measurement are downstream of R3. The 347–349 arc lies in R4 and the 368–370 reference immediately follows it. Falcon et al. reported little structural variation between people with AD, so additional deposits may amount to repeated fits of the same two conformations.

The narrower proposal is a signed threshold on one internal span, applicable within the Alzheimer fold and checkable by matching patches of experimental density. I found no earlier specification of this paired 2.5 Å criterion. The [full audit](prior_work_audit.md) supplies the numbered bibliography, search queries, article-level comparisons and catalog check. All 23 cited DOI records were verified against Crossref. The supplied 270-title catalog yielded zero topic matches. Priority remains provisional.

## Data and computational methods

**Frozen search.** On 2026-12-20 the RCSB Search API returned 253 entries matching human tau accession P10636 and electron microscopy. The analysis fetched all of those coordinate files and 26 selected controls from RCSB. The query is complete for those filters on that date. It can miss unlinked fragments and includes complexes, laboratory material and truncated chains. It does not constitute a census of every amyloid protein or every case of human disease.

**Inclusion.** We used the first deposited coordinate model and author residue numbers. We required K347–D348–R349 and N368–K369–K370 Cα coordinates on the same chain. This excludes other proteins in complexes. 208 tau-linked entries contained these anchors. Based on deposition titles, source articles and the [Amyloid Atlas](https://people.mbi.ucla.edu/sawaya/amyloidatlas/), the human brain panel included 96 entries, of which 95 qualified (764 chains). 9GG6 lacked the required landmarks. The panel includes tissue-derived fractions and ex vivo ligand exposures. Six additional PHF records with unclear tissue provenance were kept as context. All six fell on the PHF side of the early PHF–SF cutoff. Labels follow the deposits. For example 7U0Z is PSP, 7P67 is GGT type 2, 7P6D and 7P6E are AGD, and 7P6A–C use the LNT deposition label for the group called GPT in structural comparisons [13]. The triple filament 9EOE is a separate assembly. Complete assignments, including negative results, are in [entries.json](data/entries.json) and [data_manifest.json](data_manifest.json).

**Discovery and pivot.** We used 15 Alzheimer-fold entries and 15 other structures released in 2017–2021 with complete 306–378 cores. We scanned all 1,891 pairs of three-residue centroids with centers 307–377 at least ten residues apart. We maximized the gap between the two groups’ chain ranges, allowing either orientation. Equivalently the score is the larger of $\min B-\max A$ and $\min A-\max B$. The winner, centers 348 and 369, left 11.116 Å between extrema 32.874 and 43.991 Å. The midpoint 38.433 Å failed on 9GG0 at 35.399 Å, a distinct P301L fold [12]. The incomplete early model 7P6E was excluded from the screen but is measurable at the selected sites.

Inspection showed two clusters within the Alzheimer fold. For PHF versus SF, we took the midpoint between the largest early PHF and smallest early SF entry medians (30.605674 Å). Later releases constitute a retrospective temporal check. Their measurements were visible when this question was chosen, so they cannot serve as a blind validation. A 34 Å upper boundary for the combined cluster is explicitly post hoc. The prospective conjecture uses the within-pair change. Its 2.5 Å minimum is a deliberately rounded prediction below the smallest observed primary pair change. It is not a fitted confidence bound.

**Unit of analysis.** A comparison uses matched study context and morphology, without assuming every pair is proven to come from one donor. We paired untreated entries where possible and kept exposures matched. We used 7NRS as the primary PART conformation. Structural repeats are not independent samples. Of 12 initial comparisons, the pair 6VHL/6VI3 was removed from inference because 6VI3 reuses EMD-0260 from 6HRF [2,3]. We averaged the two Shi comparisons and the two Ghosh comparisons within their respective publications and treated the football deposits as one group. This leaves nine equally weighted groups.

**Research teams.** We clustered study means by depositing team and publication, using the labels below as proxies for shared methods. The [9R8A](https://www.rcsb.org/structure/9R8A) and [9R8D](https://www.rcsb.org/structure/9R8D) football deposits list Qi C., Scheres H.W.S. and Goedert M., investigators also on the Qi 2025 paper [9]. The primary citation is “To Be Published” with no article DOI as of the audit date. We retained them as one unpublished series within the same Cambridge laboratory, and also fitted the analysis without it.

| Laboratory grouping | Study groups | Number | Mean Δ (Å) |
|---|---|---:|---:|
| LMB Cambridge | Fitzpatrick, Falcon, Shi, Qi, 9R8 | 5 | 3.475 |
| Indiana | Hallinan, Fernandez, Hoq | 3 | 3.581 |
| UCSF / Gladstone | Ghosh | 1 | 3.610 |

We first averaged study means within each laboratory and then gave the three laboratory means equal weight. Collaborations and shared templates may extend across these boundaries. The labels describe analytical clusters, not three proven independent pipelines.

**Uncertainty and multiplicity.** We resampled whole groups with replacement 50,000 times (seed 348369) for a percentile interval on the mean. Under the conditional null of exchangeable direction, we applied every one of the 512 group sign assignments to all 1,891 distance contrasts simultaneously. We compared the observed absolute mean to its own null and to the maximum absolute mean over the family for each flip. We also computed Benjamini–Hochberg adjusted q values. These are exploratory randomization calculations under a symmetry assumption. They do not correct for the change in scientific question, undisclosed shared donors or common refinement templates. [Full contrasts and null](data/sign_flip.json).

**Density check.** We downloaded the 22 corresponding EMDB primary maps. In each map, we selected the eligible chain whose 306–378 centroid was closest to the map center. We fitted a proper rigid transform by least squares on residues 306–378, omitting positions 344–352 and 365–373. For each source centroid we compared a sphere of density on a 1 Å grid to the target map by normalized cross-correlation using trilinear interpolation. We searched integer translations within 4 Å of the rigid prediction, then refined continuously by Nelder–Mead. The two displaced centers give a change in separation. We averaged the forward estimate and the negative of the reverse estimate, repeating this process at radii 5, 6 and 7 Å. We use 6 Å to display the middle of the three radii, following the original analysis order. There was no preregistered selection rule or external calibration. All three estimates are reported because 6 Å gives the largest minimum. The excluded neighborhoods prevent directly supplying the target endpoints to the fit. Source landmarks and the surrounding alignment still use the deposited model. This check tests consistency within the same data. [Registration details](data/registration.json).

## Results and quantitative evidence

The 31 PHF entries spanned 27.268–30.109 Å and the 13 SF entries 31.761–32.874 Å. The smallest separation between the entry ranges was **1.652 Å**. The early midpoint classified 15/15 early entries and 29/29 later entries correctly (later AUROC 1.000). Each denominator counts models.

The least favorable chain difference is the smallest eligible SF span minus the largest eligible PHF span in that pair. The density column uses the 6 Å radius. All distances are in Å.

| Series | PHF | D | SF | D | Δ median | Δ worst chains | Δ density |
|---|---|---:|---|---:|---:|---:|---:|
| AD 2017 | 5O3L | 28.125 | 5O3T | 31.852 | 3.727 | 3.727 | 3.100 |
| AD 2018 | 6HRE | 28.846 | 6HRF | 32.871 | 4.024 | 4.024 | 3.126 |
| PrP-CAA | 7MKF | 28.629 | 7MKG | 32.114 | 3.485 | 3.162 | 2.986 |
| PART | 7NRQ | 29.140 | 7NRS | 32.180 | 3.040 | 2.973 | 3.076 |
| APN-1607 | 7NRV | 29.056 | 7NRX | 32.664 | 3.608 | 3.304 | 3.211 |
| Down syndrome I | 8SEH | 28.107 | 8SEI | 31.761 | 3.654 | 3.420 | 2.638 |
| Down syndrome II | 9BXI | 28.609 | 9BXO | 32.535 | 3.926 | 3.818 | 3.598 |
| Down syndrome III | 9BXQ | 29.536 | 9BXR | 32.830 | 3.294 | 3.211 | 3.467 |
| Inherited AD | 9CZI | 28.597 | 9CZL | 32.200 | 3.603 | 3.591 | 3.550 |
| V337M | 9EO7 | 28.804 | 9EO9 | 31.776 | 2.972 | 2.564 | 1.997 |
| Football series | 9R8A | 29.415 | 9R8D | 32.742 | 3.327 | 2.995 | 3.036 |

### How much evidence is independent?

| Exchangeable unit | Units | Mean Δ (Å) | Two-sided exact p |
|---|---:|---:|---:|
| Study group | 9 | 3.525 | 0.00390625 |
| Laboratory group | 3 | 3.555 | 0.25 |
| Study group excluding unpublished 9R8 | 8 | 3.550 | 0.0078125 |

The nine-group mean has a 95% group bootstrap interval of 3.338–3.705 Å. That interval does not account for dependence within laboratories. All signs agreed at either level. Two of 512 assignments were as extreme under study exchangeability and two of eight under laboratory exchangeability. Both p-values are at their attainable two-sided minima. The latter analysis is underpowered. Leaving out 9R8 changes the effect little but does not remove the dependence.

Under the nine-group model, the family maximum p was 0.00390625 and the BH q was 0.0102736. Of the 1,891 correlated spans, 710 had positive contrasts in every group. The later subset alone had five study groups, all positive (two-sided p = 0.0625). This retrospective split provides limited evidence.

### Where the structural difference lies

**The 347–349 KDR β-arc is displaced relative to a nearly static 368–370 reference in the fitted frame.** After alignment outside both neighborhoods, local translation improved forward mean map cross-correlation (CC) by **+0.626 at 348 and +0.019 at 369** (about +0.63 versus +0.02). The reference already aligned well. CC gains describe the improvement in fit, not a displacement in Å or direct observation of motion over time.

For each entry we took the chain median of each Cα distance within residues 369–378. The mean absolute SF–PHF change across all 45 pairs of residues was 0.423 and 0.155 Å for the first two comparisons (about 0.15–0.42 Å), and 0.052–0.423 Å across all eleven. This supports relative internal rigidity. A rigid segment could still translate as a unit.

**The chosen span is not the largest within-fold contrast.** The following entries are changes in chain-median distances from the single Cα at D348 to each indicated Cα. These differ from the three-residue centroid metric.

| PHF → SF | 313 | 314 | 315 | 316 | 369 |
|---|---:|---:|---:|---:|---:|
| 5O3L → 5O3T | 4.408 | 3.110 | 3.593 | 2.874 | 3.557 |
| 6HRE → 6HRF | 4.715 | 4.157 | 4.978 | 4.714 | 4.313 |

Residues 313–317 form one strand at the SF interface [1]. Peak increases in the 313–316 window were about +4.4 Å at 313 in the first pair and +5.0 Å at **315** in the second. The change to 313 alone in the second pair was +4.715 Å. The earlier between-fold screen had already fixed centers 348 and 369. Keeping that choice avoids selecting a larger endpoint after inspecting the within-fold contrasts. The shift relative to R3 also connects this observation to [13].

![Study pairs and local density estimates](figures/02_pairs.png)

## Adversarial controls and ablations

### Density sensitivity

| Radius (Å) | Positive | Minimum Δ (Å) | Median | Maximum | Mean CC gain at 348 | At 369 |
|---|---:|---:|---:|---:|---:|---:|
| 5 | 11/11 | 0.824 | 3.184 | 3.671 | +0.630 | +0.023 |
| 6 | 11/11 | 1.997 | 3.100 | 3.598 | +0.626 | +0.019 |
| 7 | 11/11 | 1.761 | 3.132 | 3.513 | +0.605 | +0.016 |

Every minimum came from V337M. At 6 Å the 9EO7 → 9EO9 patch at 348 began anticorrelated (CC **−0.532**) and reached +0.840 after local fitting. This is the most questionable registration. The discrete search used a 4 Å radius, followed by continuous refinement. Rigid alignment preserves distances but seeds that search. A neighboring feature or an adjacent rung about 4.7 Å away could attract the fit. Shared templates could influence the initial alignment. The 0.824 Å minimum at 5 Å shows why sign agreement alone cannot validate the 2.5 Å model threshold.

### Two specific risks of reconstruction bias

**Restraints at the measured site.** The [Fitzpatrick et al. Methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC5552202/) [1] state that “ϕ/ψ angle restraints were imposed for … the three-residue β-arc, ₃₄₇KDR₃₄₉.” They used dihedral angles from [PDB 1QRE](https://www2.rcsb.org/structure/1QRE), a γ-carbonic anhydrase crystal structure. The measured turn is exactly the restrained segment. The restraint acts on local angles rather than fixing the centroid distance directly. A model used as a starting template can transmit this geometry to later fits. Hallinan et al. [4] used 5O3L for their PHF fits. Agreement across studies cannot by itself distinguish inheritance from a physical displacement.

**Helical symmetry and local order.** In the original PHF reconstruction an additional approximate 2₁ screw related the strands, with roughly half a rung of rise and nearly 180° of twist. The SF lacked that operation. Fitzpatrick et al. [1] also described greater disorder in the second SF protofilament's β-helix, which contains the measured turn. Across all three laboratory groups the distinction in packing is tied to the PHF/SF label. Imposed symmetry is strongly confounded with that label. **Ten of eleven PHFs** report half-rise parameters (2.0–2.7 Å and 170–190° in absolute twist), compared with zero of eleven SFs. There is an important exception. [7MKF](https://files.rcsb.org/validation/view/7mkf_full_validation.pdf) reports 4.77 Å and −1.20°, and 7MKG reports 4.79 Å and −1.07° [4]. Their paired difference is +3.485 Å. This exception weakens a symmetry-only explanation, although the 5O3L starting model remains a concern.

Within-entry chain spread (maximum minus minimum D) was **0.0006–0.0011 Å** in PHFs 5O3L, 6HRE and 8SEH. SFs 7NRS, 7NRX, 9CZL, 9BXO, 8SEI, 9R8D and 9EO9 spanned **0.023–0.815 Å** (approximately 0.02–0.82 Å). These are example sets. In the complete pair table the SF spreads for 5O3T and 6HRF were also below 0.001 Å, and PHF 7NRV had a spread of 0.433 Å. Symmetry-related copies cannot serve as independent replicates.

### Chain sensitivity and additional controls

1. **Worst chain selection.** The smallest median difference was 2.972 Å. For V337M, 9EO7 contains one eligible PHF chain at 28.804 Å. The two 9EO9 SF chains measure 31.369 and 32.183 Å, separated by 0.815 Å before rounding. Neither has the median value of 31.776 Å. Using the smaller SF chain gives **2.564 Å**, only **0.064 Å** above 2.5 Å. We retain the median criterion. Future models containing just one SF protofilament could miss it.

2. **Method, resolution and scale.** All primary models use electron microscopy. Restricting to the overlapping reported resolution interval 2.68–3.55 Å gave 40/40 correct. In 7 comparisons differing by at most 0.21 Å in resolution, the smallest shift was 3.040 Å. Scaling by 3.8 Å divided by the chain's median adjacent Cα step left a minimum change of 2.953 Å and 44/44 correct.
3. **Dependence and geometry.** Dropping one entire study group at a time gave means of 3.463–3.594 Å. The unsmoothed distance between D348 and K369 alone gave changes of 2.860–4.313 Å. Swapping in the alternative PART model or the pronase-treated PHF gave 3.040 and 2.795 Å respectively. Chain-level ranges were 27.184–30.109 and 31.369–33.072 Å for PHF and SF. No chain was given a separate statistical vote.
4. **Other folds and laboratory controls.** Among 50 other human fold models the smallest distance was 35.399 Å (9GG0). The 9EOE triple filament scored 28.114 Å. Laboratory PHF 7QL4 scored 28.588 Å and CTE-like 7QJW 45.030 Å. Crucially, recombinant V337M PHF 9EOH scored 32.252 Å, on the SF side, although the tissue V337M PHF 9EO7 scored 28.804 Å [9]. A second V337M PHF from seeded murine neurons (33WM) also scored above the cutoff at 31.433 Å. These observations rule out universal transfer to laboratory structures.
5. **Sequence-independent decoys.** We measured the same span in every contiguous 24-residue window of the first eligible chain of each control, using the first and last three residues. We required continuous numbering and successive Cα steps below 4.5 Å. Windows overlap. Counts describe geometric coincidences. Short spans occur outside tau, so tau identity and residue registration are essential. Globular controls are matched on window length only.

| Control | Windows | Below 34 Å | In 27–33 Å band |
|---|---:|---:|---:|
| Aβ | 44 | 23 | 2 |
| TDP-43 | 302 | 233 | 37 |
| globular | 785 | 732 | 24 |
| solenoid | 1347 | 1300 | 155 |
| α-synuclein | 163 | 88 | 23 |

![Resolution support and sign-flip null](figures/03_controls.png)

### Ligand cross-check

For three deposited complexes, we took the minimum distance from each centroid to a ligand heavy atom over all copies. These checks do not measure affinity. APN-1607-associated 7NRV and 7NRX also retain the paired shift [5].

| PDB | Ligand | D (Å) | Closest to 348 center (Å) | Closest to 369 center (Å) |
|---|---|---:|---:|---:|
| 8FUG | GTP-1 | 29.152 | 11.454 | 17.011 |
| 8UQ7 | MK-6240 | 27.268 | 11.739 | 15.811 |
| 8BYN | flortaucipir | 44.114 | 19.940 | 19.379 |

The endpoints describe protein geometry. Even the nearest modeled ligand atom in these comparisons is over 11 Å from the corresponding centroid. The data give no evidence of direct ligand bridging, a shared pharmacophore, blood–brain barrier penetration or PET selectivity [19–22].

## Alternative explanations and limitations

Common refinement templates can preserve differences from early structures, including differences too small to resolve reliably in any one map. Repeated depositors and overlapping specimens could reduce the effective group count. Coordinates near a turn can move with model restraints. Different helical symmetries, sharpening, pixel calibration, ligand exposure or extraction could shift the apparent bend. Local map comparisons use processed maps, can follow adjacent density and cannot remove shared starting-model bias completely. Model curation favors well-resolved examples. A single distance cannot assign an arbitrary protein fold. The football series contains both PHF/SF and CTE-type deposits. The fold cannot establish a diagnosis.

## Experimental falsification protocol

Use an independent archive of human postmortem cryo-EM datasets with appropriate consent and institutional oversight. Before looking at the distance, register ten consecutive independent donors for whom both assemblies can be resolved and both triplets are assigned unambiguously. Use separate readers to assign the assembly from the interface while masking the two test regions. Have two blinded teams fit independent half-maps without PHF-specific or SF-specific templates or 1QRE-derived restraints at the test regions. Use matched full-rise processing without the extra PHF screw for the primary comparison, then repeat with the usual symmetry settings. Record the span for each resolved protofilament separately. Lock one reconstruction of each type per donor by an agreed map-quality criterion. Record resolution, all exclusions and disagreement between teams. Measure the median span within each reconstruction and average the two teams' paired differences for the donor.

**Refutation rule.** Two or more donors below +2.5 Å refute the stated batch prediction. Nine or ten passes support it provisionally. If the span changes direction with starting template, or half-map uncertainty overwhelms the difference, treat the physical interpretation as unresolved even if the coordinate criterion passes. A separate blinded test could compare single-chain fits to independent maps while withholding the two windows and check whether the observed density prefers the predicted displacement. This is a structural experiment with no clinical endpoint.

## Reproducibility receipt

The released [reproduce.py](reproduce.py) ran end to end on Colab `lts-v2` and produced the released metrics, processed structural tables, figures and both animations in one run. We checked its output archive against the remote SHA-256 and verified that the six original structural tables were byte-identical. The separate literature audit records the search session. From this directory run

```sh
python3 /Users/jaime/.t3/projects/lefttosolve/.run-work/conjecture_lab_science/colab_sci.py run --session lts-v2 --timeout 600 reproduce.py
```

The script writes under `/content/conjecture_lab_science/lane2_alzheimers/result/` on Colab. Set `TAU_ROOT` for another workspace. The numerical and rendering run took 57.678 seconds with cached downloads, excluding queue time and transfer. Hardware was AMD EPYC 7B12 with 8 logical CPUs. Python 3.13.18 ran on Linux-6.6.159+-x86_64-with-glibc2.39. Dependencies were biopython 1.89, imageio-ffmpeg 0.8.2, matplotlib 3.10.0, numpy 2.4.6, pillow 13.0.0, requests 2.34.2, scipy 1.16.3, FFmpeg n9.0.2-17-g2a571b6068-20260930. A fresh run fetches the frozen IDs from public servers. Check for later file revisions before comparing numerical results.

[Data manifest](data_manifest.json) contains individual raw and processed SHA-256 digests. The sorted, space-separated PDB search ID list has SHA-256 `1e1638d5fe69d74056083bae6324a792facdf08cf832bf8d6d4bbb67ba1c26d0`. The processed entry table has SHA-256 `284e3f2bd633fc7e9af6578e354b2292052443ee4b4e971d0f1e0632a09f1b7b`. Full precision is retained in [metrics.json](metrics.json). Tables use rounded values. The [offline explorer](animations/interactive.html) and [film](animations/animation.mp4) show actual coordinate traces.

**Independent red-team receipt.** On 2026-12-20 a separate AI reviewer (Claude Opus 5.5) returned `PASS_WITH_REVISIONS` on the earlier version. Its independent parser checked 41 entries locally and 18 on Colab with overlap. It reported a maximum coordinate-derived span discrepancy of 2.8 × 10⁻¹⁴ Å, verified 24 map assignments and checked all 23 article DOIs. The [original audit](REDTEAM_AUDIT.md) documents its methods. Recalculation for this revision locates the second interface maximum at residue 315 and identifies 7MKF as a full-rise exception. The review did not independently reconstruct the maps or constitute human peer review.

**Disclosure.** OpenAI Codex analyzed the data, wrote the code and drafted the manuscript. A separate AI model audited the first version. Jaime Nistal is the project-designated author. Human peer review is pending.
