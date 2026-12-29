# Half the local staggering

**A one-sided mass rule reduces large errors in heavy nuclei but loses to a global curve on newly measured masses**

Jaime Nistal · Conjecture Lab · 2026-12-20 · Computational conjecture · revised after independent AI review · no human peer review

Slug **half-the-local-staggering**  
Nuclear physics · experimental mass evaluations · nuclear structure · empirical proton–neutron interactions · spatial validation

## Conjecture

For a new set of measured heavy nuclei with \(Z\ge68\), \(A\ge42\), \(N-Z\ge5\) and eight measured inward neighbors, adding the average of the local and global parity estimates to the smooth background will lower pooled one-step mass-excess RMSE by at least 10% relative to a single transverse Garvey–Kelson prediction.

Here “inward” always means stepping toward smaller neutron excess. The claim concerns atomic ground-state mass excess in keV conditional on available neighbors. The numerical target is an aggregate ratio, RMSE(half) / RMSE(GK) ≤ 0.90. No bound is claimed for a particular isotope.

The Fu and Jiao three-neighbor formulas already clear the 0.90 target on the heavy holdout (RMSE ratios 0.875 and 0.886 relative to single GK). The half rule gains only 6.18 and 7.84 keV over them, entirely on odd-A targets. Both published calibrations used tables covering the heavy region. We excluded that region when fitting the half rule. A successful test against single GK would therefore leave the value of the half weight unresolved.

**Scope after attempted falsification.** The [original checkpoint](work/lock.md) also required improvement over a three-term smooth control on the heavy AME2020 holdout. Both numerical targets were met there. After seeing the AME2026 outcome, we dropped the smooth comparison that failed and retained the GK comparison that passed. The 24 cases used for that choice cannot independently confirm the narrowed conjecture. Future measurements are required. The coefficients, orientation, mass cuts and heavy-region boundary stayed fixed.

## Executive summary

A square of four neighboring masses measures the change in the cost of adding one neutron when the proton number changes by one. Across the nuclear chart this mixed difference has a smooth trend and a strong alternating component. Copying the value of a nearby square, as the transverse Garvey–Kelson (GK) relation does, also copies local disturbances. We test a different prescription. Estimate the alternating component from three observed squares, shrink it halfway toward a global parity curve and restore a smooth background.

On **606 heavy nuclei** excluded from coefficient development, root-mean-square error (RMSE) fell from **145.66 keV** for one transverse GK estimate to **121.25 keV** for the half rule. The reduction was **16.76%** (95% spatial bootstrap interval 6.99 to 24.22%). It exceeded the proposed 10% on this sample, but the interval crosses 10%. A calibrated diagonal correction reached 123.17 keV. With information on both sides, averaging all eligible GK estimates reached 67.35 keV.

Large misses drive the result. The rule was closer on **323/606** targets (53.3%). Median absolute error fell from 85.21 to 80.90 keV, a 5.1% reduction. Gold supplied 35.7% of the net reduction in squared error.

Fu scored 127.44 and Jiao 129.09 keV. The Fu and Jiao three-neighbor formulas already clear the 0.90 target on the heavy holdout (RMSE ratios 0.875 and 0.886 relative to single GK). The half rule gains only 6.18 and 7.84 keV over them, entirely on odd-A targets. Both published calibrations used tables covering the heavy region. We excluded that region when fitting the half rule.

Removing the local term lowered RMSE in both transfers. Global parity alone scored 133.53 versus 164.43 keV on 11 cases in 2016–2020 and 142.51 versus 154.63 keV on 24 cases in 2020–2026. The local-only rule had the largest error among the non-GK variants in both tests. Only 6 of these 35 targets were heavy. The earlier AME2020 extrapolations scored 148.53 keV. We narrowed the conjecture to the GK comparison after seeing AME2026. These data helped select the claim and cannot independently confirm it.

### Significance if true

The rule could help trace large errors in a one-sided mass estimate to individual neighboring measurements. Analysts already have three-neighbor formulas from Fu and Jiao within about 5–6% in heavy-region RMSE, as well as AME’s own extrapolations for missing masses. The results do not establish an accuracy advantage at the measurement frontier.

![Map of one-step mass errors and the heavy-region comparison](figures/chart.png)

*Figure 1.* Blue indicates a smaller absolute error for the proposed rule, orange a smaller error for GK. The color scale clips at ±160 keV. All chart positions are shown, including those with no usable mass. Open circles locate the 62 eligible AME2020 gaps. Of those, 24 have experimental masses in AME2026. The [explorer](animations/interactive.html) shows the 64 current gaps using 2026 inputs. The map includes the development region. The right panel uses only \(Z\ge68\).

## Exact rule

Let \(M_{ij}\) be the AME ground-state atomic mass excess at \((Z+i,N-j)\), \(0\le i,j\le2\). Set \(A=Z+N\). Define four adjacent unit differences and two functions of the target's mass number,

\[
 D_{ij}=M_{ij}-M_{i+1,j}-M_{i,j+1}+M_{i+1,j+1},\quad i,j\in\{0,1\},
\]
\[
 S(A)=\frac{60000-90000A^{-1/3}}{A},\qquad
 P(A)=\frac{(-1)^{A+1}}{\sqrt A},\qquad
 C=D_{11}-\frac{D_{10}+D_{01}}2 .
\]

The proposed relation, in keV, is

\[
\boxed{\widehat M_{00}=M_{10}+M_{01}-M_{11}+1.06S(A)+1500P(A)+\tfrac14 C.}
\]

In the usual positive-binding convention \(D_{00}\) corresponds to the unit double difference evaluated at \((Z+1,N)\). This explains the sign \( (-1)^{A+1} \). Linear nucleon rest-mass terms and purely \(Z\)-dependent electron terms cancel. The nine coefficients in the mass part of **observed minus predicted**, with \(i\) indexing rows and \(j\) indexing columns, are

\[
 W=\tfrac18\begin{pmatrix}8&-7&-1\\-7&4&3\\-1&3&-2\end{pmatrix}.
\]

All row and column sums vanish. A contribution depending only on \(N\) or only on \(Z\) cancels exactly. The prediction itself uses the eight off-target entries with opposite signs. The code checks both this expansion and the GK expansion against every test stencil.

### Why half?

If each square contains the same smooth component and a locally constant alternating amplitude \(u\) in the target's sign, \(D_{11}=S_0+u\) and \(D_{01}=D_{10}=S_0-u\). Thus \(C/2=u\). The global parity estimate is \(3000P\). Our prescription takes their arithmetic mean. The local estimator suppresses a common offset but retains gradients and many-body structure. The local estimate shares data with the target difference, so one cannot infer an optimal weight by assuming independent errors.

The weight was **chosen empirically**. Exploratory fits on lighter nuclei compared inverse powers 1/2, 2/3 and 1, cuts at all masses, 42 and 100, and unrestricted functions of the three inward differences and parity. The unconstrained fit of \(S,P,C\) on 1,007 development cases gave 1.063904, 1444.109782, 0.253085, respectively. We rounded these to \(1.06,1500,1/4\) for the rule. The physical argument motivates the contrast. It does not derive the numerical constants. [The dated analysis checkpoint](work/lock.md) was written after this exploration and before heavy-region scoring. It is an internal record, without an external time stamp or formal preregistration.

## Prior work and novelty audit

Verified 2026-12-20. [Garvey et al.](https://doi.org/10.1103/RevModPhys.41.S1) established local cancellations. [Morales et al., Eq. 1](https://arxiv.org/pdf/0904.0419) give the six-mass relation equivalent here to \(\widehat D_{00}=D_{11}\). [Stoitsov et al., Eq. 3](https://arxiv.org/pdf/nucl-th/0611047) give the volume and surface symmetry trend for averaged proton–neutron interactions, including the SkP coefficients used for \(S\). Its application to single squares with scale 1.06 is empirical. [Cheng et al.](https://doi.org/10.1103/PhysRevC.91.024314) already relate odd–even staggering to GK residuals. [Wu, Changizi and Qi](https://doi.org/10.1103/PhysRevC.93.034334) distinguish this unit difference from the paired, averaged filter. [Jiao](https://doi.org/10.1142/S0217732318501560) gives both an even- and an odd-mass equation and quotes the averaged [Fu et al. relation](https://doi.org/10.1103/PhysRevC.84.034311). We checked both constants and the parity assignment against [Arima and Zhao, Fig. 2](https://doi.org/10.1088/1742-6596/403/1/012045). [Bentley et al.](https://arxiv.org/abs/2603.07015) optimize combinations of GK relations on larger grids.

The candidate contribution is the **specified mixture with its nonzero smooth and parity terms, on a one-sided grid**, and the quantitative transfer test. I found no matching equation in the material inspected. Generalized relations or work outside the search could anticipate it. The [full audit](prior_work_audit.md) records sources, queries, coverage limits, and the check against all 270 entries in the supplied catalog.

## Data and computation

- The [AME2020 mass table](https://www-nds.iaea.org/amdc/ame2020/mass_1.mas20.txt) contains 3,558 rows including the free neutron. The [NUBASE2020 table](https://www-nds.iaea.org/amdc/ame2020/nubase_4.mas20.txt) has 5,843 rows, including 3,558 ground records and 2,285 other state records. Only state index 0 qualifies.
- We excluded 1,008 estimated AME masses and the zero-uncertainty reference, leaving 2,549 positive-uncertainty experimental evaluations. Both mass and uncertainty fields must be unflagged and numeric in both tables. A hash in a separate spin or beta-energy field is irrelevant. Only a separate comparison routine reads estimated numbers for previously selected targets. It scores the earlier AME forecasts against later experimental measurements. No estimate enters a fit, a neighboring mass, an uncertainty weight or a validation label. NUBASE serves as a state and flag check. It shares the mass evaluation and supplies no independent replication.
- Earlier forecasts and neighbors for the hindcast come from [AME2016, mass16.txt](https://www-nds.iaea.org/amdc/ame2016/mass16.txt) ([evaluation DOI](https://doi.org/10.1088/1674-1137/41/3/030003)). We matched [AME2026, mass_1.mas26.txt](https://www-nds.iaea.org/amdc/ame2026/mass_1.mas26.txt) ([evaluation DOI](https://doi.org/10.1088/1674-1137/aebceb)) to [NUBASE2026, nubase_1.mas26.txt](https://www-nds.iaea.org/amdc/ame2026/nubase_1.mas26.txt) ([evaluation DOI](https://doi.org/10.1088/1674-1137/aebced)) for the later outcomes and refreshed forecast inputs. The same mass flags and positive-uncertainty criteria apply.
- We use the unrounded AME mass excesses and their printed one-standard-deviation uncertainties, preserving individual values in [experimental.csv](data/experimental.csv). An experimental evaluation can combine several experiments, decay energies and reaction links. It need not be a direct trap measurement.
- The domain excludes very light systems and squares touching \(N=Z\), where the smooth symmetry approximation is suspect. The cut \(N-Z\ge5\) keeps even the most inward input on the neutron-rich side. We require \(Z\ge8\) and \(A\ge42\). The 1,658 complete stencils involve 2,112 distinct measured entries. The 45 buffer targets are used only in secondary all-chart analyses. Target ranges were Z = 15–98, N = 24–156 and A = 42–254.
- Development targets end at \(Z=65\), so every input has \(Z\le67\). Targets at 66 and 67 form a buffer. Heavy targets begin at 68. Heavy masses can supply measured inputs for other heavy targets in this one-step experiment. They never enter development. Separate masks below test missing regions explicitly.
- The primary fits use ordinary least squares without an intercept for \(D_{00}\). Signed errors in the released tables are prediction minus evaluation. The [one-step table](data/one_step.csv) includes actual mass, uncertainty, three observed differences, largest input-or-target uncertainty, and per-model residuals.

## Results

All errors in keV. Bias is mean signed error.

| Model | Development RMSE | Heavy RMSE | Heavy MAE | Heavy bias | RMSE / GK |
| --- | --- | --- | --- | --- | --- |
| Single transverse GK | 210.36 | 145.66 | 109.69 | −8.59 | 1.000 |
| Fu average (post-review) | 199.57 | 127.44 | 99.13 | −5.73 | 0.875 |
| Jiao, both parities (post-review) | 216.91 | 129.09 | 100.53 | −12.27 | 0.886 |
| Smooth curve | 179.89 | 134.61 | 109.68 | −14.38 | 0.924 |
| Global parity only | 180.01 | 133.71 | 108.60 | −16.54 | 0.918 |
| Local parity only | 179.79 | 127.50 | 97.37 | −18.80 | 0.875 |
| Three squares | 204.03 | 140.61 | 105.53 | −16.71 | 0.965 |
| Calibrated diagonal | 171.21 | 123.17 | 97.37 | −12.45 | 0.846 |
| Unrestricted four-term | 166.73 | 121.22 | 94.99 | −17.69 | 0.832 |
| Contrast refit | 166.84 | 120.73 | 94.47 | −16.80 | 0.829 |
| Frozen half rule | 166.89 | 121.25 | 95.20 | −17.67 | 0.832 |
| All available GK (two-sided context) | 110.09 | 67.35 | 48.30 | −0.13 | 0.462 |

In these tables, Refit denotes the three-coefficient contrast model. The two endpoint models use \(1.06S+3000P\) and \(1.06S+C/2\). The smooth fit uses \(1/A,A^{-4/3},P\) with development coefficients 64,648.345717, −99,018.240408 and 3,059.244296 keV. The calibrated diagonal uses \(S,P,D_{11}\). The contrast refit uses \(S,P,C\). The three-square local ablation uses \(D_{11},D_{01},D_{10}\) alone. The unrestricted four-term model uses \(S,P,D_{11},(D_{01}+D_{10})/2\). These fitted controls are our ablations of the physical terms. 

### Published three-neighbor comparisons

The checkpoint specified single transverse GK and even-\(A\) Jiao. We added the full Jiao comparison and the Fu average **after review**. Both use \(M_{10}+M_{01}-M_{11}+\widehat D_{00}\). For target mass number \(A\), the predicted interactions in keV are

\[
\widehat D_\mathrm{Jiao}=\begin{cases}13000/A& A\ \mathrm{even}\\82900/A&A\ \mathrm{odd}\end{cases},
\qquad
\widehat D_\mathrm{Fu}=\begin{cases}74& A\ \mathrm{even}\\74+69861/(A+1)&A\ \mathrm{odd}.\end{cases}
\]

[Jiao, Eqs. 3 and 7](https://arxiv.org/pdf/1706.08686) apply to even \(A\ge42\) and odd \(A>100\), respectively. **Fu et al. (2011), as quoted in Jiao (2018), Eq. 2**, is evaluated for \(A\ge100\). The signed interaction coefficients, −74 and \(-(74+69861/A')\), also appear in [Arima and Zhao (2012), Fig. 2 and p. 4](https://iopscience.iop.org/article/10.1088/1742-6596/403/1/012045/pdf). For this square we take the positive-binding sign and index the interaction at \(A'=A+1\), so the parity reverses. This reproduces the averaged term only. The 2011 subscription text was unavailable for direct verification.

All heavy targets lie within both ranges (A = 154–254). The development rows use all targets for transparency, including 400 outside Fu's range and 208 outside Jiao's. Refitting Jiao's two inverse-A coefficients only on development data gives 140.79 keV on the heavy holdout. A separate development fit of the mixing coefficient λ in g + λ(D₁₁ − g), where g = 1.06S + 3000P, gives λ = 0.3124 and 123.50 keV using six neighbors. These are additional exploratory controls.

### Which neighbors are available?

Following [Barea et al. (2008)](https://doi.org/10.1103/PhysRevC.77.041304), the two-sided GK average reaches 67.35 keV on the same 606 heavy targets, using a mean of 10.5 estimates per target. The one-sided comparison applies when outward neighbors are missing. On the 24 later gaps the average (218.05 keV) barely improves on single GK (224.96 keV). We solve [Morales et al., Eqs. 1–2](https://arxiv.org/pdf/0904.0419) at each of the six positions per orientation and average every solution whose five other masses are measured in the input edition. There are up to 12 solutions, but only 1 to 5 on the later gaps. With outward data withheld, only the transverse corner equation fits the specified one-sided grid. The two-sided estimates never enter the masked predictions.

### Paired comparisons

The primary partition contained 28 nonempty tiles in the heavy holdout.

| Comparator | RMSE saved (keV) | 95% interval (keV) | p | BH q | Tiles won |
| --- | --- | --- | --- | --- | --- |
| Single transverse GK | 24.41 | 8.86 to 40.36 | 0.0043999 | 0.010266 | 18 |
| Smooth curve | 13.35 | 5.12 to 23.50 | 0.00214 | 0.0074899 | 23 |
| Calibrated diagonal | 1.91 | −2.61 to 6.40 | 0.42421 | 0.42421 | 19 |
| Global parity only | 12.45 | 4.85 to 21.81 | 0.00176 | 0.0074899 | 23 |
| Local parity only | 6.25 | −0.59 to 12.20 | 0.12386 | 0.1445 | 13 |
| Fu average (post-review) | 6.18 | 0.70 to 12.78 | 0.046199 | 0.064679 | 17 |
| Jiao, both parities (post-review) | 7.84 | 2.23 to 14.54 | 0.01374 | 0.024045 | 17 |

We resampled entire \((\lfloor Z/5\rfloor,\lfloor N/8\rfloor)\) tiles with replacement 50,000 times, pairing models within each draw and recomputing pooled RMSE. Intervals are percentile intervals for baseline minus frozen rule. For the equality null we randomly reversed the sign of each tile's summed squared-loss difference, using 50,000 draws, a two-sided absolute statistic and a plus-one correction. Benjamini–Hochberg \(q\) values refer to the seven heavy comparisons shown, including the two added after review. They do not adjust for the exploratory search. Sign symmetry and approximate tile independence are assumptions. Overlapping stencils, common calibration data and spatial trends can violate both. These are descriptive uncertainty estimates under a resampling model.

At a 5% false discovery rate, the comparison with Jiao passes the adjusted threshold and the comparison with Fu misses it. The paired tests concern equal loss. The spatial interval for the reduction relative to GK includes improvements smaller than 10%, so the data leave the numerical threshold unresolved.

Coarsening to 17 tiles of 8 × 12 gave a GK gain interval of 12.02 to 39.28 keV. Using 7 entire five-proton bands gave 8.86 to 40.04 keV. Within any single pair of residues of Z and N modulo three, no two stencils share raw masses. The half rule beat GK in 7 of these nine disjoint-support subsets. The subsets are correlated with each other.

### Distribution of the gain

| Proton number Z | n | Half (keV) | Single GK (keV) | Ratio | ≤ 0.90 | Share of net gain |
| --- | --- | --- | --- | --- | --- | --- |
| 68–69 | 41 | 119.93 | 129.75 | 0.924 | no | 2.5% |
| 70–74 | 102 | 107.46 | 124.54 | 0.863 | yes | 10.2% |
| 75–79 | 123 | 147.91 | 200.19 | 0.739 | yes | 56.7% |
| 80–84 | 142 | 121.87 | 143.92 | 0.847 | yes | 21.1% |
| 85–89 | 137 | 116.33 | 119.28 | 0.975 | no | 2.4% |
| 90–94 | 47 | 91.92 | 115.70 | 0.794 | yes | 5.9% |
| 95–98 | 14 | 80.42 | 98.81 | 0.814 | yes | 1.2% |

The 10% target is missed at Z = 68–69 and 85–89. Z = 75–79 supplies 56.7% of the net squared-error gain, defined as the sum of GK squared errors minus half-rule squared errors. Gold alone (Z = 79, 25 cases) supplies 35.7%. Removing gold leaves an RMSE ratio of 0.870. The ten largest gains contribute 43.9% of the net total.

Requiring σ ≤ 10 keV on every mass also misses the target, with ratio 0.905 and reduction 9.5%. Across the nine disjoint-support subsets the ratios range from 0.66 to 1.07. Only 5 of nine clear 0.90.

By magnitude, the aggregate improvement over GK is clear under the primary tile model. Counting only which method wins each tile gives 18 wins in 28 tiles, a two-sided binomial sign p of 0.185. The size of each win matters. The diagonal fit and the local-only version each have an interval including zero. These tests do not establish that the particular half weight is optimal.

## Attempts to falsify the relation

### Spatial masks and recursive prediction

One-step RMSE in keV. The two schemes used 1,658 moving masks and 55 neutron-excess strips respectively.

| Sample | n | Half | GK | Smooth | Diagonal | Refit |
| --- | --- | --- | --- | --- | --- | --- |
| 6 × 6 corners | 1658 | 150.43 | 187.48 | 164.89 | 154.60 | 150.84 |
| Heavy corners | 606 | 121.25 | 145.66 | 132.79 | 122.32 | 120.37 |
| Excess strips | 1658 | 150.43 | 187.48 | 168.82 | 155.64 | 151.62 |
| Heavy strips | 606 | 121.25 | 145.66 | 136.22 | 123.22 | 121.18 |

For each rectangular mask the measured target is the inward corner of the missing block \([Z-5,Z]\times[N,N+5]\). Its other eight inputs are outside the mask. Every training stencil intersecting the block or the input rectangle is purged, conservatively using their bounding box. For the second scheme hide an entire six-unit band in \(d=N-Z\) starting at \(d_0\) and score all \(d=d_0\) targets. Training stencils lie strictly below \(d_0-4\) or above \(d_0+5\). Every eligible target is scored once per scheme. The refitted contrast is the appropriate coefficient cross-validation result. The frozen rule reused its development region in the all-chart summaries, so those scores are descriptive. The separate heavy test remains the clean test of the fixed coefficients.

To test dependence on immediate neighbors we also hid all nine masses in the outward corner of each of 1,218 complete 5 × 5 patches. Starting from the remaining 16 measured boundary masses, each method feeds back its own predictions in increasing neutron excess. Training excludes the full 5 × 5 patch. We count 10,962 target occurrences but only 1,635 distinct targets. These overlapping errors do not supply independent replications. Depth 1 is the inward corner. Depth 5 is the opposite corner.

| Sample | n | Half | GK | Smooth | Diagonal | Refit |
| --- | --- | --- | --- | --- | --- | --- |
| All depths | 10962 | 303.79 | 382.14 | 316.57 | 297.18 | 306.94 |
| All nine heavy | 3555 | 299.25 | 299.11 | 308.61 | 270.39 | 298.22 |
| Depth 1 | 1218 | 140.00 | 181.43 | 155.30 | 146.12 | 140.99 |
| Depth 2 | 2436 | 184.08 | 236.01 | 186.36 | 186.17 | 185.73 |
| Depth 3 | 3654 | 250.93 | 316.47 | 260.72 | 248.74 | 253.41 |
| Depth 4 | 2436 | 369.48 | 451.39 | 385.78 | 354.79 | 373.59 |
| Depth 5 | 1218 | 530.40 | 679.68 | 553.90 | 516.52 | 535.95 |

On the 3,555 heavy target occurrences, the one-step advantage disappears when propagated through the island (299.25 keV for the half rule and 299.11 for GK). The fitted diagonal does better in the pooled recursive task. Its 297.18 keV RMSE is below the frozen rule's 303.79 keV. Claims about the one-step comparison should not be extended to general reconstruction of a missing region.

![Mass coefficients, endpoints and recursive masks](figures/tests.png)

*Figure 2.* Left, the predicted mass coefficients. Center, the global and local bars give the respective parity estimate full weight. The half bar averages both and the last bar is single GK. Right, recursive errors for all-chart masks by depth. Heavy masks nearly tie at 299.25 keV for the half rule and 299.11 keV for GK. “Diag.” uses the calibrated diagonal fitted outside each patch and its measured inputs.

### Complexity and parity

| Development model | Coefficients | AIC | BIC |
| --- | --- | --- | --- |
| Contrast refit | 3 | 13,171.51 | 13,191.17 |
| Calibrated diagonal | 3 | 13,223.49 | 13,243.14 |
| Smooth curve | 3 | 13,323.15 | 13,342.81 |
| Three squares | 3 | 13,576.75 | 13,596.41 |
| Unrestricted four-term | 4 | 13,172.09 | 13,196.67 |
| Frozen half rule | 3 | 13,172.11 | 13,191.77 |
| Single transverse GK | 0 | 13,632.24 | 13,637.16 |
| Local parity only | 1 | 13,317.97 | 13,327.80 |
| Global parity only | 2 | 13,322.48 | 13,337.22 |

We count three developed coefficients for the rounded rule and include a fitted residual variance in each penalty. With \(k\) mean coefficients the Gaussian working deviance is \(n[1+\log(2\pi\mathrm{SSE}/n)]\). AIC adds \(2(k+1)\), BIC adds \((k+1)\log n\). Correlated residuals and preliminary choice of powers make these heuristic diagnostics. Held-out errors take precedence.

Heavy holdout RMSE in keV. Parities are proton then neutron.

| Sample | n | Half | Fu | Jiao | GK | Smooth | Diagonal | Refit |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Even–even | 163 | 105.80 | 101.77 | 103.69 | 132.16 | 124.03 | 112.75 | 103.53 |
| Even–odd | 154 | 125.22 | 142.26 | 143.86 | 145.14 | 145.88 | 127.99 | 124.91 |
| Odd–even | 149 | 136.69 | 148.18 | 149.53 | 162.04 | 147.46 | 137.38 | 136.82 |
| Odd–odd | 140 | 116.07 | 112.28 | 114.28 | 142.79 | 118.18 | 112.94 | 116.30 |
| All odd A | 303 | 130.98 | 145.20 | 146.67 | 153.68 | 146.66 | 132.69 | 130.90 |
| All even A | 303 | 110.67 | 106.75 | 108.71 | 137.17 | 121.36 | 112.84 | 109.62 |

The two published averages beat the half rule on both even-mass classes and lose on both odd-mass classes. The net advantage over these averages comes entirely from odd A.

### Precision, shell structure and negative controls

Heavy holdout RMSE in keV. The precision cuts apply to all nine masses.

| Sample | n | Half | GK | Smooth | Diagonal | Refit |
| --- | --- | --- | --- | --- | --- | --- |
| σ ≤ 10 keV | 98 | 146.96 | 162.32 | 146.54 | 138.83 | 146.60 |
| σ ≤ 50 keV | 476 | 120.89 | 150.99 | 130.76 | 122.69 | 120.31 |
| 50 keV floor | 606 | 121.85 | 147.20 | 133.31 | 122.60 | 121.31 |
| Inverse variance | 606 | 139.78 | 165.26 | 136.14 | 135.66 | 139.01 |
| No uncertain ordering | 430 | 119.93 | 137.25 | 133.46 | 120.00 | 119.09 |
| Near shell | 169 | 119.64 | 137.67 | 143.18 | 125.64 | 118.67 |
| Away from shells | 437 | 121.87 | 148.64 | 131.14 | 122.20 | 121.52 |
| Neutron windows | 95 | 112.52 | 142.52 | 132.71 | 121.31 | 112.11 |

The printed marginal mass uncertainties give \(\sigma_\mathrm{ind}=\sqrt{\sum_i W_i^2\sigma_i^2}\) for the full error under independence. This combines repeated masses algebraically before propagating errors. For a forecast we omit the target, and also give the conservative input standard-deviation bound \(\sum_{i\ne0}|W_i|\sigma_i\) for arbitrary correlations. These are measurement components only. We use the same weights for both models, \(1/(50^2+\sigma_\mathrm{ind}^2)\), and test a zero floor separately. The floor limits domination by very precisely measured nuclei.

The [AMDC primary covariance archive](https://amdc.impcas.ac.cn/masstables/Ame2020/filel.html) provides atomic-mass covariances. We convert them to correlations R and evaluate \(\sqrt{W^T\operatorname{diag}(\sigma)R\operatorname{diag}(\sigma)W}\) using the reported mass-excess uncertainties. The 99 fully covered stencils have median propagated uncertainty 3.8984 keV versus 4.4099 keV under independence. On the 19 covered heavy targets, the 50 keV floor with correlated errors gives 152.95 versus 140.47 keV. This sensitivity check cannot recover correlations for nonprimary masses or remove dependence between stencils.

**Could noise alone make the rule look better?** Under centered measurement errors independent of true deviations, the expected squared error includes a variance term for each method. For any correlations, the GK term is at most \((\sum |G_i|\sigma_i)^2\), where \(G\) is its signed six-mass vector. The corresponding half-rule variance is nonnegative. Subtracting the mean GK upper bound from the observed difference gives a conservative sensitivity diagnostic, in keV². This is a bound on the size of the variance correction, not a sampling confidence bound.

| Heavy sample | GK MSE minus half MSE | Noise gap if independent | Maximum GK variance | Gap after maximum subtraction |
| --- | --- | --- | --- | --- |
| All | 6,515.25 | 1,411.17 | 10,203.26 | −3,688.01 |
| σ ≤ 50 | 8,182.76 | 564.15 | 5,639.75 | 2,543.01 |
| σ ≤ 10 | 4,751.97 | 50.69 | 401.19 | 4,350.78 |

The correlation-weighted comparison across all 99 covered cases favors the rule (135.40 versus 175.89 keV). It **reverses on the 19 covered heavy cases**. Even without weights those same heavy cases favor GK (139.79 versus 151.75 keV). Selection of the fully covered, high-precision region matters. The smooth curve also comes out ahead for the strict 10 keV cut and the inverse-variance heavy comparison. These failures limit the inference to the aggregate, unweighted population. The conservative bound leaves a positive gap on both precision cuts. Across the entire sample it allows enough measurement noise to explain the observed difference.

The shell rows mean within two protons or neutrons of 8, 20, 28, 50, 82 or 126. The separate neutron windows are within two neutrons of 40, 60, 90, 100, 152 or 162. These labels do not measure deformation. Windows may overlap. Shuffling C within 24 heavy parity-by-20-mass-number strata preserved the broad trends and disrupted the local match. Across 5,000 permutations the median RMSE was 137.73 keV (central 95% range 134.65 to 140.72, one-sided empirical p = 0.00019996). This auxiliary null breaks spatial correlations as well as local structure. Below the A cut, the 67 eligible lighter targets gave 438.15 versus 554.35 keV. Neither check extends the claim's domain.

### Edition transfer

| Sample | n | Half | GK | Global | Local | Fu | Jiao | AME # | All GK |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2016 → 2020 | 11 | 164.43 | 284.02 | 133.53 | 222.73 | 184.06 | 194.37 | 194.46 | 184.13 |
| 2020 → 2026 | 24 | 154.63 | 224.96 | 142.51 | 192.68 | 144.71 | 136.46 | 148.53 | 218.05 |
| 2026 heavy | 6 | 90.60 | 111.48 | 79.79 | 121.98 | 96.22 | 101.71 | 146.11 | 102.14 |
| 2026 A ≥ 100 | 16 | 136.58 | 176.46 | 127.68 | 163.31 | 137.10 | 132.70 | 129.09 | 134.71 |
| 2026 all σ ≤ 50 keV | 11 | 161.46 | 213.17 | 149.35 | 201.65 | 128.37 | 139.65 | 154.34 | 198.45 |
| 2026 inverse variance | 24 | 142.22 | 233.03 | 116.75 | 230.54 | 81.08 | 95.68 | 229.44 | 211.50 |

The first exercise uses only [AME2016 inputs](data/hindcast.csv) and targets newly experimental in AME2020. It is retrospective because development used AME2020. The later test uses the unchanged formula with **only AME2020 inputs** at the 62 eligible AME2020 estimated positions. We scored [every position](data/temporal_2026.csv) with a positive-uncertainty, unflagged experimental mass in both 2026 tables. The rule was closer than single GK on 17 of 24. Inverse-variance weights use the sum of the 2020 propagated input variance and 2026 target variance, assuming independence. The coefficients were frozen before we examined the new table. We had already seen individual published measurements including rhodium-120 by the time we ran this comparison. The evaluation had already been released, so this is an external retrospective test.

For rhodium-120, [Hukkanen et al., Table I and Section III F](https://arxiv.org/pdf/2210.10674) report −58,614 ± 58 keV. Against this measurement the signed errors were −127.01 keV for the rule and −232.54 keV for GK. This example is not pooled a second time.

Removing the local term lowered RMSE in both transfers. Global parity alone scored 133.53 versus 164.43 keV on 11 cases in 2016–2020 and 142.51 versus 154.63 keV on 24 cases in 2020–2026. The local-only rule had the largest error among the non-GK variants in both tests. Only 6 of these 35 targets were heavy.

The comparisons above include out-of-range uses to keep the targets identical. Fu requires A ≥ 100, while Jiao uses A ≥ 42 for even masses and A > 100 for odd masses. Of the 24 later cases, 8 are outside Fu's range and 3 outside Jiao's. In the 11 earlier cases the counts are 6 and 2, respectively. The A ≥ 100 row restricts the later comparison to the shared domain.

The AME column contains only earlier flagged extrapolations, scored separately. In 2020–2026 AME had MAE 121.26 keV and mean signed error −3.79 keV, versus 115.86 and −50.38 for the half rule. Heavy-six AME RMSE was 146.11 keV. The rule was closer than AME on 15 of 24 targets, but AME minus half RMSE was −6.10 keV (95% interval −77.84 to 59.76 keV, p = 0.87004, q = 0.87004). The comparison is inconclusive. The seven original one-sided estimates (half, global, local, single GK, smooth, calibrated diagonal and refitted contrast) all undershoot on average, with signed biases from −58.84 to −29.75 keV. AME’s mean error is closer to zero.

An exploratory scan of local weights from 0 to 1 in increments of 0.05 minimized RMSE at 0.50 in development, 0.60 in the heavy region and 0.00 on pooled transfers. No weight was changed. We selected the GK-only claim after inspecting the later cases.

The calibrated smooth curve was stronger on the 24 actual gaps (141.70 keV), as was the diagonal fit (152.85 keV). Only 6 of those gaps qualified as heavy. Their half-rule, GK, smooth and diagonal RMSEs were 90.60, 111.48, 76.64 and 60.60 keV respectively. The half rule met the 10% GK target on these six but missed the additional smooth target. The same tile procedure applied to the 24-case sample gave an RMSE gain against GK of 70.33 keV (95% interval 37.04 to 101.57, p = 0.0050199, q = 0.040159 within a separate family of 8 including Fu, Jiao and AME, 12 of 17 tiles won). Limited coverage and only six heavy cases make this a weak test of generalization.

As a consistency check, replacing both targets and inputs with eligible 2026 masses across the full heavy region gave 117.62 versus 144.47 keV over 643 complete cases. Most positions are shared between editions. That repeat does not supply independent evidence.

![All 24 eligible newly experimental mass checks](figures/transfer.png)

*Figure 3.* Each line connects two absolute errors for the same mass. Table values, including the individual experimental uncertainties, are in the [transfer ledger](data/temporal_2026.csv).

## Predictions and experimental falsification

The [original forecasts](data/predictions.csv) contain the 62 eligible AME2020 gaps. After the temporal test we recomputed forecasts from scratch using only eligible 2026 inputs, obtaining 64 AME2026 gaps. The examples below are the five heavy forecasts with the smallest propagated input uncertainty after excluding flagged ordering. These are predictions for positions still estimated in the pinned evaluation. A later publication may already have measured one.

| Nuclide | Z | N | Mass excess (keV) | Input σ (keV) | Input σ upper bound | GK (keV) |
| --- | --- | --- | --- | --- | --- | --- |
| 252Bk | 97 | 155 | 78,537.41 | 12.39 | 22.36 | 78,615.15 |
| 205Pt | 78 | 127 | −13,167.23 | 13.63 | 30.30 | −13,308.21 |
| 230Rn | 86 | 144 | 42,018.95 | 14.87 | 33.51 | 42,074.43 |
| 207Au | 79 | 128 | −10,918.83 | 16.68 | 29.87 | −11,069.55 |
| 209Hg | 80 | 129 | −8,515.50 | 17.73 | 27.62 | −8,645.95 |

**Input uncertainty is not prediction accuracy.** The 90th percentile of absolute development error was 271.86 keV, using the higher adjacent order statistic. A reference band of that half-width covered 96.4% of heavy targets and 91.7% of the later temporal sample. It is a scale for comparison, with no guaranteed coverage on new isotopes. No 2026 information enters the fitted constants.

Only 25 current gaps meet the heavy cut. The previous interval resolved 6 of 26 heavy forecasts. A 30-case test will require new eligible gaps and could span several evaluation cycles.

Use the fixed 2026 neighbors in the [forecast list](data/forecasts_2026.csv). Check any newer published ground-state measurements and exclude them from a prospective cohort before opening their values. Freeze the remaining list, measurement selection and precision criteria. An independent team could resolve isomers with a [phase-imaging Penning trap](https://arxiv.org/pdf/2210.10674) where lifetimes permit or use a calibrated multi-reflection time-of-flight spectrometer with a documented state assignment. Aim for target uncertainty below 30 keV, check calibrant correlations, and publish the mass excess, standard uncertainty and ground-state evidence. No model should be used to choose which outcomes to publish.

Collect all newly resolved qualifying heavy cases, reporting interim results without refitting. For a larger test, roll the same rule to each new evaluation, freezing each forecast before its target is published and counting each target once. At 30 heavy cases across at least six spatial tiles, compute both the paired RMSE ratio against GK and the difference from the development-fitted smooth curve. A ratio above 0.90 misses the retained numerical target. Retain the smooth comparison as a separate challenge. A paired interval entirely on the failing side would be stronger evidence against it. If the sample remains small or the interval spans the threshold, report the result as inconclusive.

## Alternative explanations and limits

Following [Barea et al. (2008)](https://doi.org/10.1103/PhysRevC.77.041304), the two-sided GK average reaches 67.35 keV on the same 606 heavy targets, using a mean of 10.5 estimates per target. The one-sided comparison applies when outward neighbors are missing. On the 24 later gaps the average (218.05 keV) barely improves on single GK (224.96 keV). The restriction costs accuracy where both sides are observed. It also costs coverage. Three inward neighbors were available for 78 AME2020 gaps, compared with 62 for the eight-input rule. Of these sets, 28 and 24 respectively were experimental in 2026.

The checkerboard could partly reflect shared atomic-mass errors. GK has a larger squared coefficient norm, making noise suppression a plausible source of improvement. The formula also uses eight measured neighbors where GK needs five. Matched parameter counts do not equalize measurement cost. Under independent equal-variance mass noise the squared coefficient norms are \(6\) for GK and \(101/32\) for the half rule. A smooth trend, regression toward a mean, or evaluation-network constraints may explain much of the signal. Neither shape transitions nor residual pairing strengths were measured here. Selection by complete grids favors well-measured interior regions. No eligible AME2020 target reaches \(Z=104\). No inference is offered about superheavy nuclei, alpha lifetimes or the drip line far from available data.

## Reproducibility receipt

From the supplied directory, run the script with the dependencies listed below. It verifies the cached tables and fetches missing ones from the pinned sources. The tabular metrics and media are regenerated. The manuscripts and metadata are editorial files.

~~~sh
python3 reproduce.py
~~~

The full run on Google Colab lts-v2 took 11.73 s including rendering, of which 6.90 s preceded graphics. The runtime reported 8 logical CPUs, AMD EPYC 7B12, Linux-6.6.159+-x86_64-with-glibc2.39. Cache state and network latency affect these timings.

Versions were python 3.13.18, numpy 2.4.6, scipy 1.16.3, pandas 2.2.3, requests 2.34.2, matplotlib 3.10.0, imageio-ffmpeg 0.8.2, pillow 13.0.0. The random seed was 20261220.

| Pinned file | Records | SHA-256 |
| --- | --- | --- |
| mass_1.mas20.txt | 3558 | e8599c6d7f724fac91934e59f1b9de8fb8f63e820f4b39456b790665ed2a3307 |
| mass16.txt | 3436 | 2167f57a2a98331e4649b2dd2b658a9006ed4fba1975729ebfe52a42b4b9218a |
| nubase_4.mas20.txt | 5843 | 1585a5eea86c5e17e90307c7e6e786d060049c4039e392a261ff6db977df9859 |
| mass_1.mas26.txt | 3723 | 475e2b8e092ccb12855a2e0f56e51bbc72af797aaa385f173ad5afb4ec0ebe45 |
| nubase_1.mas26.txt | 6151 | ba2a259fac030247542495f1c76b5c69f78e998e9a8ada517d66afb5f6a0ece5 |
| covariance.zip | 848253 | 34683516facd856b240178936632cb7952a1cb65579b3b806db4adc50f63f865 |

The [manifest](data_manifest.json) records raw and processed hashes, retrieval date, source URLs and exclusions. [Machine-readable metrics](metrics.json) retain unrounded numerical output. Displayed values use conventional rounding. The interactive [offline chart](animations/interactive.html) and [ten-second movie](animations/animation.mp4) vary the local weight using actual AME2020 errors. The orientation, sign conventions and experiment definitions are in [the script](reproduce.py).

**Independent review receipt.** The [unaltered adversarial audit](REDTEAM_AUDIT.md) of the initial package returned **PASS_WITH_REVISIONS** on 2026-12-20. A separate AI reviewer (claude-fable-5-2) independently reconstructed the original results. This revision addresses M1–M7. The [revision receipt](REVISION_RECEIPT.md) identifies the prior and current scripts, validation checks and remaining caveats. The reviewer has not signed off on the revisions.

**Disclosure.** Jaime Nistal is the designated project author. OpenAI Codex performed the search, proposed and implemented the analysis, ran the computation and drafted the text and visualizations. No human scientific review, peer review or new laboratory measurement is claimed.

