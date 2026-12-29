# Adversarial red-team audit — `alzheimer-tau-backbone-span`

**Independent reviewer** (different model family from the author) · audit date 2026-12-20
**Target:** Conjecture Lab Science Lane 2, "Two backbone spans inside the Alzheimer tau fold"
**Mandate:** try to break the paper. Zero mistakes, zero hype.

All verification below was performed **from scratch**: my own mmCIF `_atom_site` loop parser, my own
pure-Python 3-D math (no numpy, no Biopython, no reuse of `reproduce.py`), fetching coordinates fresh
from RCSB. The coordinate work was run **twice independently** — once locally and once on the Colab
`lts-v2` runtime via `colab_sci.py` — and both agree. Audit scripts:
`/private/tmp/claude-501/-Users-jaime-Documents-other-inbox-lefttosolve/71e95751-25a7-4343-9dfe-3f0aaac139c7/scratchpad/audit_local.py`
and `.../scratchpad/audit_colab2.py`.

---

## VERDICT

### `PASS_WITH_REVISIONS`

I could not break the arithmetic, the accessions, or the citations. I checked roughly seventy
independent quantities and **found zero numerical errors, zero ID errors and zero fabricated
references.** This is the cleanest numerical package I have audited in this program.

I did, however, break three parts of the **framing**, and surface two **undisclosed confounders**
that are documented verbatim in the paper's own primary reference. These are not fatal — the
direction of the effect is consistent, the density check is genuinely well constructed, and the
prospective protocol is properly falsifiable — but under a zero-hype standard they must be fixed
before publication. **Ten numbered mandatory fixes are listed in §4.**

---

## 1. What survived the attack (verified, no action needed)

### 1.1 Coordinate verification — exact to machine precision

I recomputed `D = ‖c₃₄₈ − c₃₆₉‖₂` (Cα centroids of K347‑D348‑R349 and N368‑K369‑K370, entry median
over eligible chains) for **41 entries locally and 18 on Colab**, including all six mandated pairs
and every edge case.

| | result |
|---|---|
| entries checked | 41 local / 18 Colab (overlapping) |
| tolerance demanded | 0.002 Å |
| **worst deviation found** | **2.8 × 10⁻¹⁴ Å** |
| entries failing | **none** |

Every value in the report's main table reproduces exactly, as do `9GG0` 35.399, `9EOE` 28.114,
`9EOH` 32.252, `33WM` 31.433, `7QL4` 28.588, `7QJW` 45.030, `5O3O` 29.057, `7NRT` 32.180,
`9B4O` 30.109, `8Q8M` 26.302, `9O6Y` 25.185, `9BBM` 27.479, `33WP` 31.549, `34RF` 29.340.

All eleven pair deltas reproduce exactly (max |diff| 2 × 10⁻¹⁴ Å), and the nine-group unweighted mean
reproduces as **3.5251295154091986** — identical to 16 significant figures.

### 1.2 `33WM` is a real PDB ID, not a bug

The brief flagged this as a suspected typo. It is not.

> `33WM` — *"Paired helical filament with the V337M mutation from seeded primary murine neurons"*,
> released 2026‑11‑04, EMD‑59639, 2.3 Å, bioRxiv `10.64898/2026.09.30.755038`.

I also confirmed `33WP`, `34RF`, `22JY`, `10IJ`, `28LJ`, `11LU`, `37VX` are all real post‑`9ZZZ`
four‑character PDB IDs. The report's description of 33WM ("a second V337M PHF from seeded murine
neurons") is exactly right.

### 1.3 Statistics — every figure is exact

| claim | verified |
|---|---|
| `2 / 2⁹ = 2/512 = 1/256 = 0.00390625` | exact, and it is the attainable floor for 9 all‑same‑sign groups |
| holdout `2 / 2⁵ = 0.0625` (5 later groups) | exact |
| BH `q = 0.00390625 × 1891 / 719 = 0.010273600486787205` | exact to 18 digits |
| implied tie rank 719 vs. reported 710 all‑positive | consistent (710 positive + 9 negative = 719) |
| 1,891 candidates | Σ(71−k), k=10..70 = 1891 ✓ |
| threshold 30.605674038173934 = midpoint(7MKH 29.359336, 5O3T 31.852013) | exact |
| screen margin 11.116 = 43.991 − 32.874 | exact |

**27 of 27** automated report‑vs‑`metrics.json` cross-checks pass (ranges, gaps, AUROCs, CI,
leave‑one‑out means, decoy table, ligand table, counts, runtime). No rounding drift anywhere.

### 1.4 Data provenance — fully reproducible

- I **re-ran the frozen RCSB search today**: 253 hits, byte-identical ID set, sorted-ID SHA‑256
  `1e1638d5fe69d74056083bae6324a792facdf08cf832bf8d6d4bbb67ba1c26d0` — **matches the report exactly.**
- `entries.json` SHA‑256 `284e3f2b…` matches.
- All 19 entries in `SHA256SUMS` verify `OK`.
- Catalog overlap: `claude_conjectures_270.json` SHA matches; **zero** topic-pattern matches anywhere
  in the whole JSON blob (I searched the full document, not just titles/paths — stricter than the
  author's own check). All 270 paths are under `/genome-gazing/`.
- **All 24 EMDB↔PDB map assignments verified correct** against RCSB. The critical one is confirmed:
  **6VI3 → EMD‑0260 = the same map as 6HRF.** Excluding that comparison was correct and necessary.
  The 22 maps used for the 11 retained pairs are all distinct.

### 1.5 Citations — 23/23 verified, zero fabrications

Every DOI retrieved live from Crossref; titles, years, journals and author lists all match
`prior_work_audit.md`. Two spot-checks of *quoted content* inside papers also verify **verbatim**:

- Fitzpatrick 2017 Extended Data Fig. 5: *"Comparison of PHF and SF protofilament cores … The r.m.s.d.
  between the backbone atoms is 1.2 Å."* — exactly as the audit claims. (Note for the record: the
  paper does **not** say the protofilaments are "virtually identical"; it says they differ by 1.2 Å
  backbone RMSD and that PHFs/SFs are *ultrastructural* polymorphs differing in packing. The report's
  characterisation is accurate.)
- Sugiyama 2024: *"We find that R3 repeat is the one that shows the largest difference in AD from SF to
  PHF"* (Table 4, Fig. 10, residues 306–336, linking numbers) — exactly as the audit claims.

Four targeted Europe PMC novelty queries for the specific comparison returned **0 hits**. I found no
prior report of this centroid pair, this signed threshold, or this withheld-neighbourhood density test.

### 1.6 Fold labels — all verified against RCSB independently

`7U0Z` PSP ✓, `7P67` GGT type 2 ✓, `7P6D` AGD type 1 ✓, `7P6A` "Limbic-predominant neuronal inclusion
body 4R tauopathy type 1a" (the LNT deposition label the report flags as GPT elsewhere) ✓,
`9EOE` TF/triple filament ✓, `9GG6` P301T type II, correctly excluded for missing landmarks ✓.
`7NRQ`/`7NRS` really are PART; `7NRV`/`7NRX` really are APN‑1607 AD. Every label claim is correct.

### 1.7 Deliverables

- `plain_language.md`: **562 words** (spec 400–700), zero jargon hits from a 12-term screen.
- `meta.json`: every required field present; all headline metrics identical to `metrics.json`.
- `interactive.html`: **zero external URLs**, `prefers-reduced-motion`, `aria-live`, `role="img"`,
  base64 static fallback in a `<details>` block. Genuinely offline.
- `animation.mp4`: H.264, 1600×900, 24 fps, 192 frames, **8.00 s** — within spec.
- Figures: all 3300 px wide at **300 DPI**; every annotated number matches `metrics.json`; I found
  no overlapping text; palette (teal / vermilion / grey) is colourblind-safe.
- Hype scan: six regex hits, **all six are negations** ("would not establish", "cannot determine
  clinical diagnosis", "cannot establish a diagnosis"). No overclaiming language.
- Colab receipt confirmed: `lts-v2` reports `Linux-6.6.159+-x86_64-with-glibc2.39`, Python 3.13.18,
  8 CPUs — matches the receipt.
- The density check's **forward/reverse symmetry is excellent**: |fwd| − |rev| ≤ 0.28 Å, mostly
  < 0.1 Å, and forward > 0 with reverse < 0 for 11/11. This is a real, well-designed control.

One false alarm of my own, recorded for honesty: my first ligand-distance check disagreed with the
report by ~1 Å. **The bug was mine** (I failed to exclude hydrogens). With the correct heavy-atom
filter, all six ligand distances and both heavy-atom counts match the report exactly.

---

## 2. What broke — substantive findings

### F1 — MAJOR. "Nine study groups" are three laboratories. The headline *p* collapses to 0.25.

I resolved the depositing authors for every group from RCSB `audit_author` records:

| group | depositors / last author | laboratory |
|---|---|---|
| Fitzpatrick 2017 | Scheres (last) | **LMB Cambridge** |
| Falcon 2018 | Goedert (last) | **LMB Cambridge** |
| Shi 2021 (×2 pairs) | Goedert (last) | **LMB Cambridge** |
| Qi 2025 | Goedert (last) | **LMB Cambridge** |
| **9R8 "football series"** | **Qi C.; Scheres H.W.S.; Goedert M.** | **LMB Cambridge** |
| Hallinan 2021 | Ghetti (last) | Indiana University |
| Fernandez 2024 | Hoq, Bharath, Jiang, Vago / Vidal | Indiana University |
| Hoq 2024 | Ghetti (last) | Indiana University |
| Ghosh 2024 (×2 pairs) | Tse, Ghosh, Condello, Southworth | UCSF / Gladstone |

**Composition: LMB 5, Indiana 3, UCSF 1.** Not nine independent pipelines — **three**.
Alexey Murzin is a co-author on all four published LMB tau papers here; the same person builds the
atomic models.

Recomputing the test at the lab level:

| unit | n | mean Δ | two-sided sign-flip *p* |
|---|---|---|---|
| study group (as published) | 9 | 3.5251 Å | **0.00390625** |
| **laboratory (verified)** | **3** | **3.5552 Å** | **0.25** |

The report's limitations say "Repeated depositors and overlapping specimens could reduce the effective
group count" — honest, but unquantified. A reader meeting "The mean change across 9 study groups was
3.525 Å … the exact two-sided sign-flip p was 0.00390625" in the Executive Summary and again in
`meta.json → headline_metrics.maxT_p` will read nine independent replications. The lab-level number
must appear next to the group-level number.

The **9R8 football series is the weakest link**: an *unpublished* deposition ("To be published", no
DOI) by the same three people as the Qi 2025 group. Counting it as a ninth independent group is not
defensible.

Related, and worth a sentence: Falcon 2018's own headline conclusion is *"there is no significant
variation in tau filament structures between individuals with AD."* If the AD fold is that
reproducible, eleven pairs are largely eleven observations of the same two conformations, which is
precisely why nine exchangeable units overstates the information content.

### F2 — MAJOR. The signal is one landmark, not two, and it is a local β-arc shift.

From the author's **own** `data/registration.json` (radius 6 Å, forward direction), mean
cross-correlation gain from the rigid prediction to the refined position:

| landmark | mean CC gain | CC before refinement |
|---|---|---|
| **348 centroid** | **+0.626** | 0.10 – 0.52 (and **−0.53** for 9EO7→9EO9) |
| 369 centroid | +0.019 | 0.73 – 0.95 (already matched) |

My independent Cα–Cα distance-matrix analysis agrees completely. Per-residue change (mean |ΔD| to
residues > 8 away) across 5O3L→5O3T, 6HRE→6HRF, 8SEH→8SEI, 9EO7→9EO9, 9R8A→9R8D peaks sharply at
**residues 347–350 (2.3–3.0 Å)**, while segment **369–378 is internally rigid (mean |ΔD| 0.15–0.42 Å)**.

So this is **not** a symmetric "opening of the C" between two moving windows. The 368–370 window is a
static reference; the 347‑KDR‑349 β-arc moves. The title "**Two** backbone spans", and the phrase
"their separation captures an internal bend", both imply a two-sided geometric change that the data
do not show.

Worse for the framing: the largest Cα–Cα increases are **not** 348↔369.

| contrast | 5O3L→5O3T | 6HRE→6HRF |
|---|---|---|
| 348 ↔ 369 (the published span) | +3.56 Å | +4.31 Å |
| **348 ↔ 312–316** | **+4.33 to +4.41 Å** | **+4.67 to +4.98 Å** |

Residues 313–317/321–324 are the **SF protofilament interface** (Fitzpatrick 2017: *"the backbones of
the two protofilaments are nearest each other between residues 321KCGS324 of the first and 313VELSK317
of the second"*). The published span is therefore a **weaker proxy** for a larger change measured
*relative to the interface strand*. The report's "Significance if true" — "A measurement outside the
main packing interfaces" — is literally true of the endpoints (both interfaces lie in R3, 306–336;
both windows are downstream) but conceals that the contrast is dominated by motion relative to R3.
This is consistent with, and partly anticipated by, Sugiyama 2024's "R3 shows the largest difference
in AD from SF to PHF".

### F3 — MAJOR. Undisclosed template-bias confounder: 347‑KDR‑349 was built under imposed φ/ψ restraints.

Fitzpatrick 2017 Methods, verified verbatim from PMC5552202:

> *"In addition, ϕ/ψ angle restraints were imposed for the polyglycine II region, 333GGG335, and the
> three-residue β-arc, **347KDR349**. The dihedral angles … for the three-residue β-arc [were taken]
> from the crystal structure of PDB-entry 1QRE."*

The one landmark that carries the entire signal (F2) is **exactly** the segment whose local backbone
conformation was fixed by externally imposed restraints — taken from an unrelated crystal structure —
in the ancestral PHF **and** SF models from which essentially every later AD-fold model is templated.
This is the single most specific and most damaging template-bias risk available, and the report does
not mention it. The report's generic sentence "Coordinates near a turn can move with model restraints"
does not discharge it.

### F4 — MAJOR. Undisclosed confounder perfectly aligned with the exposure: PHF and SF use different imposed helical symmetry.

Fitzpatrick 2017, verified verbatim:

> *"…we imposed additional helical symmetry on the PHFs by using a rise of 4.7/2 Å and a twist of
> (360°−1°)/2. **This additional symmetry was absent in SFs**, where the two protofilaments pack in an
> asymmetrical manner."*

This is directly visible in the deposited coordinates. Per-chain spread of D within one entry:

| entry | type | n chains | spread |
|---|---|---:|---:|
| 5O3L, 6HRE, 8SEH | PHF | 10, 6, 10 | **0.0006 – 0.0011 Å** |
| 7NRS / 7NRX / 9CZL | SF | 10 | 0.023 – 0.175 Å |
| 9BXO / 8SEI / 9R8D / 9EO9 | SF | 6, 10, 8, 2 | **0.216 / 0.466 / 0.662 / 0.815 Å** |

PHF chains are identical **by construction** (imposed 2₁ screw); SF entries split into two distinct
protofilament clusters. The symmetry difference is confounded with the PHF‑vs‑SF contrast in **every
pair and every laboratory** — lab diversity (F1) does **not** break it. It is arguably the strongest
single alternative explanation for a systematic PHF/SF geometric offset, and the report mentions
"Different helical symmetries" only as one item in an undifferentiated list.

Compounding this, from the same paper: *"the β-helix of the second protofilament is more disordered"*
in SFs — a local order/resolution asymmetry at precisely the β-helix containing the moving landmark.
Not mentioned anywhere in the package.

### F5 — MODERATE. The 2.5 Å threshold's safety margin is 7× smaller than the report implies.

The report states the 2.5 Å minimum is "a deliberately rounded prediction below the smallest observed
primary pair change" (2.972 Å, margin 0.472 Å). That holds for **entry medians only**. The adversarial
chain-level worst case (minimum SF chain minus maximum PHF chain):

| pair | entry-median Δ | **chain-worst Δ** |
|---|---:|---:|
| V337M (9EO7/9EO9) | 2.972 | **2.564** ← margin **0.064 Å** |
| PART (7NRQ/7NRS) | 3.040 | 2.973 |
| Football (9R8A/9R8D) | 3.327 | 2.995 |
| min over 11 pairs | **2.972** | **2.564** |

The V337M pair rests on **one** eligible PHF chain and **two** SF chains that disagree by 0.815 Å; its
"entry median" (31.7759) is the midpoint of two values **no chain actually has**. The same is true of
8SEI (5 chains at 31.528, 5 at 31.994) and 9R8D (4 at 32.411, 4 at 33.072). Since many new SF
depositions model only one protofilament, a prospective reconstruction could legitimately land near
the low cluster. The report's own `chain_ranges` contain the raw material (SF min 31.369) but the
chain-worst within-pair delta is never computed.

### F6 — MODERATE. Selective reporting of the density-radius sensitivity.

The report gives the 6 Å range (1.997–3.598 Å, median 3.100) and then says only that 5 Å and 7 Å
"were 11/11 and 11/11". From `metrics.json`:

| radius | n positive | **minimum** | median | maximum |
|---:|---:|---:|---:|---:|
| 5 Å | 11/11 | **0.824 Å** | 3.184 | 3.671 |
| 6 Å | 11/11 | 1.997 Å | 3.100 | 3.598 |
| 7 Å | 11/11 | **1.761 Å** | 3.132 | 3.513 |

Reporting only the sign agreement, while the magnitudes scatter by a factor of four and two radii
produce minima far below the 2.5 Å threshold, understates the instability. No rule is given for
selecting 6 Å as primary (it happens to be the most favourable of the three).

Additionally: for 9EO7→9EO9 the cross-correlation at the 348 landmark **before** refinement is
**−0.532** — anticorrelated — jumping to +0.840 after a search within a ±4 Å box. The pair with the
smallest effect also has the least trustworthy registration, and that should be said.

On the method itself (the brief asked specifically): fitting the rigid transform on the remaining core
residues does **not** mechanically bias the reported quantity, because `delta_A` is a difference of
*distances*, which are invariant under the rigid transform. The transform only seeds the ±4 Å search
window. The residual risks are (a) lock-on to a neighbouring feature within that window — the ~4.7 Å
helical rise means adjacent rungs are plausible decoys, though the tight clustering of results near
+3.0 Å argues against systematic rung-hopping, and (b) the alignment being model-to-model rather than
map-to-map, so shared template bias in the alignment residues carries through. The construction is
sound; its limits are narrower than the report's general caveat but real.

### F7 — MINOR. `prior_work_audit.md` omits Sugiyama 2024's closest result.

The audit cites Sugiyama's R3/linking-number finding (verified correct) but omits the other conclusion
in the same abstract:

> *"…by comparing single filament to paired filament structures within tauopathies we find a
> **consistent change** in the side-chain orientations with respect to the alpha carbon atoms at the
> area of interaction."*

That is the closest existing statement of a *consistent, directional* PHF→SF geometric change.
Novelty survives — different metric (side-chain orientation vs Cα centroid span), different location
(interface vs downstream of R3), one AD pair vs eleven, no signed threshold, no prospective test, no
density check — but omitting it from a novelty audit is material.

### F8 — MINOR. The released `reproduce.py` is not the script that produced `metrics.json`.

The report discloses this ("The execution copy added logging, archive creation and downscaled
previews. We then rerendered the figures with a fixed aspect ratio…"). The released file compiles
cleanly and is deterministic (one seeded RNG, seed 348369; no other nondeterminism; no hardcoded local
paths). But the lane standard requires a script that "runs cleanly end-to-end on Colab", and the
released file has not been demonstrated to do so.

### F9 — MINOR. Figure 02 caption is ambiguous.

"Reuse of the same straight-filament map counts once" — the 6VHL/6VI3 comparison was **removed from
inference**, not down-weighted or counted once. Reword.

### F10 — MINOR. A note for the brief, not a defect in the paper.

The review brief described the span as "a hinge opening of the C-shape **between R3 and R4**". That
assignment is wrong, and the paper has it right: with R3 = 306–336 and R4 = 337–367, residue 348 lies
**inside R4** and 368–370 sits at the R4/R′ boundary. The report's "Both windows in the proposed span
are downstream of R3" is correct. No change needed.

---

## 3. Things I specifically tried and could not break

- Arithmetic, to 16 significant figures, on every headline quantity.
- The PDB/EMDB ID set — including the three IDs the brief suspected of being bugs.
- The 253-entry frozen search (re-ran it live; identical).
- Every one of the 23 DOIs, plus two verbatim in-paper quotations.
- The `1/256` claim (exact), the BH `q` (exact), the holdout `p` (exact).
- The ligand cross-check (my own hydrogen bug, not theirs).
- The claim that both windows lie outside both packing interfaces (true: PHF 332‑PGGGQ‑336,
  SF 313–324, both in R3).
- The catalog overlap check (stricter version still returns zero).
- Figure/number consistency, offline interactivity, animation spec, checksums.
- Hype: there is none. The counterexamples (9GG0 P301L, 9EOH recombinant V337M, 33WM murine-seeded)
  are given prominence rather than buried, the post-hoc 34 Å band is explicitly labelled post hoc, the
  temporal holdout is explicitly denied the status of blind validation, and the falsification protocol
  correctly demands template-free blinded model building. The epistemic hygiene here is well above the
  norm for this program.

---

## 4. Mandatory fixes before publication

1. **Report the lab-level analysis next to the group-level one.** State explicitly that the 9 study
   groups resolve to **3 laboratories (LMB Cambridge 5, Indiana 3, UCSF 1)**, give the lab-level
   unweighted mean **3.555 Å** and the lab-level two-sided sign-flip **p = 2/2³ = 0.25**, and say that
   the 0.00390625 figure assumes exchangeability across study groups rather than laboratories. Add
   `lab_level_p` and `n_labs` to `metrics.json` and to `meta.json → headline_metrics`.
2. **Disclose that 9R8A/9R8D is an unpublished deposition by the same depositors as the Qi 2025 group**
   (Qi C., Scheres H.W.S., Goedert M.; "To be published", no DOI), and report the effect with that
   group dropped.
3. **Correct the "two spans" framing.** State in the Results that the density registration gains
   CC **+0.63 at the 348 landmark and only +0.02 at the 369 landmark**, and that the 369–378 segment is
   internally rigid (mean |ΔD| 0.15–0.42 Å). Describe the observable as *a displacement of the
   347‑KDR‑349 β-arc measured against a static 368–370 reference*, not as a two-sided bend. Revise the
   title or the "Significance if true" sentence accordingly.
4. **Report that the chosen span is not the maximal within-fold contrast.** Give the 348↔313 contrast
   (+4.4 Å in 5O3L/5O3T, +5.0 Å in 6HRE/6HRF) and note that 313–317 is the SF interface strand.
   Explain that 348↔369 was fixed by the earlier (different) screen, which is why the larger contrast
   was not substituted — this strengthens the paper by showing the endpoint was not re-optimised.
5. **Add the φ/ψ restraint confounder.** Quote Fitzpatrick 2017's Methods: ϕ/ψ angle restraints were
   imposed on the three-residue β-arc **347KDR349** using dihedrals from PDB 1QRE. State that the
   moving landmark is the restrained segment and that this restraint propagates through templated
   model building.
6. **Promote the helical-symmetry confounder out of the limitations list.** State that PHF
   reconstructions impose an additional 2₁ screw symmetry absent from SFs, that this is confounded
   with the exposure in every pair and every laboratory, and give the supporting evidence: PHF entries
   show per-chain D spread of 0.0006–0.0011 Å versus 0.02–0.82 Å for SF entries. Add Fitzpatrick
   2017's statement that the SF second protofilament's β-helix is more disordered.
7. **Report the chain-level worst case against the 2.5 Å threshold.** Give the min-SF-chain minus
   max-PHF-chain delta per pair, state the minimum is **2.564 Å (V337M), a margin of 0.064 Å**, and
   note that 9EO7 contributes a single eligible chain while 9EO9's two chains differ by 0.815 Å. Add
   `chain_worst_pair_delta` to `metrics.json`. Either keep 2.5 Å and disclose the thin margin, or
   lower the threshold.
8. **Report the full radius sensitivity.** Give min/median/max at 5, 6 and 7 Å (5 Å minimum
   **0.824 Å**; 7 Å minimum 1.761 Å), state the rule by which 6 Å was chosen as primary, and note that
   the 9EO7→9EO9 registration starts from an anticorrelated patch (CC −0.532).
9. **Fix `prior_work_audit.md`.** Add Sugiyama 2024's second finding (a *consistent* PHF-vs-SF change
   in side-chain orientation relative to the Cα backbone, concentrated at the interface repeat) and
   explain why the present claim is still distinct. Add Falcon 2018's conclusion that tau filament
   structures do not vary significantly between AD individuals, and what that implies for effective
   sample size.
10. **Housekeeping.** (a) Run the released `reproduce.py` end-to-end on Colab and state that the
    released file is the file that produced the released numbers, or keep the current disclosure and
    say plainly that figures and metrics came from two revisions of the same script. (b) Reword the
    Figure 02 caption: the 6VHL/6VI3 comparison was removed from inference, not "counted once".

---

## 5. Closing assessment

The quantitative core of this paper is **sound and exactly reproducible**. The author anticipated most
of the obvious attacks — reused maps, resolution confounding, coordinate scaling, multiplicity,
decoys, laboratory counterexamples — and the forward/reverse-symmetric density registration is a real
control, not a decoration. The prospective protocol is genuinely falsifiable and correctly specifies
template-free blinded model building, which is exactly the condition that would discriminate biology
from inheritance.

What the paper does not yet do is tell the reader **where the signal actually lives** (one landmark,
one β-arc, measured against the interface repeat), **how few independent pipelines are behind it**
(three, not nine), and **that the two most specific mechanical confounders are documented in its own
primary reference** (imposed φ/ψ restraints on 347KDR349; imposed 2₁ symmetry on PHFs only). With
fixes 1–10 the conjecture stands as an honest, narrow, testable claim. Without them, the Results
section reads stronger than the evidence supports — which is the one thing this program does not
permit.

**`PASS_WITH_REVISIONS`.**
