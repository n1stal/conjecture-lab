# Prior work and novelty audit

**Verified on 2026-12-20.** This is a claim about measurements in deposited structures. It concerns the distance between the Cα centroids of tau 347–349 and 368–370 within one chain, and the sign and magnitude of its change from paired helical filaments (PHFs) to straight filaments (SFs) with the Alzheimer fold.

## Search record

[Europe PMC](https://www.ebi.ac.uk/europepmc/webservices/rest/search?query=TITLE_ABS%3A%28tau%20AND%20%22straight%20filaments%22%20AND%20%22paired%20helical%22%29&format=json&pageSize=200) returned the following results. Counts refer to each query separately. The first used page size 200 and the others 400, with JSON output and no date filter. Results include preprints, reviews and irrelevant hits. The record in [data/literature.json](data/literature.json) preserves the titles, IDs, exact requests and response hashes. I screened titles for close comparisons and checked the closest papers through searchable article text, indexed excerpts, abstracts and deposition metadata. Some full texts were inaccessible. I did not perform a systematic review.

| Search string | Hits |
|---|---:|
| `TITLE_ABS:(tau AND "straight filaments" AND "paired helical")` | 90 |
| `tau AND ("D348" OR "Asp348") AND ("K369" OR "Lys369") AND (filament* OR fibril*)` | 12 |
| `TITLE_ABS:(tau AND (filament* OR fibril*) AND ("geometry" OR "classification" OR "topology") AND (cryo* OR polymorph*))` | 19 |

Additional targeted web searches included these strings.

- `tau "D348" "K369" fibril folds distances cryo-EM Alzheimer CTE`
- `tau filament "348" "369" residues distance CTE Alzheimer cryoEM angle beta helix C-shaped kink`
- `tau "more open" "SFs" PHFs Alzheimer bend filament protofilament C shape different opening conformation curvature interprotofilament packing`
- `tau paired helical and straight filaments "more open" tips C shape AD SF PHF tau "distance" larger angle AD fold PHFs SFs tau morphometry`
- `Alzheimer tau cryo-em "D348" "K369" straight versus paired helical centroid span "PHF" SF tau width landmark residues 3D analysis`
- `tau classification amyloid folds tauopathies 3D geometric distance Cα machine learning residue distance motif comparison Alzheimer CTE 'distances'`
- `site:rcsb.org/structure/6VI3 EMD 0260 map electron SF 6HRF same tau`

The RCSB Search API query used exact matches for accession P10636 and method ELECTRON MICROSCOPY with all hits returned. The [manifest](data_manifest.json) includes the exact query, 253 frozen hits, controls, raw-file URLs, dates, hashes and labels. The [UCLA Amyloid Atlas](https://people.mbi.ucla.edu/sawaya/amyloidatlas/) provided a separate cross-check for tissue origin and morphology where available. PDB records took precedence for accessions and reconstruction data. For example [6VI3](https://www.rcsb.org/structure/6VI3) and [6HRF](https://www.rcsb.org/structure/6HRF) both refer to EMD-0260. The [9R8A](https://www.rcsb.org/structure/9R8A) and [9R8D](https://www.rcsb.org/structure/9R8D) records list Qi C., Scheres H.W.S. and Goedert M. and give “To Be Published” with no article DOI. They have PDB identifiers and data DOIs. Their investigators overlap with Qi et al. [9]. We group both series with the Cambridge LMB for the laboratory analysis.

## What was already known

| Closest work | What it establishes | Scope of the proposed addition |
|---|---|---|
| Fitzpatrick et al. [1], Falcon et al. [2], Arakhamia et al. [3] | Shared protofilament core and distinct interfaces. Extended Data Fig. 5 of [1] already compares the cores and reports a backbone RMSD of 1.2 Å. | A global RMSD does not specify the direction of an individual internal displacement. We measure the KDR arc against a downstream reference and also compare it with the SF interface strand. |
| Hallinan, Shi, Fernandez, Ghosh, Hoq and Qi [4–9] | Alzheimer-fold filaments across different conditions, including genetic disease, ligand exposures and additional assembly types. | These papers supplied comparison models. The present study reuses their structures retrospectively. |
| Falcon, Shi and Schweighauser [10–12] | Distinct CTE and other folds, including unusual P301 structures. | The original broad screen fails on P301L. A narrower, conditional PHF–SF prediction survives in the human brain panel. |
| Sugiyama et al. [13,14], Louros et al. [15], Duran-Romaña et al. [16] | Sugiyama et al. [13] directly compare 5O3L with 5O3T. Table 4 and Fig. 10 highlight a difference in R3, residues 306–336, using linking numbers. Local conformer and energy signatures are also established. | The proposed span lies beyond R3 and gives a signed distance contrast across multiple series with an EM density check. It does not claim priority for geometrical classification or motif analysis. |
| Lövestam et al. [17,18] and Qi et al. [9] | Laboratory filaments can adopt known and intermediate structures. | Recombinant V337M PHF 9EOH specifically contradicts unrestricted transfer of the human PHF cutoff. |
| Shi et al. [5,21], Merz et al. [19], Kunach et al. [20], Angehrn et al. [22] | PET ligand densities and binding sites have been studied, including a site close to K347/D348 in [22]. | The centroid distance describes backbone geometry only. Actual ligand coordinates provide a check against a direct bridging interpretation. |
| Yang et al. [23] | Human Aβ42 types I and II. | Useful nonhomologous controls for the same span in sequence space. Neither has tau residue labels. |

### Closest precedents and model dependence

[Sugiyama et al. (2024)](https://www.nature.com/articles/s41598-024-58221-5) [13] already reported a consistent change in side-chain orientation relative to the Cα backbone where filaments interact. Their PHF and SF analysis used 5O3L and 5O3T, with the largest linking-number change in repeat R3. This anticipates a systematic packing-associated difference. Our Cα-only measurement follows the 347–349 KDR β-arc in R4 relative to 368–370, just beyond R4. Its larger exploratory contrast with the R3 interface strand strengthens the connection to that work. The proposed addition is a particular signed centroid threshold across series, paired with local map comparisons and a prospective specimen-level failure rule.

[Falcon et al. (2018)](https://link.springer.com/article/10.1007/s00401-018-1914-z) [2] found no significant structural variation among the individuals with AD they examined. Repeated reconstructions can therefore sample the same two conformations. The eleven pairs support recurrence in deposited models. They provide much less information about population variability than eleven independent biological discoveries would. Nine study groups reduce to three overlapping research pipelines when grouped by laboratory. Even that grouping cannot eliminate shared templates.

The [Fitzpatrick et al. Methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC5552202/) [1] describe restraints on the exact KDR arc using angles from the unrelated [1QRE structure](https://www2.rcsb.org/structure/1QRE), a PHF-specific screw operation, and greater disorder of the second SF β-helix. [Hallinan et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC8270882/) [4] used 5O3L as a PHF starting structure. Their [7MKF validation report](https://files.rcsb.org/validation/view/7mkf_full_validation.pdf) records a full 4.77 Å rise and −1.2° twist. The recurrence of a contrast under a different symmetry description does not exclude inheritance of a previous model.

Follow-up searches on 2026-12-20 included `Fitzpatrick 2017 347KDR349 restraints "1QRE" tau 333GGG335 "angle restraints"`, `Fitzpatrick 2017 PHFs helical symmetry "more disordered" second protofilament β-helix 4.7/2`, `Sugiyama 2024 classification tau side-chain orientations consistent change R3`, `Falcon 2018 tau "no significant variation" AD common fold 1914-z` and `Hallinan "helical symmetry" 7MKF paired helical PHF pseudo 21 screw "Structure of Tau filaments in Prion" rise 4.77 2.38 cryo-em`. We checked the depositing authors, primary paper status and helical parameters against the mmCIF records.

**Verdict.** I found no prior report of this exact pair of three-residue centroids, a specified paired increase of at least 2.5 Å, and a test of the displacement against local EM density after withholding both neighborhoods from alignment. The novelty claim is provisional. The structures, their common fold, small conformational differences and assembly-dependent interfaces are established. An earlier paper measuring the same relation would reduce this to a replication and extension. The choice of endpoint and the move to a within-fold question were retrospective.

## Overlap check

All 270 supplied records in `claude_conjectures_270.json` had paths under `/genome-gazing/`. A case-insensitive search over every title and path for `tau|alzheimer|amyloid|fibril|neurodegener|parkinson|prion|dementia|tangle|PHF|MAPT|cross.beta|filament|synuclein` returned zero hits. File SHA-256 was `830ee261d75e19a70643e9977a160f000cc2d3035b5d391e44ad400f83aa4fb1`. No overlap was identified in the supplied catalog. This check cannot cover unlisted projects.

## Verified sources

All 23 DOI strings were independently retrieved from Crossref by exact DOI and matched to the titles below. Europe PMC and PubMed supplied bibliographic metadata. The machine-readable audit records Crossref response hashes. Reference numbers are shared with the report.

1. Fitzpatrick AWP et al. (2017). [Cryo-EM structures of tau filaments from Alzheimer's disease](https://doi.org/10.1038/nature23002). DOI `10.1038/nature23002`.
2. Falcon B et al. (2018). [Tau filaments from multiple cases of sporadic and inherited Alzheimer's disease adopt a common fold](https://doi.org/10.1007/s00401-018-1914-z). DOI `10.1007/s00401-018-1914-z`.
3. Arakhamia T et al. (2020). [Posttranslational Modifications Mediate the Structural Diversity of Tauopathy Strains](https://doi.org/10.1016/j.cell.2020.01.027). DOI `10.1016/j.cell.2020.01.027`.
4. Hallinan GI et al. (2021). [Structure of Tau filaments in Prion protein amyloidoses](https://doi.org/10.1007/s00401-021-02336-w). DOI `10.1007/s00401-021-02336-w`.
5. Shi Y et al. (2021). [Cryo-EM structures of tau filaments from Alzheimer's disease with PET ligand APN-1607](https://doi.org/10.1007/s00401-021-02294-3). DOI `10.1007/s00401-021-02294-3`.
6. Fernandez A et al. (2024). [Cryo-EM structures of amyloid-β and tau filaments in Down syndrome](https://doi.org/10.1038/s41594-024-01252-3). DOI `10.1038/s41594-024-01252-3`.
7. Ghosh U et al. (2024). [Cryo-EM structures reveal tau filaments from Down syndrome adopt Alzheimer's disease fold](https://doi.org/10.1186/s40478-024-01806-y). DOI `10.1186/s40478-024-01806-y`.
8. Hoq MR et al. (2024). [Cryo-EM structures of cotton wool plaques' amyloid β and of tau filaments in dominantly inherited Alzheimer disease](https://doi.org/10.1007/s00401-024-02786-y). DOI `10.1007/s00401-024-02786-y`.
9. Qi C et al. (2025). [Tau filaments with the Alzheimer fold in human MAPT mutants V337M and R406W](https://doi.org/10.1038/s41594-025-01498-5). DOI `10.1038/s41594-025-01498-5`.
10. Falcon B et al. (2019). [Novel tau filament fold in chronic traumatic encephalopathy encloses hydrophobic molecules](https://doi.org/10.1038/s41586-019-1026-5). DOI `10.1038/s41586-019-1026-5`.
11. Shi Y et al. (2021). [Structure-based classification of tauopathies](https://doi.org/10.1038/s41586-021-03911-7). DOI `10.1038/s41586-021-03911-7`.
12. Schweighauser M et al. (2025). [Distinct tau filament folds in human MAPT mutants P301L and P301T](https://doi.org/10.1038/s41594-025-01575-9). DOI `10.1038/s41594-025-01575-9`.
13. Sugiyama M et al. (2024). [Mathematical topology and geometry-based classification of tauopathies](https://doi.org/10.1038/s41598-024-58221-5). DOI `10.1038/s41598-024-58221-5`.
14. Sugiyama M et al. (2025). [Geometry based prediction of tau protein sites and motifs associated with misfolding and aggregation](https://doi.org/10.1038/s41598-025-93304-x). DOI `10.1038/s41598-025-93304-x`.
15. Louros N et al. (2024). [Local structural preferences in shaping tau amyloid polymorphism](https://doi.org/10.1038/s41467-024-45429-2). DOI `10.1038/s41467-024-45429-2`.
16. Duran-Romaña R et al. (2025). [Energetic profiling reveals thermodynamic principles underlying amyloid fibril maturation](https://doi.org/10.1038/s41467-025-65035-0). DOI `10.1038/s41467-025-65035-0`.
17. Lövestam S et al. (2022). [Assembly of recombinant tau into filaments identical to those of Alzheimer's disease and chronic traumatic encephalopathy](https://doi.org/10.7554/elife.76494). DOI `10.7554/elife.76494`.
18. Lövestam S et al. (2024). [Disease-specific tau filaments assemble via polymorphic intermediates](https://doi.org/10.1038/s41586-023-06788-w). DOI `10.1038/s41586-023-06788-w`.
19. Merz GE et al. (2023). [Stacked binding of a PET ligand to Alzheimer's tau paired helical filaments](https://doi.org/10.1038/s41467-023-38537-y). DOI `10.1038/s41467-023-38537-y`.
20. Kunach P et al. (2024). [Cryo-EM structure of Alzheimer's disease tau filaments with PET ligand MK-6240](https://doi.org/10.1038/s41467-024-52265-x). DOI `10.1038/s41467-024-52265-x`.
21. Shi Y et al. (2023). [Cryo-EM Structures of Chronic Traumatic Encephalopathy Tau Filaments with PET Ligand Flortaucipir](https://doi.org/10.1016/j.jmb.2023.168025). DOI `10.1016/j.jmb.2023.168025`.
22. Angehrn FN et al. (2025). [Binding Sites of a PET Ligand in Tau Fibrils with the Alzheimer's Disease Fold from 19F and 13C Solid-State NMR](https://doi.org/10.1021/acs.biochem.5c00016). DOI `10.1021/acs.biochem.5c00016`.
23. Yang Y et al. (2022). [Cryo-EM structures of amyloid-β 42 filaments from human brains](https://pubmed.ncbi.nlm.nih.gov/35025654/). DOI `10.1126/science.abm7285`.
