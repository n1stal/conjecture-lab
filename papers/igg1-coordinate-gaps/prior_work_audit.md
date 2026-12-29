# Prior work and catalog audit

Reviewed 2026-12-20. The priority question concerns the **method dependence of local coordinate completeness** in the first constant domain of an antibody fragment. General loop disorder has clear precedent.

## Closest verified work

* [Sela-Culang, Alon & Ofran (2012), *A systematic comparison of free and bound antibodies reveals binding-related conformational changes*](https://pubmed.ncbi.nlm.nih.gov/23066154/), [10.4049/jimmunol.1201493](https://doi.org/10.4049/jimmunol.1201493). The closest precedent. Their survey of 141 crystal structures for 49 antibodies included the CH1-1 loop. Its disorder and high displacement parameters already have literature support. Their main comparison was between free and bound antibodies. A general “this loop is mobile” discovery claim would fail.
* [Teplyakov et al. (2016), *Structural diversity in a human antibody germline library*](https://doi.org/10.1080/19420862.2016.1190060). Crossref title query verified 10.1080/19420862.2016.1190060. [Article](https://pmc.ncbi.nlm.nih.gov/articles/PMC4968113/) reports recurring disorder between the first two heavy constant-domain strands in a human Fab library.
* [Dillon et al. (2008), *Structural and functional characterization of disulfide isoforms of the human IgG2 subclass*](https://pubmed.ncbi.nlm.nih.gov/18339626/), [10.1074/jbc.M709988200](https://doi.org/10.1074/jbc.M709988200). Its [comparison to an intact IgG1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3259628/) explicitly describes absent density over the Ser131–Thr139 stretch, the basis for the nine-position window.
* [Davies et al. (2023), *Crystal structures of the human IgD Fab reveal insights into CH1 domain diversity*](https://doi.org/10.1016/j.molimm.2023.05.006). Crossref and Europe PMC record 37267832 verified 10.1016/j.molimm.2023.05.006. Compares CH1 loops across isotypes. This is why an exact human constant-region reference matters.
* [Guo et al. (2024), *VCAb: a web-tool for structure-guided exploration of antibodies*](https://doi.org/10.1093/bioadv/vbae137). Europe PMC record 39399372 verified 10.1093/bioadv/vbae137. The [VCAb resource](https://fraternalilab.cs.ucl.ac.uk/VCAb/) already addresses domain coverage and missing coordinates.
* [Mallet et al. (2025), *Finding antibodies in cryo-EM maps with CrAI*](https://pubmed.ncbi.nlm.nih.gov/40203077/), [10.1093/bioinformatics/btaf157](https://doi.org/10.1093/bioinformatics/btaf157). The [article](https://academic.oup.com/bioinformatics/article/41/5/btaf157/8109434) mentions the absence of entire Fab constant regions from some models. [Correction](https://pubmed.ncbi.nlm.nih.gov/40613660/) verified as [10.1093/bioinformatics/btaf369](https://doi.org/10.1093/bioinformatics/btaf369).
* [Kung et al. (2025), *Disulfide-constrained Fabs overcome target size limitation for high-resolution single particle cryoEM*](https://pubmed.ncbi.nlm.nih.gov/41027970/), [10.1038/s41467-025-63766-8](https://doi.org/10.1038/s41467-025-63766-8). The [article](https://pmc.ncbi.nlm.nih.gov/articles/PMC12484979/) discusses poor resolution and masking of the constant domain. A similarly titled meeting abstract returned by Crossref, Sudhamsu (2025), [10.1063/4.0000613](https://doi.org/10.1063/4.0000613), is a distinct record. Only the journal article supports the comparison here.
* [EMBL-EBI training on local model assessment](https://www.ebi.ac.uk/training/online/courses/analysing-evaluating-macromolecular-models/local-quality-assessment/other-important-considerations/) explains why a flexible region can be missing and why homology can inform model completion. Presence and absence alone cannot establish the physical state.

* [Pintilie et al. (2020), *Measurement of atom resolvability in cryo-EM maps with Q-scores*](https://pubmed.ncbi.nlm.nih.gov/32042190/), [10.1038/s41592-020-0731-1](https://doi.org/10.1038/s41592-020-0731-1). Defines the resolvability measure. [wwPDB](https://www.wwpdb.org/news/news?year=2022) describes deposition of per-residue Q-scores in validation XML.

* [Lin et al. (2024), *Use of phase plate cryo-EM reveals conformation diversity of therapeutic IgG with 50 kDa Fab fragment resolved below 6 Å*](https://pubmed.ncbi.nlm.nih.gov/38890341/), [10.1038/s41598-024-62045-8](https://doi.org/10.1038/s41598-024-62045-8). This study describes rigid-body docking of a crystal structure into a therapeutic antibody reconstruction. It documents the practice. It cannot establish the fitting procedure for individual records in either panel.

## Audit follow-up

The [independent AI audit](REDTEAM_AUDIT.md) checked 25 panel deposits plus the reference Fab, all original citations, the catalog and the IEDB totals. Its verdict was `PASS_WITH_REVISIONS`. The audit describes the original package. In the revision, the common human IgG1 segment is CH1, [P01857](https://rest.uniprot.org/uniprotkb/P01857.fasta) 1–98 (EU Ala118–Val215). The A–B or CH1-1 loop window 14–22 is `SSKSTSGGT` (EU Ser131–Thr139). The light-chain check uses the human [kappa](https://rest.uniprot.org/uniprotkb/P01834.fasta) and [lambda](https://rest.uniprot.org/uniprotkb/P0DOY2.fasta) constant-region references. Co-omission of CH1 and CL supports an interpretation involving modeling choices. A literal reading of the audit’s zero-coordinate statement goes too far. Four of the 38 representatives, and seven of the 60 records before clustering, have a Cα at one or two aligned boundary positions. One additional record has no light chain declared. In both sets the entire light-chain domain is effectively absent, with no modeled copy extending beyond the second aligned position. No causal claim follows from the resolution comparisons.

In the corrected control the intact 5WCA Fab supplies both chains for solvent occlusion. The revised author key combines normalized surname and first initial. These changes preserve the conditional prediction and change the supporting analyses. The original 25.9% author-overlap figure applies to surnames alone. The corrected check flags 35 of 143 external representatives. The review is an internal AI assessment of the earlier version, without human peer review or formal verification.

## Search log

Web searches included the following terms, with follow-ups by exact title at Crossref, PubMed and Europe PMC. Results were screened for the actual comparison, species, structural method and unit of analysis. These are targeted searches, with no guarantee of exhaustive priority.

```text
site:uniprot.org/uniprotkb/P01834 IGKC human kappa constant
site:uniprot.org IGLC2_HUMAN constant lambda 2 IGLC human P0
Fab heavy human IgG1 CH1 EU 118-215 numbering loop 131 139 IgG1 CH1 Ser131 Thr139
Fab rigid body docking antibody complete Fab flexible elbow cryo-EM density fitted constant domains rigid body interpretation model PDB published
"10.1038/s41598-024-62045-8" site:pubmed.ncbi.nlm.nih.gov
human Fab IgG1 CH1 domain loop disordered missing density B factors multiple crystal structures survey CH1-1 loop
IgG1 CH1 constant region Fab high B-factors loop 130 antibody disorder missing residues CH1 crystal structural variability antibody vaccine
Fab antibodies cryo EM constant domain resolution disorder B factor flexibility dataset systematic study
antibody CH1 loop missing residues human IgG1 Fab "AB loop" PDB survey 2018 Fab constant regions B factors
Fab elbow IgG1 CH1 cryoem artefact reference model bias missing constant domain antibody structural database template survey antibody loop antibody cryo-EM missing residues
VCAb AND constant AND antibody
antibody AND "AB loop" AND "CH1" AND IgG1 AND disordered
"CH1" "disorder" Fab antibodies "loop" crystal antibodies IgG1 gap constant region antibodies sites Ser B factors absent PDB Fab AB loop
"cryo-EM" "missing residues" crystallography fewer missing loops X-ray PDB resolution missing amino acids modeling bias protein flexibility missingness comparisons
"CH1-1 loop" disordered "37%" Fab antigen binding 2012 Sela Culang conformational changes human
"CH1-1 loop" missing cryo-EM PDB x-ray antibody quantification modeling missing loop 2026
site:pubmed.ncbi.nlm.nih.gov Q scores Pintilie measurement atom resolvability 2020 cryo-EM
site:wwpdb.org Q score cryoEM validation residue Q score resolution per residue validation map
"CH1" "Q-score" Fab cryo EM constant region loop comparison human IgG model coordinate completeness
"antibody" "constant domain" "missing" Fab X-ray versus cryo-EM PDB percentage Fab coordinate omission sequence coverage "CH1"
Antibody "constant domains" "not modeled" cryo-EM data Fab usually omitted poorly resolved multiple structures EM PDB
"Fab" "constant region" "missing" "cryo-EM" coordinates PDB survey whole domain omission Fab CH1 model building coverage
site:pubmed.ncbi.nlm.nih.gov Sela-Culang 2012 Alon conformational changes DOI antibodies Fab
```

## Catalog comparison

Read all 270 path–title pairs in the supplied [snapshot](claude_conjectures_270.json), SHA-256 `830ee261d75e19a70643e9977a160f000cc2d3035b5d391e44ad400f83aa4fb1`. Compared organism, measurement and predicted relationship. Zero of 270 titles (0%) address deposited Fab coordinates, IgG1 loop modeling or comparisons between electron microscopy and diffraction. The nearest lexical matches concern lamprey receptor genetics (/genome-gazing/8, /80), host antibody fragments in bacteria (/112), hippo antibody gene organization (/111) and bristlemouth antibody genes (/79). None poses this measurement question. The file contains titles and paths only. The audit cannot certify unseen full texts or future updates.

## Novelty verdict

A qualitative rediscovery of either phenomenon would be insufficient. Sela-Culang et al. had already identified the CH1 loop and Mallet et al. explicitly described missing constant regions in EM models. No record screened here stated the joint quantitative forecast for an identical 98-position sequence, restricting the denominator to incomplete models, counting every exception, matching exposed area and footprint and checking transport to a separate panel. The contribution is a candidate quantitative rule for detecting selection effects in structural immunology. Neither priority nor a causal biophysical explanation is established.
