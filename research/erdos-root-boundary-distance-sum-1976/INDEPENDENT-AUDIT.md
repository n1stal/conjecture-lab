# Independent strict fresh audit of exact 1976 root-boundary distance sum

PASS, private checkpoint, 2026-12-05. No compiler invoked for this independent audit.

* Portable archive SHA256 a0ff9a565fd3d0d79be3280ab05ae5d8b8664762d1585bb016549e2da93c8a16.
* Fresh ledger e566204d1611e190b2d4afd3399f181ce2670548755cde0fa2260d60fdbbb3ba.
* Terminal exact source RootSumTopologicalBoundary.lean 502705d42e2abe7402926bfe8cdd96baaa08ff28052236c17dcee6bf40f7bebf.
* Terminal object ee9082e7532292fa4c8845d7f7adf5b73184e7b869d793eaa87e8f17360e68cd.
* Independently checked all 32 fresh source and 32 fresh .olean hashes against ledger, current and archive source; 32 raw JSON exact row and full output in consolidated log, all result 0, no error/sorryAx; peak RSS maximum 1797156 KiB.
* Portable archive 88 regular safe members/87 manifest entries, every manifest hash independently recomputed. Exact 32 raw JSON, 32 sources, consolidated run, ledger, final axioms, source manifest and seal byte-match local fresh.
* TeX a60c94d8dd565c761d0d639a6fce9834c041c1615d741385748224437da76fcd; PDF 24e5f121af6c3223e4dd78035aebebeb514041857fdc511906e1410bebc0c882. README/source crosswalk accurately distinguish scope and prior Geng–Qiu maximum-radius result.

All ten terminal exact declarations display only [propext, Classical.choice, Quot.sound]:
- modulusLevel_eq_frontier
- modulusLevel_eq_closed_frontier
- rootLevelDistance_eq_boundary
- root_topological_boundary_sum_lower
- root_boundary_sum_lower
- root_boundary_sum_attained
- root_boundary_sum_eq_iff
- root_boundary_sum_degree_one
- root_boundary_sum_gt_log_two
- root_boundary_sum_log_two_sharp

Literal scope: arbitrary monic complex polynomial of positive degree via actual root map, each root counted with multiplicity, all roots closed unit disk; actual positive real subunit level t<=1. The lower bound n((1+t)^(1/n)-1) is exact. Attainment polynomial X^n-1 is provided for every n>0 and t>0; exact equality classification for n>=2 and t<=1 is X^n-C c with |c|=1. Degree one has sole actual level distance t. At t=1 the sum strictly exceeds log 2 but approaches it. The actual modulus level equals both open and closed topological frontiers for every nonconstant complex polynomial and positive t; hence no proxy for distance. Underlying kernel uses actual LDL congruence and exact Cauchy determinant; repeated points handled by explicit continuity, equality by second diagonal deficit and permutation. No hidden fixed-rank or distinct-root hypothesis in endpoint.

Primary rechecked https://www.renyi.hu/~p_erdos/1976-12.pdf, §5 print p.350, immediately following the connected sharp-bound question, separately asks if a positive absolute bound survives replacing connectedness by |z_i|<=1. The present exact disk theorem fully answers that latter question. The broader connected-only sharp bound is STILL OPEN; do not misreport it as solved. The newly derived connected product lower via Koebe (1/4) is a mathematics-only companion and not the sharp conjecture. Prior Geng–Qiu single maximum-radius result explicitly credited.
