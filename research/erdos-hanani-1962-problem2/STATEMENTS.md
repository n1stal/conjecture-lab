# Exact formal statements

The original sequence has a_n=4^j at n=16^j,16^j+1,16^j+2 (j≥1), and a_n=1 otherwise. Every index has a neighboring valid index of at least equal magnitude. Each triple has an odd signed net jump of size at least 4^j, forcing an area of order 16^j on one adjacent unit-increment interval; finite Cesàro convergence would require this area to be o(16^j). The theorem gives simultaneous failure of both original sufficient conditions for the empty attainable set.

Terminal declarations (see source/EH1962Final.lean and its imports):
- `ErdosHanani1962.erdos_hanani_1962_problem2`
- `ErdosHanani1962.not_isolated_necessity`
- `ErdosHanani1962.not_relative_necessity`
- `ErdosHanani1962.not_disjunctive_necessity`

Fresh module receipts are in BUILD-RECORDS.tsv and raw/. Checked axioms are in FINAL-AXIOMS.txt.
