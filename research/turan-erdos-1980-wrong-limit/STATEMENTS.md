# Exact formal statements

The Baire-category crossing property and localized polynomial peaks supply exact interpolation values at dense near-midpoint nodes. Degree-compatible blocks, globally fresh node choices, and balanced grid multiplicities give actual rowwise interpolation, uniform empirical distribution, and a summable measure bound for nonzero peaks. The category bound for arbitrary vanishing-mesh arrays uses the interpolation equalities at dense nodes. The core continuous example and category restriction are formally checked; the supplemental Lipschitz result in the paper is not included in the Lean claim.

Terminal declarations (see source/WrongLimitFinal.lean and its imports):
- `TuranErdos1980.awaySet_meagre`
- `TuranErdos1980.wrongLimitSet_meagre`
- `TuranErdos1980.turan_erdos1980_wrong_limit_dense_uniform`
- `TuranErdos1980.turan_erdos1980_wrong_limit_negative`

Fresh module receipts are in BUILD-RECORDS.tsv and raw/. Checked axioms are in FINAL-AXIOMS.txt.
