# Mechanical verification receipt (v2)

- Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Three selected theorems: no_binary_two_club, binary_club_weight_bound, binary_linear_set_nonscattered_gap, under namespace BinaryTwoClub. All checked in the original working sources with warnings as errors and only [propext, Classical.choice, Quot.sound].
- The original v1 exact problem package is immutable, SHA256 7211db96e8a86b59a846b3ac936e977d763d5171c960dc3c32499dbe718b1635.
- Combined source closure MODULES includes the original theorem and both stronger all-parameter results. ModelDefs consolidates all five public mathematical definitions, reproduced literally in the standalone Challenge; no local import in Challenge.
- To reproduce pinned source: `lake update`, `lake exe cache get`, `./verify.sh`. Challenge has three intentional sorry placeholders, one per selected theorem; no proof file contains sorry/admit/native_decide.
- Independent fresh replay of all 44/44 frozen modules passed with warnings as errors, with source-only dependency path (no working project .oleans). All three selected theorem axiom closures are exactly the standard three. Independent source manifest SHA256 d744faf413593e25a733af3d981e2dae38cf43efaf051e35d1713d56203108c5 included as INDEPENDENT_SOURCE_SHA256SUMS; all 44 sources and standalone Challenge compared byte-for-byte to audited copies.
- Standalone Challenge (only three expected `sorry` warnings) and canonical raw AST comparison of all five model definitions plus all three theorem types pass. Raw audit SHA256 30939c095c2faf214536d52a113c3bc5410be42aa5fe14ad7726764d68c3a35d, exact `cmp` after normalizing the command filename. Independent raw replay matched this digest.
