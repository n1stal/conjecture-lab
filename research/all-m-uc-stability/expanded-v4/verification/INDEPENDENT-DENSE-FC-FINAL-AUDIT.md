# Independent dense-core companion audit

December 4, 2026. Static semantic and staged/fresh-object audit by a second internal proof worker, without executing another Lean compiler. The fresh companion replay was executed separately by its assigned verifier, using the previously strictly replayed hereditary, rooted, and Falgas–Ravry dependency objects. This note does not claim that I personally reran that dependency closure.

## Exact meaning and scope

- `UCSizeStability.DenseFC.dense_two_thirds_weight`: for every actual finite union-closed family `F` and marked set `J`, if `2*2^J.card ≤ 3*(F ∩ J.powerset).card`, the total incidence of elements of `J` among the actual rows of `F` is at least `J.card * F.card / 2`. The ambient ground may contain arbitrary exterior elements. The corresponding `dense_two_thirds_frankl` gives an element of nonempty `J` in at least half of F.
- `UCSizeStability.DenseFC.dense_uniform_sharp_witness`: for every marked ground of size at least three there is a genuine union-closed family using that whole ground, of density strictly below 2/3 and within `2/(3*2^n)` of it, whose uniform marked average is strictly less than half the ground size. This sharpness concerns the uniform **mean-weight criterion only**, not a counterexample to Frankl or to existence of an abundant coordinate.
- `UCSizeStability.DenseFC.marked_density_threshold_strict`, via `dense_configuration_extension` and `dense_below_two_thirds_frankl`: there is a strictly positive fixed epsilon below 2/3 such that, for every finite ambient ground and actual union-closed family `F`, every subconfiguration `C ⊆ F` all of whose rows are subsets of nonempty marked `J), of size at least `(2/3 - epsilon) * 2^|J|`, forces some `i ∈ J` to occur in at least half of F. There is no union-closure premise on C in this final literal subconfiguration theorem. C need not exhaust the pure core. Unused ambient coordinates are allowed.
- The actual closed witness is `fcEps = 1/(288*(rootRate+1)*(fcLambda+1))`, where `Hered.scale = 2^32769`, `rootRate = 129+8*Hered.scale`, and `fcLambda = 18+12*Hered.scale`. The constant contains no dependence on the ground type, marked set, or F; hence it is uniform even though the type parameter is implicit before the existential in the Lean declaration. The explicit constant is extraordinarily conservative, and the result does not assert a meaningful practical numerical threshold reduction.

## Model and proof chain

The underlying `Family α` is exactly `Finset (Finset α)` and union closure is `∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F`. Weight is the ordinary sum of cardinalities of rows. Support means every row is contained in J. `pureCore F J = F ∩ J.powerset`, `traces F J = F.image (fun A => A \ J)`, and `fibre F J E` is the image of the actual rows having exterior trace E by intersection with J. The trace-fibre projection is injective on each trace, proved in the source; no multiset proxy is used. The fibre is union closed and absorbs the pure core by actual union in F.

The relative interval ledger is on the same genuine ordered finite sets; it uses tracked rising intervals and the Harris inequality for their actual upper-set geometry. The scalar inequalities use integer cardinalities or exact real algebra only, not a numerical optimizer. The near-threshold proof identifies a bad actual fibre from the sum of all marked coordinate degrees, invokes the independently checked hereditary edge-stability and majority-root geometry, and obtains a marked codimension-one pure core of density at least 2/3. It then applies the established all-extension 2/3 result to that core. The singleton-ground case is handled directly. No assumption of the Frankl conjecture or any unproved external stability theorem is introduced.

The final statement is an all-extension Frankl-complete density criterion, not the full union-closed sets conjecture and not an improvement of the already stronger **ambient** density theorem of Karpas (2017). The prior ambient average-density result of Balla–Bollobás–Eccles and the ambient existential stability theorem of Eccles are credited. The relative argument uses standard Harris correlation and rising-compression machinery, with related localized Reimer work by Rodaro. Independent novelty is not certified by this static source/model audit.

## Actual objects and receipts

Every one of the twelve companion source modules was inspected for forbidden proof escape tokens; none was found. Independently computed SHA256 checksums of the staged and fresh companion `.olean` files match byte-for-byte in every case. The last column gives the count of fresh axiom reports in that module; every report is exactly `[propext, Classical.choice, Quot.sound]`. These are byte and semantic checks of the actual local sources/objects/logs, not a claim of a new compiler run.

| Module | Source SHA256 | Staged and fresh object SHA256 | Standard-three axiom reports |
|---|---|---|---:|
| `DenseFCArithmetic` | `9084cdc8462c3c9777c57e6aef60c259fad6c347740fc49d69fee4564eeb3b07` | `07ab45b3be4dd973d4f6c3c8f2d68f569964c02c06e02411f5d7aae7f863e498` | 3 |
| `DenseFCCorollary` | `e3d67347bf1160c3f79bd0af49261fa5f8880ea320def0a0922411b247fd2061` | `7feb31d39c315d8786ee9546d80a5d6839b81676c9aa8a6460e27c110e0c7cff` | 3 |
| `DenseFCFinal` | `e16336fcd00926e58a49499f8a786f97915051ac6f67b7e6893cd11b6c9dc6c5` | `2d3857e0111e4b3563f00cb07e8164ac650b415a1b887d446ab9217b8f97f2b1` | 3 |
| `DenseFCNearArithmetic` | `268e11c0d6f9dbfeaca3c71800046d99f50cf26f0474e0a83e1497a4723c4f8c` | `63a141d2fb4c4d40741ce5768362b4b9071c2275860e40567d9cdda2a556a133` | 6 |
| `DenseFCNearCore` | `83a6068e3e1bcc162ced1f12f17c909799ed50afd4b8b43238103b9920719e47` | `3d7d3a7cc4d99af843ece0045fba48223a4836ba4264de8f3e87b67fa164e95b` | 1 |
| `DenseFCNearFinal` | `50fca199ac683fd309edcf8c21af4c616e7871eebd8959c8fb1c98da8417e7f5` | `d8d5d6ed0c43b86b5d9d9468fcced2e2eb3a210f1f83cfae717b02096499a720` | 3 |
| `DenseFCNearGeometry` | `ab6dad9a7835c333c2f96e32941a06b9e4a48f2abf33e08e81c675c46bb607ae` | `e3cb5b80e3f5c49338457efb0f49cdecbb2cb8faca7bb9b5a343361fba0c82e2` | 4 |
| `DenseFCRelative` | `4f27dd952756fd8f3c1c4f3e64e1113e1e566eadda0e1103e9d22316d4d18ee3` | `d03f61fd2da74d4710dcac40bc52bda8819d27a85516bfb9dd7d79d7bf3d0cd0` | 3 |
| `DenseFCRising` | `da303bd54ac5a5e02be389091ed411a49ba81b0b2933dda3bcb7a954775dd804` | `e581de0c005dda23ce21c7b17403667901fe25db82408429acb1cd82fe12ee69` | 3 |
| `DenseFCSharp` | `a7ac753af3349c80188c4658de2e9b4274efdb8ae3ad2e0a889c756612732171` | `024469b94adf39dc6df4bd4f428c10d34c58bb23094c27a02bfeede9bb6fb30a` | 2 |
| `DenseFCTwoThirds` | `978874495ef90e2abdd2f2b6e14e83a267ffbd25d62e56323f7d9f66a4c67bdc` | `24c1c7a4cb0da04578d5361640a59122571c0a73a54eac58794294ed2a1eb3c8` | 4 |
| `DenseFCUnionGate` | `a61729e00fee1cb80d6d735072800d32f7d810a9ac224f225ce718b68ed16191` | `dc61e73371937ea81639ec9871550967fde9b325a32d4e26a96d4eaa350b0c71` | 1 |

Final endpoint `DenseFCNearFinal.lean` has source SHA `50fca199ac683fd309edcf8c21af4c616e7871eebd8959c8fb1c98da8417e7f5`; final fresh object SHA `d8d5d6ed0c43b86b5d9d9468fcced2e2eb3a210f1f83cfae717b02096499a720`. The exact final declaration and its two literal-source helpers print only the three standard Lean axioms in both staged and fresh logs.

**Audit result: PASS** for the stated 2/3 marked mean theorem, its entire uniform-mean sharpness family, and the strict sub-2/3 universal existential marked criterion. The formal and mathematical scope distinctions above must be preserved in dissemination.
