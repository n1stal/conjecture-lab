# Independent literal final audit

**Verdict:** PASS, exact source semantics, named-source scope and strict staged/fresh objects. This audit read and compared the actual source, pinned dependency source, staged and fresh object bytes, and log receipts; it did not launch a compiler.

## Primary question and normalization

Duffus–Sands, *An inequality for the sizes of prime filters of finite distributive lattices*, Discrete Mathematics **201** (1999), 89–99, DOI [10.1016/S0012-365X(98)00313-6](https://doi.org/10.1016/S0012-365X(98)00313-6), [author reprint](https://www.math.emory.edu/~dwight/papers/10-DS-Inequality.pdf), printed p.98 (PDF page index 9), equation (7) and the two following explicit Problems. They concern the least base `c>1` making the exponential upper-filter sum inequality hold on every finite distributive lattice, and whether each fixed `c>1` eventually works uniformly in lattice cardinality. The source already identifies the Boolean rank-three lattice followed by one new top as a lower-bound witness and the polynomial `3q^8-4q^7+1` (Theorem 4, pp.96–98). That witness and lower threshold are properly credited. The new content is universal sufficiency of its threshold and uniform eventual validity of every `c>1`. The separate source equation (3) for arbitrary lattices and full Frankl are not answered here. Targeted searches for the title, exact inequality, root and subsequent work did not locate a later full solution; this is bounded priority checking, not an exhaustive historical claim.

## Literal Lean correspondence

* `DuffusSands.JoinIrreds L = {a : L // SupIrred a}`, standard actual join-irreducibles; `latticeUpperCount` filters the actual finite `univ` by `a ≤ b`. No substitute lattice counts. `latticeIdeal` maps an original element to its actual lower irreducibles. `latticeBirkhoff` uses the proved Mathlib `OrderIso.lowerSetSupIrred`, not an assumed representation. Its surjectivity/injectivity and filter-image proofs give exact `lattice_ideals_card` and `lattice_frequency`.
* `duffus_sands_eventual` has precisely every fixed real `c>1`, one natural threshold `M`, and **all** finite nonempty distributive lattices `K` with `M ≤ Fintype.card K`; RHS is the literal sum over irreducibles of `c ^ latticeUpperCount` and LHS actual `card J(K) * c^(card K/2)` with real half power. No bound on the dimension or ground size.
* Poset arithmetic uses actual `Finset.univ.powerset.filter Lower`, `u` genuine containment count, actual minima and induced residual poset. `exponent(a)=2*u(a)-m` uses integers; `score` exact sum with integer powers. Minimal balance counts unmatched ideals with strict successor, charging argument gives an explicit cardinal-only eventual threshold. Residual ideal lifts exactly count free minima, proving `sum_delta_lower`; the nonchain extra uses an actual extra residual ideal. `UniqueMin` genuinely removes the unique minimal element, proves exact ideal/frequency bijections and score recurrence. The scalar gates transport full sums via monotonic finite geometric secants including negative integer exponents. The small chain cases are finite **scalar inequalities**, not an enumeration of bounded posets; `optimal_poset_q` is strong induction over arbitrary finite posets.
* `lowerSetFintype` gives real finiteness of the actual lower-set lattice, with reverse irreducible/ideal cardinal links. `StarFour` is exactly three minimal incomparable points and one top with every point below it; `SharpWitness` is its actual `LowerSet` lattice. Thus 9 ideals (all 8 subsets of minima and full set), upper counts 5,5,5,1, exactly the cited source witness. `starFour_score` establishes `3*q+q^(-7)` and `witness_base_iff` the **literal** original inequality on it, not a weaker abstract scalar obstruction. `duffus_sands_optimal_iff` proves the original all-lattice statement iff `4 ≤ 3√c + (√c)^(-7)`; `duffus_sands_optimal_root` gives exact threshold `q0²`; `star_base_exists_unique` from SharpScalar establishes unique real root greater than one of the polynomial, and `duffus_sands_sharp` quantifies all `c>1`. All these are universe-polymorphic, with no extra mathematical premise.

The independent ordinary mathematical audit also checked each minimal/predecessor count, r=1 removal recurrence, r≥4 Bernoulli, r=2/3 large d estimate, chain pattern and scalar gates at 5/4, exceptional three-minimum cases and exact polynomial criterion. An antichain gives equality trivially; for the lower witness `m=9` and score `3q+q^-7`. The published lower example is genuinely realized, and every admissible lattice is covered. No numerical approximations are used to establish the threshold.

## Exact staged/fresh closure

All 14 modules have matching current source SHA-256, matching staged and fresh `.olean` bytes, code 0, memory guard OK in both logs; all recorded declaration axiom lists use only `propext`, `Classical.choice`, `Quot.sound`. The two Mathlib source dependencies were rebuilt from the pinned official source (checksums below), not locally assumed. All 12 local declaration source modules scanned without `sorry`, `admit`, `native_decide`, or new `axiom` declarations. Replay used Lean `4.36.0` and `-DwarningAsError=true`, serialized from fresh local module objects over the pinned official dependency cache.

| Module | Exact source SHA-256 | Exact staged=fresh `.olean` SHA-256 |
|---|---|---|
| `Mathlib.Order.Irreducible` | `643a914ee646af7af08906cd4461e38c8b6b78f038711570ca3bc8170f2ff750` | `0124b72fa8627f8af82df30e58d1b04fdf236e29b20f6d4500803972f9c48a41` |
| `Mathlib.Order.Birkhoff` | `dfac51c907c1738f41edd998c5fbda8c3e913f9d146405f1cdcd1a195b11b4e1` | `bbee7239670a37247d214ac1ab81674e1a8c32d8420c4220efbfb8d2f5264030` |
| `DuffusSandsPoset` | `9e46658704e4f19a1057b957c337fe31b7105b732eca03627e36436bea79e1ed` | `6399eef4225a85f4757f131a15d0ac33468101193b5c4fd310bd68067d5ff615` |
| `DuffusSandsCharges` | `0447f82e52cb46e19115dc6fc6ec775d377a2ca985383dbab0933cb7762b201f` | `f578a2930a2a3a63d2ba6bd5d5b52e8d479b0fdb5e45ce16eedfb658a9793174` |
| `DuffusSandsLattice` | `329915932d9b0facf23fe6ab9d945dd0988182d8f3058e2269f31e9290035993` | `c16a1b1ee3cfa35489baa8be2444da25f9c45e3163020481849e493560d30368` |
| `DuffusSandsSharpScalar` | `a591b47e70b740d16fd497bd2a760fd9f40c11dd65a422f0002c2b328402a371` | `748e3ad99b6b202d85ebcfea6a42144e3ad4d010f72573ab9f0f92d90c79b4c3` |
| `DuffusSandsLift` | `72fd90529c9062b9eff2aab20f796254e671a60fc509b0fc675514839958d3ae` | `26a6fbcbd7329c77fef208ca76f85a5d5374992fe1e6a2546b3577d08bdad258` |
| `DuffusSandsChain` | `4155890ae18a6c7238f6e0340c4c30d20f47dee62d0d68e11da014919740c7d4` | `2235be2fd5e6430425a1c474bcea6107e74ffbc33016bb197692774bed8564ed` |
| `DuffusSandsScore` | `ccbe0d6be8ff0345c3fb31027ff839c086a361f85184734d6265a46b41b05973` | `3185530c34660fbcbe4fe2b6188de13771382cb6978e6332fb9aee694b3b9647` |
| `DuffusSandsSmallChains` | `10c6907c0e2fb1b51590a7a327a0ac67a47f59d3b3d8256848b7cfe8334c40c4` | `a7b233214ece8154ebe2717fdb927b4c9e35a9554a9fd101ce173e3bfcc78d65` |
| `DuffusSandsUniqueMin` | `32bb0961217a27d7c88234d0b090087e2e49e8d1768dbf130f6e7973e3ea0ac1` | `6e82bcfd9ea6ea5fc235282c618ccac140d3cb1f45f03a1cd913e081d350af11` |
| `DuffusSandsOptimal` | `940afee855a5c039b3c235b569ecb920bc519ec4b46fec2cca3478e785a44869` | `fab096b441038c231c3ece856d1363e0599bac2c0420095954dafd5d20f6aba5` |
| `DuffusSandsLatticeReverse` | `50f80aced442c082f071633f757259da3439e98507ef06586c4e3310c646b3f9` | `711a1b00789b0d136bf4757aa1bd71f7399f379560713a32f94ac1a2727fcb5e` |
| `DuffusSandsSharpLattice` | `416a22e3e1fbdf9aa3f23bcc58df3fa7974d849d129febcb7de850b3a2c645cf` | `19f61ff049c091701861774df3569156dbc7377ccbf23401acaf977d6cad3058` |

Fresh replay transcript SHA-256: `57bca4a1e625069221470beb3de8d9104d8466c81da108fd11e593d49f976e65`.
