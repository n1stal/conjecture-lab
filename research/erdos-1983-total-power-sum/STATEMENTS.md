# Actual theorem crosswalk

Original [P. Erdős, *Problems and results on polynomials and interpolation*, Colloquia Mathematica Societatis János Bolyai 35 (1983), pp.485–495, printed p.489, §3](https://www.renyi.hu/~p_erdos/1983-24.pdf#page=5). Both printed questions are about the sum of the first n power-sum moduli, not their maximum. The printed minima are interpreted as real infima because the strict-radius domains need not be compact.

Literal model [PowerSumBase.lean](source/PowerSumBase.lean): z:Fin n→ℂ, actual `powerSum z k = ∑ i,z_i^k` and `powerTotal z = ∑_{k=1}^n |powerSum z k|`. `Inside`/`Outside` are strict other-entry domains after marking one entry equal to 1. [PowerSumFinal.lean](source/PowerSumFinal.lean) defines original-phase `InsideUnit`/`OutsideUnit` with an actual unit-modulus marked entry (equivalent by permutation to the first entry), and genuine `sInf` over their real total values. All multiplicities and padded zero interior entries are actual tuple entries.

Nine exact terminal declarations in [PowerSumFinal.lean](source/PowerSumFinal.lean):
- `Erdos1983PowerSum.universal_total_bound`: for every actual complex tuple with some |z_i|=1, n+1≤S exp(2S), irrespective of the other moduli.
- `Erdos1983PowerSum.sharp_universal_lower`: for each ε>0 and all large n, every such tuple has S≥(½−ε)log n.
- `Erdos1983PowerSum.sharp_interior_upper`: for each ε>0 and every sufficiently large n, an actual strict interior tuple has S≤(½+ε)log n.
- `Erdos1983PowerSum.exterior_total_lower`: every tuple with all |z_i|≥1 satisfies S≥n/2.
- `Erdos1983PowerSum.exterior_total_upper_approx`: for every positive n and ε>0 a strict exterior tuple has S<n+ε.
- `Erdos1983PowerSum.interior_inf_epsilon`: the actual interior infimum is between (½−ε)log n and (½+ε)log n eventually for every ε>0.
- `Erdos1983PowerSum.interior_inf_ratio`: actual `Tendsto` of f(n)/log n to 1/2.
- `Erdos1983PowerSum.interior_inf_diverges`: actual `Tendsto` of f(n) to infinity, first original question.
- `Erdos1983PowerSum.exterior_inf_bounds`: for every positive n, n/2≤F(n)≤n, second original question in its strongest linear-order form.

The stronger second-order and exact additive constant in the interior infimum, and the corresponding unrestricted infimum expansion, are independently audited mathematics only. The exterior exact multiplicative constant remains open. No new claim on the maximum-power-sum question or Turán's prior work.
