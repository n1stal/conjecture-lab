# Miyazaki–Pohoata–Zheng Conjecture 6.1

Source arXiv:2512.19600v1, Section 6, printed p19 / PDF 0-index p18.
Conj6.1 asks superexponential |S_n(-1)|; S_n(q) actual values of chromatic polynomials on all n-vertex graphs. We intend stronger fixed negative integer q=-d (d≥1) and e^{Ω(n log n)}.

Construction: clique K_k on a common core, t disjoint pairs, each pair edge and each endpoint has arbitrary prescribed core neighbors A_i,B_i, with no other edges among these 2t vertices. Add w isolated vertices for exact n=k+2t+w. Proper q-colorings of core are injections, q(q−1)...(q−k+1). Condition on one injection. For pair i the count is (q−|A|)(q−|B|)−(q−|A∪B|): independently choose colors avoiding forbidden images of A,B, remove equal color assignments avoiding their union. Pair choices are independent and isolated colors arbitrary. This exact polynomial works at q≥k, and below k vanishes as does coloring count. At x=-d with d positive integer, base factor is nonzero and the positive pair factor is (d+a)(d+b)+(d+u), with a=|A|, b=|B|, u=|A∪B|. For r≥d+2, k=r², a=r, b∈[r,k−r], u=b+j (0≤j≤r), these realize every (r+d+1)(b+d)+j. Choose A initial interval of size r; B has overlap r−j and b−r+j elements outside A (fits k).

Hence any prime p≤r³ with p≥(r+d+1)(r+d) and p%(r+d+1)≤r is realizable: let b=p.div(r+d+1)−d, j=p%..., b≤k−r follows because (r+d+1)*(k−r)≥r³ for r≥2,d≥1. The number of excluded primes below r³ is ≤(d+5)*r²: at most (r+d+1)(r+d)≤4r² below threshold and at most d*(k+1) in omitted residues. Constants can inflate.

Elementary prime bound via n=(r³)/2 (r even): 2^n≤centralBinom n; each prime power in its factorization ≤2n by Mathlib Nat.pow_factorization_choose_le, support primes≤2n; so 2^n≤(r³)^π(r³). Choose r=4^s=2^(2s), then r³=2^(6s) and n≤6s π(r³). For sufficiently large s (depending on d), this gives at least k*2^s realizable primes: it suffices r/(12s)≥2^s+d+5, easily since r=2^(2s). Can use simple explicit inductive inequality 2^s≥some multiple of (s+d+constant).

Select distinct primes indexed by Fin k × Fin(2^s). For each f:Fin k→Fin(2^s) build graph with t=k pairs realizing primes p_{i,f(i)}. By unique factorization products distinguish all f, even after multiplying fixed common core factor and isolate factor. Thus spectrum cardinal ≥(2^s)^k. For every large n choose largest s with 3*16^s≤n; pad n−3k isolates. Then n<48k and n<48*16^s, so s=Ω(log n), and |S_n(-d)|≥2^(s*k)=e^{Ω(n log n)}. In particular for each natural A choose s large enough with 2^s≥A^48; then A^n≤(2^s)^k. Can state both quantitative lower and literal superexponential.

Exact source prior gate: arXiv original and author site still this 2025 preprint, broad exact title/Conj6.1/acyclic orientation spectrum search no prior proof, MathDB open. Source itself proves only exponential growth even planar graphs. Related C6.2 spanning-tree spectrum distinct, not claimed.

Lean modules planned:
- SpectrumModel actual proper coloring and IsChromatic, uniqueness and finite spectrum subtype; graph relabel/padding exact.
- PairCount fixed injection core pair counting.
- GadgetGraph actual graph and color equiv, exact polynomial and negative Eval.
- RealizeFactor actual intervals A,B.
- PrimeCount pure centralBinom bound and prime exclusions.
- SpectrumInject product of distinct prime pool and cardinal lower.
- Growth final all large n and optional quantitative.
