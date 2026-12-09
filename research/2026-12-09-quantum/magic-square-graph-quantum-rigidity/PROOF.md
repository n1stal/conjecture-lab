# Both 24-vertex magic-square graphs have no quantum symmetry

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Original question and prior scope

We answer the full question of Simon Schmidt (*Quantum automorphism groups of finite graphs*, 2020 dissertation, §8.2(v), printed p133, https://publikationen.sulb.uni-saarland.de/bitstream/20.500.11880/29520/1/Doktorarbeit.pdf#page=143): whether the pair of quantum-isomorphic graphs obtained as in Example 7.2.7 with K_{3,3} instead of K_{3,4} has quantum symmetry. Moritz Weber, *Quantum Permutation Matrices* (2023), p14 Problem 3.8 (Springer HTML lines379–382), DOI https://doi.org/10.1007/s11785-023-01335-x, explicitly repeats the K_{3,3} linear-constraint-system graph question alongside J(6,3) and Tutte 12-cage.

The original pair is precisely G(F) and G(F_0) in Atserias, Mančinska, Roberson, Šámal, Severini and Varvitsiotis, *Quantum and non-signalling graph isomorphisms*, JCTB 136 (2019), 289–328, arXiv:1611.09837, §6 Theorem 6.4 and Figs.1–2 (https://www.cs.upc.edu/~atserias/papers/quantumisomorphism/quantumisomorphisms.pdf, PDF pp29–30). Each has 24 vertices, partial solutions to the six magic-square constraints, and edges within a constraint among distinct assignments or between assignments inconsistent on a shared variable. Schmidt thesis Example 7.2.7 explicitly uses this adjacency, printed p128 onwards.

Roberson–Schmidt, *Solution group representations as quantum symmetries of graphs*, JLMS (2022), DOI https://doi.org/10.1112/jlms.12664, proves no quantum symmetry for the **colored** versions (arXiv:2111.12362v1 Cor6.9, pp27–28) and particular **gadget-decolored** larger graphs (arXiv Cor6.10; final published numbering shifted, final Cor6.11). This does not establish the result for the original uncolored 24-vertex pair. The later 2023 source still calls the latter open. The 2019 Musto–Reutter–Verdon Morita theory paper constructs group-based quantum isomorphisms and treats small-order vertex-transitive graphs, but its general statement is not a classification of the original pair's quantum automorphisms. The new proof below is direct and uses neither prior colored theorem nor a computation. Expanded exact phrase searches for the original K3,3 problem, both magic-square graphs, uncolored quantum automorphism group, and public registry-indexed Conjectures.io, Palomar, TrureTuring, LTS results yielded no exact prior settlement; arXiv:2612.01141v1 LAIF full HTML has no matches for "magic square" or "quantum symmetry". Priority provisional, not a claim of exhaustive global novelty.

## 1. Exact graphs

Let C=L disjoint union R be six contexts, L={L1,L2,L3}, R={R1,R2,R3}, with base adjacency c∼e iff c,e on different sides. Pick arbitrary signs s_c∈{±1}. The graph G_s has vertices (c,x), where x=(x_e) indexed by the three neighbors e of c, each x_e=±1 and ∏_{e∼c}x_e=s_c. Four vertices form each fiber V_c. Two distinct vertices (c,x),(d,y) are adjacent iff either c=d, or c∼d and x_d≠y_c. This is the exact original uncolored simple graph, under x_e=(-1)^{binary assignment}. All s_c=+1 gives G(F_0), exactly one s_c=-1 gives G(F); our result holds for every choice of signs, so particular ordering/side/odd vertex does not matter.

**Theorem.** Every magic unitary U=(u_xy) over any unital C*-algebra B commuting with the adjacency matrix A of G_s has pairwise commuting entries. Consequently Qut(G_s)=Aut(G_s), of order 1152, for both original graphs. No finite-dimensional representation or preservation of the fibers is assumed.

## 2. Recover the six fibers from the uncolored graph

Each vertex has 3 same-fiber and 6 cross-fiber neighbors. If x≠y belong to one fiber, their sign triples differ in exactly two positions and agree in the third. Their common neighbors are the two remaining vertices of their fiber and the two inconsistent assignments at the opposite context of the agreed coordinate, altogether 4. If two adjacent vertices lie in different fibers c,d, the fibers are on opposite sides. A common neighbor can only lie in V_c or V_d (an outside fiber cannot be on the opposite side of both). There are precisely two assignments in V_c inconsistent with the fixed V_d assignment, one already the given V_c vertex; the other is the unique common neighbor in V_c. Likewise exactly one in V_d. Thus a cross-fiber edge has 2 common neighbors.

In particular F_xy=1 iff x,y are in the same fiber is exactly the indicator x=y OR (A_xy=1 and (A²)_xy=4).

For any scalar matrix M commuting with U, the magic row-column orthogonality gives
  (M_{ii'}−M_{jj'})u_{ij}u_{i'j'}=0:
multiply (MU)_{i,j'}=(UM)_{i,j'} on the left by u_ij and right by u_i'j'. Apply to I,A,A². Then F_{ii'}≠F_{jj'} forces u_ij u_i'j'=0. Such pair-value preservation implies FU=UF by inserting column and row sums:
  (UF)_{i,j'}=Σ_{j:F_jj'=1}Σ_{i'} u_ij u_i'j'
             =Σ_{i':F_ii'=1}Σ_j u_ij u_i'j'=(FU)_{i,j'}.
Now for each x∈V_c,y∈V_d, (FU)_xy=(UF)_xy is
  Σ_{x'∈V_c}u_{x'y}=Σ_{y'∈V_d}u_{xy'}.
Equality for all x,y means both sums are a single projection p_cd independent of their choice. The 4×4 block U_cd is a partial magic unitary with every row and column summing to p_cd, and all its entries lie in p_cd B p_cd. The matrix P=(p_cd) is itself 6×6 magic, by same-row/column orthogonality and the full sums. No commutativity yet.

## 3. Actual adjacency in the Walsh basis

On each V_c, write 1_c for the indicator of the fiber and χ_ce(c,x)=x_e for each e∼c, extending both by zero outside V_c. The four functions 1_c and three χ_ce have norm²4 and are mutually orthogonal: every coordinate is balanced, and distinct coordinate product is s_c times the third, also balanced. The union over c, divided by 2, is an orthonormal real basis of C^{24}.

U preserves the span of the constants 1_c, acts there by P, and preserves the orthogonal span of the χ by the block row AND column sums. Define its real-basis coefficients on the latter
  w_ce,df = (1/4) Σ_{x∈V_c,y∈V_d} χ_ce(x)χ_df(y)u_xy,  e∼c,f∼d.
Every w is selfadjoint and in p_cd B p_cd. On the constant span A acts as 3I+2A_{K3,3}, so P commutes with base adjacency and, by the same magic argument as above, p_cd p_gh=0 if (c∼g) differs from (d∼h).

On the nonconstant span the exact adjacency action is
  A χ_ce = −χ_ce −2χ_ec.
Indeed inside V_c the complete graph gives minus the char. In V_e, summing the char of V_c across inconsistent assignments gives two copies of −x_c, while in every other neighboring fiber the constraint fixes another coordinate and the two χ_ce values cancel. All other entries vanish. Thus A restricted here is −I−2S, where S swaps the directed incidences (c,e),(e,c). Commutation AU=UA implies that the Walsh matrix W commutes with S:
  w_ce,df = w_ec,fd.                                      (1)
In particular each w lies simultaneously in the p_cd and p_ef corners. There is no hidden crossing of noncommuting factors.

## 4. Local 3×3 Walsh relations

For any fixed c,d define α_cd:C(V_d)→C(V_c,B) by α(f)(x)=Σ_{y∈V_d}f(y)u_xy. This is a *-homomorphism with unit p=p_cd, pointwise, by row orthogonality; its transpose-block counterpart α^T:C(V_c)→C(V_d,B) is likewise a *-homomorphism by column orthogonality. The constant coefficient of each transformed nontrivial char is zero because of the column/row sums, hence
  α(χ_df)=Σ_{e∼c}χ_ce w_ce,df,
  α^T(χ_ce)=Σ_{f∼d}χ_df w_ce,df.
Write w_if for the same local 3×3 matrix (i=e, f=f). For fixed f, squaring α(χ_df) gives constant p (each input char²=1), yielding Σ_i w_if²=p and for distinct i,j the coefficient along χ_iχ_j (nonzero char, unique unordered pair) gives w_if w_jf + w_jf w_if=0. Applying the same to transpose yields Σ_f w_if²=p and anticommutation of distinct entries in one row.

For i≠j and f≠h, use commuting χ_df,χ_dh and compare their images' products on the χ_iχ_j coefficient. Write
  A0=w_if w_jh, B0=w_jf w_ih, C0=w_ih w_jf, D0=w_jh w_if.
Then A0+B0=C0+D0. The transpose-block comparison of commuting χ_ce_i,χ_ce_j gives A0+C0=B0+D0. Over C, subtract to obtain B0=C0, then A0=D0. Thus different-row-and-column entries commute. Together with same-row/same-column anticommutation, **each square w_if² commutes with every entry of the same local block** (in either case a²b=ba²). No specialized classification of S_4^+ is invoked.

## 5. All base projections are central in the actual magic algebra

Fix c,d and g∼c. The local row-sum identity and (1) give
  p_cd=Σ_{h∼d}w_cg,dh²,
with each summand supported in the corner p_gh. For h∼d multiply on either side by p_gh (the other p_g,h' are row orthogonal). Thus
  p_cd p_gh = w_cg,dh² = p_gh p_cd.                       (2)
If h not adjacent to d, the same products are zero by base adjacency mismatch. Now an arbitrary local entry w_ce,df commutes with every p_gh with g∼c: it is supported by p_cd, so from (2)
  w p_gh = w p_cd p_gh = w w_cg,dh²
         = w_cg,dh² w = p_gh p_cd w = p_gh w
when h∼d, and both products are zero otherwise. The middle equality is the local square-commutation proved above.

If g is on the same side as c (including g=c), swap the incidences in w by (1), writing it as w_ec,fd. Its source context e is on the opposite side from c, so g∼e and the preceding argument applies to this swapped local block. We have therefore proved every w commutes with every p. Also each p is a sum of w² by the row identity, so all p commute with one another. Inverting the orthonormal Walsh transform recovers all original U blocks:
  u_xy = (1/4) [p_cd + Σ_{e∼c,f∼d} χ_ce(x)χ_df(y) w_ce,df]
for x∈V_c,y∈V_d. (The constant/nonconstant off-diagonal coefficients are zero.) Hence every p is central in the C*-algebra generated by U. This is stronger than just saying that the base action is classical, and is needed for the next step.

## 6. Each central component is the abelian homogeneous K3,3 algebra

Since P is a commuting magic unitary, the products p_σ=∏_{c∈C} p_{c,σ(c)} over all permutations σ are orthogonal central projections with sum 1: expand all row sums; any noninjective choice vanishes by column orthogonality. Base adjacency preservation kills every non-automorphism σ. Work in a nonzero central corner p_σ B p_σ of the algebra generated by U, with identity p_σ denoted 1. In that corner p_cd=δ_{d,σ(c)}1. Every Walsh coefficient is zero unless d=σ(c) and f=σ(e), by its two-corner support. Put X_ce=w_ce,σ(c)σ(e). By (1), X_ce=X_ec, so these are nine selfadjoint edge operators. The row square-sum gives X_ce²=1. At any context c, α now sends each target char χ_σ(c),σ(e) to χ_ce X_ce. Its local multiplicativity and commutativity of input char functions force all three incident operators to commute and
  ∏_{e∼c} X_ce = s_c s_{σ(c)} 1.
For commutation, compare any two image products and cancel their scalar sign functions; for the triple product use ∏ χ_ce=s_c, ∏ target chars=s_{σ(c)}.

The right-hand signs t_c=s_c s_σ(c) have total product +1 independent of s and σ. There are classical edge signs a_ce=a_ec∈{±1} with ∏_{e∼c}a_ce=t_c: choose a spanning tree of the connected base graph, put +1 on non-tree edges, and solve sequentially at leaves, with the root equation following from total parity. Rephase Y_ce=a_ce X_ce. All Y are selfadjoint involutions and every local incident triple commutes with product +1.

Label Y_{L_i,R_j} as Y_ij, with a=Y_11, b=Y_12, c0=Y_21, d=Y_22. The row and column product equations give
  Y_13=ab, Y_23=c0d, Y_31=ac0, Y_32=bd,
  Y_33=(ac0)(bd)=(ab)(c0d).
Multiply ac0bd=abc0d on the left by a and right by d to obtain c0b=bc0. Already a commutes b,c0 and d commutes b,c0 by the row/column relations. Column 3 also gives (ab)(c0d)=(c0d)(ab); with those established commutations this is bc0 ad=bc0 da, hence ad=da. The four generators now pairwise commute, and every Y_ij is their product. The X commute too, and the inverse Walsh formula makes every original u_xy commute in this corner. All corners are orthogonal central and sum to 1, so the original generators commute globally. This proves the theorem in every unital C*-algebra, with no finite-dimensional or type-preserving assumption.

## 7. Exact ordinary group and context

A classical automorphism necessarily permutes the recovered fibers by σ∈Aut(K3,3), and the corner proof (specialized to scalar 0/1 U) shows it is precisely a sign assignment on nine edges subject to the six prescribed vertex products s_c s_σ(c). Conversely every such choice acts by (c,x)↦(σ(c),y) with y_{σ(e)}=a_ce x_e. This is a bijection preserving the actual adjacency, since two assignments in a fiber remain distinct and the two endpoint signs of a shared edge are multiplied by the same a_ce. For each σ there are exactly 2^(9−6+1)=16 choices: freely choose the four off-tree signs, then uniquely solve five tree-leaf signs, with automatic root equation. The base group has 2(3!)²=72 elements. Therefore both actual ordinary groups have order 72×16=1152; no assertion of abstract group isomorphism between them is needed. Classically commutative magic algebra is the function algebra on the ordinary automorphism group: every joint permutation character corresponds to a genuine automorphism, all genuine automorphisms evaluate the universal algebra, and the coproduct is ordinary composition.

The graphs remain the genuine original non-isomorphic but quantum-isomorphic pair, a 2019 theorem we do not reprove here. This is an unconditional analysis of their original uncolored 24-vertex adjacency, not an inference from colored graphs or the known larger gadget-decolored examples. The whole proof is elementary finite algebra and graph combinatorics, with no numerical or software-dependent step. Source-only formalization not yet supplied, no Lean compilation/verification claimed.

Related primary work: Musto–Reutter–Verdon arXiv:1801.09705 §5.2 Theorem5.14 and intro explicitly identify the 24-vertex pair and construct its quantum isomorphism via (Z2)^4 symmetry, not the full quantum automorphism algebra; their result supplies no uncolored rigidity. Classical subgroup order16 matches our full group kernel. This is not a duplicate.
