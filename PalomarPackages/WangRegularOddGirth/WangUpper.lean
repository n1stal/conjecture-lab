module
public import CycleNeighbors
public import WangCone
public import WangRayleigh
@[expose] public section
namespace WangRegular
open SimpleGraph Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G:SimpleGraph V) [DecidableRel G.Adj]

def complexCone {v:V} (p:G.Walk v v) (m:ℕ) (x:V):ℂ:=
  ∑ i:Fin (2*m+1),phase m i * (cone G m (cycleVertex G p i) x:ℂ)

theorem regular_cycle_bound {v:V} (p:G.Walk v v) {m d:ℕ}
    (hl:p.length=2*m+1) (hm:NoShortOddWalk G p.length) (hm2:2≤m)
    (hr:∀x:V,G.degree x=d)(hd:0<d)
    (hAB:B_g m<A_g m)
    (hphase:∀ (a : Fin (2*m+1) → ℝ), (∀ i, |a i| ≤ 1) →‖∑i,phase m i*(a i:ℂ)‖≤B_g m)
    (hfourier:∀ j : Fin (2*m+1),∑i,phase m i*(coneProfile m (cycDist i j):ℂ)
      =phase m j*(A_g m:ℂ)):
    regularRatio G d ≤ (B_g m/(A_g m-B_g m))^2/((2*m+1:ℕ):ℝ):=by
  classical
  let F:=complexCone G p m
  let A:=A_g m
  let B:=B_g m
  let g:=2*m+1
  have hB:0<B:=by
    dsimp [B,B_g]
    positivity
  have hA:0<A:=hB.trans hAB
  have hF:∀x y:V,G.Adj x y→‖F x+F y‖≤B:=by
    intro x y h
    have he:F x+F y=∑ i:Fin (2*m+1),phase m i*
      ((cone G m (cycleVertex G p i) x+cone G m (cycleVertex G p i) y:ℝ):ℂ):=by
      unfold F complexCone
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      push_cast
      ring
    rw [he]
    exact hphase _ (fun i=>cone_edge_bound G m (hl ▸ hm) (cycleVertex G p i) h)
  have hFc:∀i:Fin (2*m+1),‖F (cycleVertex G p i)‖=A:=by
    intro j
    unfold F complexCone
    simp only [cone_on_cycle G p hl hm]
    rw [hfourier j,norm_mul,phase_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,one_mul]
  let N:=cycleNeighborSet G p m
  have hN:∀x∈N,A-B≤‖F x‖:=by
    intro x hx
    obtain ⟨i,hi⟩:=(mem_filter.mp hx).2
    have ha:G.Adj (cycleVertex G p i) x:=(mem_filter.mp hi).2
    have hsum:=hF _ _ ha
    have htri:=norm_add_le (F (cycleVertex G p i)+F x) (-F x)
    rw [show F (cycleVertex G p i)+F x+-F x=F (cycleVertex G p i) by abel,
      norm_neg,hFc] at htri
    linarith
  have hcount:=cycle_neighbor_card G p hl hm hm2 hr
  have hcountR:(g:ℝ)*(d:ℝ)≤2*(N.card:ℝ):=by exact_mod_cast hcount
  have hnorm:(g:ℝ)*(d:ℝ)*(A-B)^2≤2*(∑x:V,‖F x‖^2):=by
    calc
      _≤2*(N.card:ℝ)*(A-B)^2:=mul_le_mul_of_nonneg_right hcountR (sq_nonneg _)
      _=2*∑x∈N,(A-B)^2:=by simp [mul_assoc]
      _≤2*(∑x∈N,‖F x‖^2):=by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro x hx
        exact pow_le_pow_left₀ (sub_nonneg.mpr hAB.le) (hN _ hx) _
      _≤2*(∑x:V,‖F x‖^2):=by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ N) (fun _ _ _=>sq_nonneg _)
  have henergy:(∑x:V,∑y:V,if G.Adj x y then ‖F x+F y‖^2 else 0)≤
      (Fintype.card V:ℝ)*(d:ℝ)*B^2:=by
    calc
      _≤∑x:V,∑y:V,if G.Adj x y then B^2 else 0:=by
        apply sum_le_sum
        intro x _
        apply sum_le_sum
        intro y _
        split_ifs with h
        · exact pow_le_pow_left₀ (norm_nonneg _) (hF _ _ h) _
        · exact le_rfl
      _=_:=by rw [row_term G d hr]; simp; ring
  have hR:=signless_rayleigh G d hr F
  have hg:0<(g:ℝ):=by dsimp [g]; positivity
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hn:0<(Fintype.card V:ℝ):=by exact_mod_cast Fintype.card_pos
  have hAB':0<A-B:=sub_pos.mpr hAB
  change ((d:ℝ)+graphMin G)/(Fintype.card V:ℝ)≤ (B/(A-B))^2/(g:ℝ)
  by_cases hp:0≤(d:ℝ)+graphMin G
  · have H:=mul_le_mul_of_nonneg_left hnorm hp
    have HH:((d:ℝ)+graphMin G)*((g:ℝ)*(d:ℝ)*(A-B)^2)≤
        (Fintype.card V:ℝ)*(d:ℝ)*B^2:=by
      calc
        _≤_:=H
        _≤_:=by nlinarith only [hR,henergy]
    have h' : ((d:ℝ)+graphMin G)*((g:ℝ)*(A-B)^2)≤(Fintype.card V:ℝ)*B^2:=by
      apply (mul_le_mul_iff_of_pos_right hdR).mp
      nlinarith only [HH]
    rw [div_pow,div_div]
    apply (div_le_div_iff₀ hn (mul_pos (by positivity : 0<(A-B)^2) hg)).mpr
    nlinarith only [h']
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hn.le) (by positivity)

#print axioms regular_cycle_bound
end
end WangRegular
