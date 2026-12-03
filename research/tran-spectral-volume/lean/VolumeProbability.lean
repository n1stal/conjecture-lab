module
public import VolumeSimplex
@[expose] public section
open Finset MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2200000

def simplexGood{N:ℕ}(S:Finset (Option (Fin N)))(upper lower:ℝ):Set (Coords N):=
  {u|u∈simplex N∧(∀i∈S,bary i u≤ upper)∧lower≤ slack u}

theorem simplexGood_closed{N:ℕ}(S:Finset (Option (Fin N)))(upper lower:ℝ):
    IsClosed (simplexGood S upper lower):=by
  have e:simplexGood S upper lower=
      simplex N∩((⋂ i∈S,{u:Coords N|bary i u≤ upper})∩{u:Coords N|lower≤ slack u}):=by
    ext u;simp [simplexGood];tauto
  rw [e]
  refine (simplex_closed N).inter (IsClosed.inter ?_ ?_)
  · apply isClosed_iInter;intro i
    apply isClosed_iInter;intro h
    exact isClosed_le (bary_continuous i) continuous_const
  · exact isClosed_le continuous_const (by exact bary_continuous (N:=N) none)

theorem simplexGood_volume_lower{N:ℕ}(S:Finset (Option (Fin N))){upper lower:ℝ}
    (hu:0≤ upper)(hu1:upper<1)(hl:0≤ lower)(hl1:lower<1):
    (1-(S.card:ℝ)*(1-upper)^N-(1-(1-lower)^N))*simplexMass N
      ≤ volume.real (simplexGood S upper lower):=by
  let G:=simplexGood S upper lower
  let B:=simplex N \ simplexTail none lower
  let T:=fun j:Option (Fin N)=>simplexTail j upper
  let E: Set (Coords N):=⋃ j∈S,T j
  have C: simplex N⊆G∪B∪E:=by
    intro x hx
    by_cases hL:lower≤ slack x
    · by_cases hU:∀j∈S,bary j x≤ upper
      · exact Or.inl (Or.inl ⟨hx,hU,hL⟩)
      · push Not at hU
        obtain ⟨j,hj,hv⟩:=hU
        exact Or.inr (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,⟨hx,hv.le⟩⟩⟩)
    · exact Or.inl (Or.inr ⟨hx,fun h=>hL h.2⟩)
  have C':G∪B∪E⊆simplex N:=by
    intro x hx
    rcases hx with (hx|hx)|hx
    · exact hx.1
    · exact hx.1
    · obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hx
      obtain ⟨_,h⟩:=Set.mem_iUnion.mp hj
      exact h.1
  have top:volume (G∪B∪E)≠⊤:=measure_ne_top_of_subset C' (simplex_measure_ne_top N)
  have v: simplexMass N≤ volume.real G+volume.real B+volume.real E:=by
    calc
      _≤ volume.real (G∪B∪E):=measureReal_mono C top
      _≤ volume.real (G∪B)+volume.real E:=measureReal_union_le _ _
      _≤_:=add_le_add (measureReal_union_le G B) (le_refl _)
  have bvol:volume.real B=(1-(1-lower)^N)*simplexMass N:=by
    unfold B
    rw [measureReal_sdiff (show simplexTail (N:=N) none lower⊆simplex N from fun x hx=>hx.1) (simplexTail_measurable none lower)
      (simplex_measure_ne_top N),simplex_tail_volume none hl hl1]
    change simplexMass N-(1-lower)^N*simplexMass N=_
    ring
  have evol:volume.real E≤(S.card:ℝ)*(1-upper)^N*simplexMass N:=by
    unfold E
    refine (measureReal_biUnion_finset_le S T).trans_eq ?_
    simp_rw [T,simplex_tail_volume _ hu hu1]
    simp [mul_assoc]
  rw [bvol] at v
  change simplexMass N≤ volume.real (simplexGood S upper lower)+(1-(1-lower)^N)*simplexMass N+volume.real E at v
  nlinarith only [v,evol]

/-- A simple exact Bernoulli tail estimate; no asymptotic independence assumption. -/
theorem upper_tail_bound{D:ℕ}(hD:2≤ D){c:ℝ}(hc:0≤ c)(hcD:c<(D:ℝ)):
    (1-c/(D:ℝ))^(D-1)≤1/(1+c/2):=by
  let x:=c/(D:ℝ)
  have dp:0<(D:ℝ):=by exact_mod_cast (show 0<D by omega)
  have x0:0≤ x:=div_nonneg hc dp.le
  have x1:x<1:=(div_lt_one dp).2 hcD
  have r0:0≤1-x:=by linarith
  have bound:=one_add_mul_le_pow (a:=x) (by linarith: -2≤ x) (D-1)
  have scale:(1+c/2)≤1+((D-1:ℕ):ℝ)*x:=by
    have d2:(2:ℝ)≤ D:=by exact_mod_cast hD
    have DN:((D-1:ℕ):ℝ)=(D:ℝ)-1:=by rw [Nat.cast_sub (by omega)];norm_num
    have h:(D:ℝ)/2≤((D-1:ℕ):ℝ):=by rw [DN];linarith
    have eq:(D:ℝ)/2*x=c/2:=by dsimp [x];field_simp
    linarith only [mul_le_mul_of_nonneg_right h x0,eq]
  have z: (1-x)^(D-1)*(1+c/2)≤1:=by
    calc
      _≤(1-x)^(D-1)*(1+((D-1:ℕ):ℝ)*x):=mul_le_mul_of_nonneg_left scale (pow_nonneg r0 _)
      _≤(1-x)^(D-1)*(1+x)^(D-1):=mul_le_mul_of_nonneg_left bound (pow_nonneg r0 _)
      _=((1-x)*(1+x))^(D-1):=by rw [mul_pow]
      _≤1:=by
        conv_rhs=>rw [←one_pow (D-1)]
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [sq_nonneg x]
  exact (le_div_iff₀ (by positivity:0<1+c/2)).2 z

theorem lower_tail_bound(N:ℕ){t:ℝ}(ht:0≤ t)(ht1:t<1):
    1-(1-t)^N≤(N:ℝ)*t:=by
  have h:=one_add_mul_sub_le_pow (a:=1-t) (by linarith: -1≤1-t) N
  linarith

theorem good_fixed_cutoff_volume{D:ℕ}(hD:2≤ D)(S:Finset (Option (Fin (D-1))))
    {c K:ℝ}(hc:0≤ c)(hK:0≤ K)(hcD:c<(D:ℝ))(ht:K*c^2/(D:ℝ)^2<1):
    (1-(S.card:ℝ)/(1+c/2)-K*c^2/(D:ℝ))*simplexMass (D-1)≤
      volume.real (simplexGood S (c/(D:ℝ)) (K*c^2/(D:ℝ)^2)):=by
  have dpos:0<(D:ℝ):=by exact_mod_cast (show 0<D by omega)
  have t0:0≤ K*c^2/(D:ℝ)^2:=by positivity
  have base:=simplexGood_volume_lower S (div_nonneg hc dpos.le) ((div_lt_one dpos).2 hcD) t0 ht
  have ub:=upper_tail_bound hD hc hcD
  have lb:=lower_tail_bound (D-1) t0 ht
  have lb':1-(1-K*c^2/(D:ℝ)^2)^(D-1)≤ K*c^2/(D:ℝ):=by
    apply lb.trans
    have nle:((D-1:ℕ):ℝ)≤ D:=by exact_mod_cast (Nat.sub_le D 1)
    calc
      _≤(D:ℝ)*(K*c^2/(D:ℝ)^2):=mul_le_mul_of_nonneg_right nle t0
      _=_:=by field_simp
  refine (mul_le_mul_of_nonneg_right ?_ (simplexMass_pos _).le).trans base
  have nn:0≤(S.card:ℝ):=by positivity
  have hb:=mul_le_mul_of_nonneg_left ub nn
  rw [mul_one_div] at hb
  linarith

#print axioms simplexGood_volume_lower
#print axioms good_fixed_cutoff_volume
end
end AbsoluteVolume
