/- Actual pair-pool geometry. -/
module
public import CoreLineBudget

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

lemma pairLayer_subset {c d : ℕ} (Q : Finset (Finset ℕ)) : pairLayer c d Q⊆Q := by
  classical
  exact Finset.filter_subset _ _

lemma linkPair_step {n c : ℕ} (hc : c∈Icc 1 n) {Q : Finset ℕ} (hQ : Q∈linkPairs n c) :
    ∃ d∈Icc 1 n,PairStep c d Q := by
  classical
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hQ
  obtain ⟨x,y,hne,rfl⟩ := Finset.card_eq_two.mp hcard
  have hx := Finset.mem_erase.mp (hsub (by simp : x∈({x,y}:Finset ℕ)))
  have hy := Finset.mem_erase.mp (hsub (by simp : y∈({x,y}:Finset ℕ)))
  let d := Int.gcd ((x:ℤ)-c) ((y:ℤ)-c)
  have hxpos : 0 < ((x:ℤ)-c).natAbs := by
    apply Int.natAbs_pos.mpr
    omega
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ hxpos
  have hxn : ((x:ℤ)-c).natAbs≤n := by
    have h1 := Finset.mem_Icc.mp hx.2
    have h2 := Finset.mem_Icc.mp hc
    omega
  have hdn : d≤n := (Nat.le_of_dvd hxpos (Nat.gcd_dvd_left _ _)).trans hxn
  refine ⟨d,Finset.mem_Icc.mpr ⟨hd,hdn⟩,?_⟩
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact ⟨x,y,hlt,rfl,rfl⟩
  · exact ⟨y,x,hgt,by rw [Finset.pair_comm],Nat.gcd_comm _ _⟩

lemma pairLayers_union {n c : ℕ} (hc : c∈Icc 1 n) {Q : Finset (Finset ℕ)}
    (hQ : Q⊆linkPairs n c) : (Icc 1 n).biUnion (fun d=>pairLayer c d Q)=Q := by
  classical
  apply Finset.Subset.antisymm
  · intro P hP
    obtain ⟨d,hd,hPd⟩ := Finset.mem_biUnion.mp hP
    exact (Finset.mem_filter.mp hPd).1
  · intro P hP
    obtain ⟨d,hd,hstep⟩ := linkPair_step hc (hQ hP)
    exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨hP,hstep⟩⟩

lemma pairLayers_card {n c : ℕ} (hc : c∈Icc 1 n) {Q : Finset (Finset ℕ)}
    (hQ : Q⊆linkPairs n c) :
    Q.card=∑ d∈Icc 1 n,(pairLayer c d Q).card := by
  calc
    Q.card = ((Icc 1 n).biUnion (fun d=>pairLayer c d Q)).card :=
      congrArg Finset.card (pairLayers_union hc hQ).symm
    _ = _ := Finset.card_biUnion (fun d hd e he hne=>layers_disjoint hne _ _)

namespace APModels
variable {n c : ℕ} {F : Finset (Finset ℕ)} (M : APModels n c F)

lemma linePair_step {d : ℕ} {Q : Finset ℕ} (hQ : Q∈M.linePairs d) : PairStep c d Q := by
  obtain ⟨S,hS,q,hq,hmatch⟩ := M.linePair_spec hQ
  exact ⟨q.1,q.2,hmatch.2.2.1,hq,hmatch.2.2.2.2.2.1⟩

lemma lineUnion_card {Q : Finset (Finset ℕ)} (hc : c∈Icc 1 n) (hQ : Q⊆linkPairs n c) :
    (M.totalPairs∪Q).card =
      ∑ d∈Icc 1 n,(M.linePairs d∪pairLayer c d Q).card := by
  classical
  have heq : M.totalPairs∪Q=(Icc 1 n).biUnion
      (fun d=>M.linePairs d∪pairLayer c d Q) := by
    conv_lhs => rw [←pairLayers_union hc hQ]
    unfold totalPairs
    ext P
    simp only [Finset.mem_union,Finset.mem_biUnion]
    constructor
    · rintro (⟨d,hd,hP⟩|⟨d,hd,hP⟩)
      · exact ⟨d,hd,Or.inl hP⟩
      · exact ⟨d,hd,Or.inr hP⟩
    · rintro ⟨d,hd,hP|hP⟩
      · exact Or.inl ⟨d,hd,hP⟩
      · exact Or.inr ⟨d,hd,hP⟩
  rw [heq]
  apply Finset.card_biUnion
  intro d hd e he hne
  change Disjoint (M.linePairs d∪pairLayer c d Q) (M.linePairs e∪pairLayer c e Q)
  rw [Finset.disjoint_left]
  intro P hPd hPe
  have hstep (k : ℕ) (hP : P∈M.linePairs k∪pairLayer c k Q) : PairStep c k P := by
    rcases Finset.mem_union.mp hP with hP|hP
    · exact M.linePair_step hP
    · exact (Finset.mem_filter.mp hP).2
  exact hne (PairStep_unique (hstep d hPd) (hstep e hPe))

lemma lineMembers_rect (d : ℕ) :
    (M.lineMembers d).card≤(M.leftMax d+1)*(M.rightMax d+1) := by
  rw [←M.cells_card d]
  have hi : (M.cells d).card≤((Icc 0 (M.leftMax d)).product (Icc 0 (M.rightMax d))).card := by
    apply Finset.card_le_card_of_injOn (fun p : ProgressionCell=>p.val)
    · intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,(M.cell_bounds d p hp).1⟩,
        Finset.mem_Icc.mpr ⟨by omega,(M.cell_bounds d p hp).2⟩⟩
    · intro p hp q hq heq
      exact Subtype.ext heq
  simpa [Nat.card_Icc] using hi

lemma linePair_positive_extent {d u v : ℕ} (hQ : ({u,v}:Finset ℕ)∈M.linePairs d)
    (huv : u<v) : (v:ℤ)≤c+d*(M.rightMax d) := by
  obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hQ
  obtain ⟨S,hSd,hpair⟩ := M.pool_witness hq
  have hm : IsCenteredModel c d (M.cell S) S.val := by simpa only [hSd] using M.model S
  have hlift := liftPair_spec (hSd ▸ M.step_pos S) hm hpair
  have hsort := sorted_pair_finset_injective hlift.2.2.1 huv heq
  have hsecond := congrArg Prod.snd hsort
  have he := (centered_point_mem hm (primitive_pair_coordinates hpair).2).2
  change (((liftPair c d q).2):ℤ) = _ at he
  rw [show (liftPair c d q).2=v from hsecond] at he
  have hqR := hpair.2.2.1
  have hp := (M.cell_bounds d (M.cell S) (M.mem_cells_iff.mpr ⟨S,hSd,rfl⟩)).2
  have hpR : ((M.cell S).val.2:ℤ)≤M.rightMax d := by exact_mod_cast hp
  have hd : (0:ℤ)≤d := by positivity
  have hm := mul_le_mul_of_nonneg_left (hqR.trans hpR) hd
  omega

/-- Positive axis pairs really do embed in the line's natural primitive pool. -/
noncomputable def positiveAxisLift (d : ℕ) : Finset (Finset ℕ) :=
  (axisPairs (M.rightMax d)).image (fun q=>({c+d*q.1,c+d*q.2}:Finset ℕ))

lemma positiveAxisLift_card {d : ℕ} (hd : 0<d) :
    (M.positiveAxisLift d).card=(axisPairs (M.rightMax d)).card := by
  classical
  unfold positiveAxisLift
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  have hp' := mem_axisPairs.mp hp
  have hq' := mem_axisPairs.mp hq
  have h1 : c+d*p.1<c+d*p.2 := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hp'.2.1 hd) c
  have h2 : c+d*q.1<c+d*q.2 := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hq'.2.1 hd) c
  have hs := sorted_pair_finset_injective h1 h2 heq
  have hfst := congrArg Prod.fst hs
  have hsnd := congrArg Prod.snd hs
  apply Prod.ext
  · exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hfst)
  · exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hsnd)

lemma positiveAxisLift_subset {d : ℕ} (hne : (M.cells d).Nonempty) :
    M.positiveAxisLift d⊆M.linePairs d := by
  classical
  intro Q hQ
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨p,hp,hmax⟩ := M.cell_attains_right hne
  have hq' : q∈axisPairs p.val.2 := by simpa only [hmax] using hq
  have hprim := primitiveBadPair_positive hq'
  have hpool : ((q.1:ℤ),(q.2:ℤ))∈M.pool d :=
    (primitivePool_mem_iff (M.cell_bounds d)).mpr ⟨p,hp,hprim⟩
  apply Finset.mem_image.mpr
  refine ⟨((q.1:ℤ),(q.2:ℤ)),hpool,?_⟩
  simp only [liftPair,←Nat.cast_mul,←Nat.cast_add,Int.toNat_natCast]

lemma positiveAxisLift_lower {d : ℕ} (hd : 0<d) :
    (37/144:ℝ)*(M.rightMax d:ℝ)^2-2≤(M.positiveAxisLift d).card := by
  rw [M.positiveAxisLift_card hd]
  have h := summatoryTotient_lower (M.rightMax d)
  have h' := axisPairs_card_add_two_ge (M.rightMax d)
  have hR : (summatoryTotient (M.rightMax d):ℝ)≤(axisPairs (M.rightMax d)).card+2 :=
    by exact_mod_cast h'
  linarith only [h,hR]

/-- An actual positive primitive pair colliding with a missing pair has both
    grid endpoints strictly in the two exterior positive tails. -/
lemma positiveAxis_collision {d a b : ℕ} {J : Finset (Finset ℕ)}
    (hca : c<a) (hab : a≤b) (hbn : b≤n) (hdpos : 0<d)
    (hsub : ∀ S∈F,S⊆Icc 1 n) (hcore : ∀ T∈J,Icc a b⊆T) :
    ((M.positiveAxisLift d∩missingPairs n c J).card:ℝ) ≤
      (((a-c-1:ℕ):ℝ)/(d:ℝ)+((n-b:ℕ):ℝ)/(d:ℝ)+2)^2/2 := by
  classical
  let U := (Icc (c+1) (a-1)).filter (fun x=>Nat.ModEq d c x)
  let V := (Icc (b+1) n).filter (fun x=>Nat.ModEq d c x)
  let W := U∪V
  have hmaps : M.positiveAxisLift d∩missingPairs n c J⊆W.powersetCard 2 := by
    intro Q hQ
    obtain ⟨haxis,hmissing⟩ := Finset.mem_inter.mp hQ
    have hnot := missingPairs_outside_core hcore hmissing
    have hQpair := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmissing).1
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp haxis
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,hQpair.2⟩
    intro x hx
    have hxn := Finset.mem_Icc.mp (Finset.mem_erase.mp (hQpair.1 hx)).2
    have hxc : c<x := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      have hp' := mem_axisPairs.mp hp
      rcases hx with rfl|rfl
      · exact Nat.lt_add_of_pos_right (Nat.mul_pos hdpos hp'.1)
      · exact Nat.lt_add_of_pos_right (Nat.mul_pos hdpos (by omega))
    have hmod : Nat.ModEq d c x := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [Nat.ModEq,Nat.add_mod]
    have hno : x∉Icc a b := fun hh=>Finset.disjoint_left.mp hnot
      (by exact hx) hh
    have hcases : x<a ∨ b<x := by simpa only [Finset.mem_Icc,not_and_or,not_le] using hno
    rcases hcases with hl|hr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hmod⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hxn.2⟩,hmod⟩)
  have hU := residue_interval_card_le (Finset.filter_subset _ _ : U⊆Icc (c+1) (a-1))
    (fun x hx=>(Finset.mem_filter.mp hx).2)
  have hV := residue_interval_card_le (Finset.filter_subset _ _ : V⊆Icc (b+1) n)
    (fun x hx=>(Finset.mem_filter.mp hx).2)
  have hU' : (U.card:ℝ)≤((a-c-1:ℕ):ℝ)/(d:ℝ)+1 := by
    have he : a-1-(c+1)≤a-c-1 := by omega
    have hdiv : (((a-1-(c+1))/d:ℕ):ℝ)≤((a-c-1:ℕ):ℝ)/(d:ℝ) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
      exact_mod_cast (Nat.div_mul_le_self (a-1-(c+1)) d).trans he
    have hUr : (U.card:ℝ)≤(((a-1-(c+1))/d:ℕ):ℝ)+1 := by exact_mod_cast hU
    linarith
  have hV' : (V.card:ℝ)≤((n-b:ℕ):ℝ)/(d:ℝ)+1 := by
    have he : n-(b+1)≤n-b := by omega
    have hdiv : (((n-(b+1))/d:ℕ):ℝ)≤((n-b:ℕ):ℝ)/(d:ℝ) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
      exact_mod_cast (Nat.div_mul_le_self (n-(b+1)) d).trans he
    have hVr : (V.card:ℝ)≤(((n-(b+1))/d:ℕ):ℝ)+1 := by exact_mod_cast hV
    linarith
  have hW : (W.card:ℝ)≤((a-c-1:ℕ):ℝ)/(d:ℝ)+((n-b:ℕ):ℝ)/(d:ℝ)+2 := by
    have hcur : (W.card:ℝ)≤(U.card:ℝ)+V.card := by exact_mod_cast Finset.card_union_le U V
    linarith
  have hWsq := (sq_le_sq₀ (Nat.cast_nonneg W.card) (by positivity)).mpr hW
  have hh : ((M.positiveAxisLift d∩missingPairs n c J).card:ℝ)≤(W.powersetCard 2).card := by
    exact_mod_cast Finset.card_le_card hmaps
  rw [Finset.card_powersetCard,Nat.cast_choose_two] at hh
  nlinarith only [hh,hWsq,Nat.cast_nonneg (α:=ℝ) W.card]

end APModels

end Erdos272Eventual
