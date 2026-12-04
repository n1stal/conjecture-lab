module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Finite rational affine constraints with nonnegative normalized
coordinates. Every real feasible vector is an *exact finite* convex
combination of rational feasible vectors. The proof is support induction,
not a limiting approximation or an invocation of unproved polytope
rationality. -/
namespace RationalConvex
open scoped BigOperators Matrix
open Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 800000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def posSupport (x : I → ℝ) : Finset I := univ.filter (fun i => 0 < x i)

def Mixture (M : Matrix J I ℚ) (b : J → ℚ) (x : I → ℝ) : Prop :=
  ∃ N : ℕ, ∃ w : Fin N → ℝ, ∃ q : Fin N → I → ℚ,
    (∀ k,0≤w k) ∧ (∑ k,w k=1) ∧
    (∀ k i,0≤q k i) ∧ (∀ k,∑ i,q k i=1) ∧
    (∀ k j,∑ i,M j i*q k i=b j) ∧
    (∀ i,x i=∑ k,w k*(q k i:ℝ))

/-- Append a normalization row and literal zero-coordinate constraints.
If the rational linear system has trivial kernel, its rational left
inverse makes the real solution rational. Otherwise a nonzero rational
kernel direction preserves both normalization and all current zeros. -/
theorem rational_or_direction (M : Matrix J I ℚ) (b : J → ℚ)
    (x : I → ℝ) (hn : ∑ i,x i=1)
    (hm : ∀ j,∑ i,(M j i:ℝ)*x i=(b j:ℝ)) :
    (∃ q : I → ℚ, ∀ i,(q i:ℝ)=x i) ∨
    (∃ v : I → ℝ, v≠0 ∧ (∑ i,v i)=0 ∧
      (∀ j,∑ i,(M j i:ℝ)*v i=0) ∧
      (∀ i,x i=0 → v i=0)) := by
  classical
  let Row := Option J ⊕ I
  let A : Matrix Row I ℚ := fun r i =>
    match r with
    | .inl none => 1
    | .inl (some j) => M j i
    | .inr k => if x k=0 ∧ i=k then 1 else 0
  let B : Row → ℚ := fun r =>
    match r with
    | .inl none => 1
    | .inl (some j) => b j
    | .inr _ => 0
  let C : ℚ →+* ℝ := Rat.castHom ℝ
  have hAx : A.map C *ᵥ x = (fun r => (B r:ℝ)) := by
    funext r
    change (∑ i,(A r i:ℝ)*x i)=(B r:ℝ)
    cases r with
    | inl r =>
      cases r with
      | none => simpa [A,B] using hn
      | some j => simpa [A,B] using hm j
    | inr k =>
      by_cases hk : x k=0
      · change (∑ i,(A (.inr k) i:ℝ)*x i)=((0:ℚ):ℝ)
        rw [Rat.cast_zero,Finset.sum_eq_single k]
        · simp [A,hk]
        · intro i hi hne
          simp [A,hk,hne]
        · simp
      · simp [A,B,hk]
  let f : (I → ℚ) →ₗ[ℚ] (Row → ℚ) := Matrix.toLin' A
  by_cases hker : LinearMap.ker f=⊥
  · left
    obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hker
    let L : Matrix I Row ℚ := LinearMap.toMatrix' g
    have hLA : L*A=1 := by
      have h := congrArg (fun u : (I→ℚ) →ₗ[ℚ] (I→ℚ) => LinearMap.toMatrix' u) hg
      simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,L,f,
        LinearMap.toMatrix'_toLin'] using h
    have hLAR : L.map C * A.map C = (1:Matrix I I ℝ) := by
      rw [← Matrix.map_mul (f:=C),hLA]
      exact Matrix.map_one C (map_zero C) (map_one C)
    let q : I → ℚ := L *ᵥ B
    refine ⟨q,?_⟩
    have hq : (fun i => (q i:ℝ)) = L.map C *ᵥ (fun r => (B r:ℝ)) := by
      funext i
      exact RingHom.map_mulVec C L B i
    rw [←hAx,Matrix.mulVec_mulVec,hLAR,Matrix.one_mulVec] at hq
    exact congrFun hq
  · right
    obtain ⟨u,hu,hu0⟩ := (Submodule.ne_bot_iff (LinearMap.ker f)).mp hker
    have huA : A *ᵥ u=0 := by
      exact LinearMap.mem_ker.mp hu
    have huRows : ∀ r : Row, ∑ i,A r i*u i=0 := by
      intro r
      exact congrFun huA r
    let v : I → ℝ := fun i => (u i:ℝ)
    have hv0 : v≠0 := by
      intro h
      apply hu0
      funext i
      have hi : (u i:ℝ)=0 := congrFun h i
      exact_mod_cast hi
    have huSum : ∑ i,u i=0 := by
      simpa only [A,one_mul] using huRows (.inl none)
    have hvSum : ∑ i,v i=0 := by
      dsimp [v]
      exact_mod_cast huSum
    have hvEq : ∀ j,∑ i,(M j i:ℝ)*v i=0 := by
      intro j
      have hh : ∑ i,M j i*u i=0 := by
        simpa only [A] using huRows (.inl (some j))
      dsimp [v]
      exact_mod_cast hh
    have hvZero : ∀ i,x i=0→v i=0 := by
      intro i hi
      have hh : u i=0 := by
        simpa [A,hi,ite_mul] using huRows (.inr i)
      dsimp [v]
      exact_mod_cast hh
    exact ⟨v,hv0,hvSum,hvEq,hvZero⟩

/-- A nonzero real direction of sum zero has both signs. -/
theorem direction_both_signs (v : I → ℝ) (hv : v≠0) (hs : ∑ i,v i=0) :
    (∃ i,0<v i) ∧ (∃ i,v i<0) := by
  classical
  constructor
  · by_contra hn
    have hneg : ∀ i,0≤ -v i := fun i => neg_nonneg.mpr
      (le_of_not_gt (fun hi => hn ⟨i,hi⟩))
    have hsum : ∑ i,-v i=0 := by rw [Finset.sum_neg_distrib,hs,neg_zero]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (s:=univ) (fun i _ => hneg i)).mp hsum
    apply hv
    funext i
    exact neg_eq_zero.mp (hzero i (mem_univ _))
  · by_contra hn
    have hpos : ∀ i,0≤v i := fun i => le_of_not_gt (fun hi => hn ⟨i,hi⟩)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (s:=univ) (fun i _ => hpos i)).mp hs
    apply hv
    funext i
    exact hzero i (mem_univ _)

/-- Move in a direction until a first positive coordinate becomes zero.
Finite minima are attained; no topology or optimization theorem is used. -/
theorem boundary_step (x v : I → ℝ) (hx : ∀ i,0≤x i)
    (hz : ∀ i,x i=0→v i=0) (hneg : ∃ i,v i<0) :
    ∃ a : ℝ, 0<a ∧ (∀ i,0≤x i+a*v i) ∧
      (∃ i,0<x i ∧ x i+a*v i=0) := by
  classical
  let S : Finset I := univ.filter (fun i=>v i<0)
  let R : Finset ℝ := S.image (fun i=>x i/(-v i))
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩:=hneg
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hR : R.Nonempty := hS.image _
  let a := R.min' hR
  have haMem : a∈R := R.min'_mem hR
  have hiPos (i : I) (hi : v i<0) : 0<x i :=
    lt_of_le_of_ne (hx i) (fun h => (ne_of_lt hi) (hz i h.symm))
  have ha : 0<a := by
    obtain ⟨i,hi,he⟩ := mem_image.mp haMem
    have hh : v i<0 := (mem_filter.mp hi).2
    rw [←he]
    exact div_pos (hiPos i hh) (neg_pos.mpr hh)
  refine ⟨a,ha,?_,?_⟩
  · intro i
    by_cases hi : v i<0
    · have hRmem : x i/(-v i)∈R := mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
      have hmin : a≤x i/(-v i) := Finset.min'_le R _ hRmem
      have hmul := (le_div_iff₀ (neg_pos.mpr hi)).mp hmin
      rw [mul_neg] at hmul
      linarith only [hmul]
    · exact add_nonneg (hx i) (mul_nonneg ha.le (le_of_not_gt hi))
  · obtain ⟨i,hi,he⟩ := mem_image.mp haMem
    have hh : v i<0 := (mem_filter.mp hi).2
    refine ⟨i,hiPos i hh,?_⟩
    have hm : a*(-v i)=x i := by
      rw [←he]
      exact div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hh))
    rw [mul_neg] at hm
    linarith only [hm]

/-- The original affine constraints hold along the whole kernel line. -/
theorem line_constraints (M : Matrix J I ℚ) (b : J → ℚ) (x v : I → ℝ)
    (hn : ∑ i,x i=1) (hm : ∀ j,∑ i,(M j i:ℝ)*x i=(b j:ℝ))
    (hvSum : ∑ i,v i=0) (hvEq : ∀ j,∑ i,(M j i:ℝ)*v i=0) (a : ℝ) :
    (∑ i,(x i+a*v i))=1 ∧
    (∀ j,∑ i,(M j i:ℝ)*(x i+a*v i)=(b j:ℝ)) := by
  constructor
  · rw [Finset.sum_add_distrib,←Finset.mul_sum,hn,hvSum,mul_zero,add_zero]
  · intro j
    calc
      _ = ∑ i,((M j i:ℝ)*x i+a*((M j i:ℝ)*v i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,hm j,hvEq j,
          mul_zero,add_zero]

theorem boundary_support_lt (x v : I → ℝ) (hx : ∀ i,0≤x i)
    (hz : ∀ i,x i=0→v i=0) (a : ℝ)
    (hw : ∃ i,0<x i ∧ x i+a*v i=0) :
    (posSupport (fun i=>x i+a*v i)).card < (posSupport x).card := by
  classical
  have hsub : posSupport (fun i=>x i+a*v i) ⊆ posSupport x := by
    intro i hi
    by_contra h
    have hnon : ¬ 0<x i := by simpa [posSupport] using h
    have hx0 : x i=0 := le_antisymm (le_of_not_gt hnon) (hx i)
    have hp : 0<x i+a*v i := (mem_filter.mp hi).2
    rw [hx0,hz i hx0,mul_zero,add_zero] at hp
    exact (lt_irrefl _) hp
  obtain ⟨i,hi,he⟩ := hw
  apply card_lt_card
  apply (ssubset_iff_of_subset hsub).mpr
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
  simp [posSupport,he]

/-- A rational lift of the real coordinates is already a one-point
mixture; feasibility follows by exact rational casts. -/
theorem mixture_rational (M : Matrix J I ℚ) (b : J → ℚ) (x : I → ℝ)
    (hx : ∀ i,0≤x i) (hn : ∑ i,x i=1)
    (hm : ∀ j,∑ i,(M j i:ℝ)*x i=(b j:ℝ))
    (q : I → ℚ) (hq : ∀ i,(q i:ℝ)=x i) : Mixture M b x := by
  have hqPos : ∀ i,0≤q i := by
    intro i
    have hh : (0:ℝ)≤(q i:ℝ) := by rw [hq i]; exact hx i
    exact_mod_cast hh
  have hqSum : ∑ i,q i=1 := by
    have hh : ∑ i,(q i:ℝ)=1 := by simpa only [hq] using hn
    exact_mod_cast hh
  have hqEq : ∀ j,∑ i,M j i*q i=b j := by
    intro j
    have hh : ∑ i,(M j i:ℝ)*(q i:ℝ)=(b j:ℝ) := by
      simpa only [hq] using hm j
    exact_mod_cast hh
  refine ⟨1,fun _=>1,fun _=>q,fun _=>zero_le_one,by simp,
    fun _=>hqPos,fun _=>hqSum,fun _=>hqEq,?_⟩
  intro i
  simpa only [Fin.sum_univ_one,one_mul] using (hq i).symm

/-- Exact concatenation of two finite weighted representations. -/
theorem mixture_combine (M : Matrix J I ℚ) (b : J → ℚ)
    (x p q : I → ℝ) (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (hx : ∀ i,x i=t*p i+(1-t)*q i)
    (hp : Mixture M b p) (hq : Mixture M b q) : Mixture M b x := by
  obtain ⟨n,w,u,hw,hws,hu,hus,huM,hp⟩:=hp
  obtain ⟨m,z,v,hz,hzs,hv,hvs,hvM,hq⟩:=hq
  let W : Fin (n+m) → ℝ := Fin.addCases (fun k=>t*w k) (fun k=>(1-t)*z k)
  let Q : Fin (n+m) → I → ℚ := Fin.addCases u v
  refine ⟨n+m,W,Q,?_,?_,?_,?_,?_,?_⟩
  · intro k
    refine Fin.addCases (fun i=>?_) (fun j=>?_) k
    · simpa [W] using mul_nonneg ht0 (hw i)
    · simpa [W] using mul_nonneg (sub_nonneg.mpr ht1) (hz j)
  · rw [Fin.sum_univ_add]
    simp only [W,Fin.addCases_left,Fin.addCases_right,←Finset.mul_sum,hws,hzs,mul_one]
    ring
  · intro k
    refine Fin.addCases (fun i=>?_) (fun j=>?_) k
    · simpa [Q] using hu i
    · simpa [Q] using hv j
  · intro k
    refine Fin.addCases (fun i=>?_) (fun j=>?_) k
    · simpa [Q] using hus i
    · simpa [Q] using hvs j
  · intro k
    refine Fin.addCases (fun i=>?_) (fun j=>?_) k
    · simpa [Q] using huM i
    · simpa [Q] using hvM j
  · intro i
    rw [Fin.sum_univ_add]
    simp only [W,Q,Fin.addCases_left,Fin.addCases_right,mul_assoc,←Finset.mul_sum]
    rw [hx i,hp i,hq i]

/-- Exact finite convex combination of rational feasible points for an
arbitrary finite real probability vector satisfying rational equations.
No assumption of rationality of the original coordinates is needed. -/
theorem decomposition (M : Matrix J I ℚ) (b : J → ℚ) (x : I → ℝ)
    (hx : ∀ i,0≤x i) (hn : ∑ i,x i=1)
    (hm : ∀ j,∑ i,(M j i:ℝ)*x i=(b j:ℝ)) :
    ∃ N : ℕ, ∃ w : Fin N → ℝ, ∃ q : Fin N → I → ℚ,
      (∀ k,0≤w k) ∧ (∑ k,w k=1) ∧
      (∀ k i,0≤q k i) ∧ (∀ k,∑ i,q k i=1) ∧
      (∀ k j,∑ i,M j i*q k i=b j) ∧
      (∀ i,x i=∑ k,w k*(q k i:ℝ)) := by
  classical
  have aux : ∀ n (p : I→ℝ), (∀ i,0≤p i) → (∑ i,p i)=1 →
      (∀ j,∑ i,(M j i:ℝ)*p i=(b j:ℝ)) →
      (posSupport p).card≤n → Mixture M b p := by
    intro n
    induction n with
    | zero =>
      intro p hp hs he hc
      have hEmpty : posSupport p=∅ := card_eq_zero.mp (by omega)
      have hz : ∀ i,p i=0 := by
        intro i
        have hn : i∉posSupport p := by simp [hEmpty]
        have hnp : ¬ 0<p i := by simpa [posSupport] using hn
        exact le_antisymm (le_of_not_gt hnp) (hp i)
      simp [hz] at hs
    | succ n ih =>
      intro p hp hs he hc
      rcases rational_or_direction M b p hs he with hrat|⟨v,hv0,hvSum,hvEq,hvZero⟩
      · obtain ⟨q,hq⟩:=hrat
        exact mixture_rational M b p hp hs he q hq
      · obtain ⟨hpos,hneg⟩:=direction_both_signs v hv0 hvSum
        obtain ⟨a,ha,hpa,hza⟩:=boundary_step p v hp hvZero hneg
        have hneg' : ∃ i,(-v i)<0 := by
          obtain ⟨i,hi⟩:=hpos
          exact ⟨i,neg_neg_of_pos hi⟩
        have hvZero' : ∀ i,p i=0→(-v i)=0 := by
          intro i hi
          rw [hvZero i hi,neg_zero]
        obtain ⟨c,hcpos,hpc,hzc⟩:=boundary_step p (fun i=>-v i) hp hvZero' hneg'
        let pA : I→ℝ := fun i=>p i+a*v i
        let pC : I→ℝ := fun i=>p i+(-c)*v i
        have hpC : ∀ i,0≤pC i := by
          intro i
          simpa only [pC,neg_mul,mul_neg] using hpc i
        have hzC : ∃ i,0<p i ∧ pC i=0 := by
          simpa only [pC,neg_mul,mul_neg] using hzc
        obtain ⟨hAs,hAe⟩:=line_constraints M b p v hs he hvSum hvEq a
        obtain ⟨hCs,hCe⟩:=line_constraints M b p v hs he hvSum hvEq (-c)
        have hAlt : (posSupport pA).card < (posSupport p).card :=
          boundary_support_lt p v hp hvZero a hza
        have hClt : (posSupport pC).card < (posSupport p).card :=
          boundary_support_lt p v hp hvZero (-c) hzC
        have hA := ih pA hpa hAs hAe (by omega)
        have hC := ih pC hpC hCs hCe (by omega)
        let t := c/(a+c)
        have hden : 0<a+c := add_pos ha hcpos
        have ht0 : 0≤t := div_nonneg hcpos.le hden.le
        have ht1 : t≤1 := (div_le_iff₀ hden).mpr (by linarith)
        apply mixture_combine M b p pA pC t ht0 ht1 _ hA hC
        intro i
        dsimp [t,pA,pC]
        field_simp [hden.ne'] <;> ring
  exact aux (posSupport x).card x hx hn hm le_rfl

#print axioms rational_or_direction
#print axioms decomposition

end
end RationalConvex
