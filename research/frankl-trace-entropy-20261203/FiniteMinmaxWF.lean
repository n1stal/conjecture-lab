import MixtureGeneralWF
import Mathlib.Analysis.LocallyConvex.Separation
open scoped BigOperators
noncomputable section
namespace FranklJoinImage
variable {A I : Type} [Fintype A] [Fintype I]

/-- Elementary finite minimax, extracted from open geometric separation.
If every mixed profile has a coordinate at least c, a single probability
weight on coordinates certifies every pure profile at c. -/
theorem finite_minmax (c : ℝ) (f : A→I→ℝ) (hA : Nonempty A)
    (h : ∀ w:A→ℝ, (∀ a,0≤w a) → (∑ a,w a=1) →
      ∃ i:I,c≤∑ a,w a*f a i) :
    ∃ lmb:I→ℝ, (∀ i,0≤lmb i) ∧ (∑ i,lmb i=1) ∧ ∀ a,c≤∑ i,lmb i*f a i := by
  classical
  let E := I→ℝ
  let O : Set E := {x | ∀ i, x i<c}
  let C : Set E := {x | ∃ w:A→ℝ, (∀ a,0≤w a) ∧ (∑ a,w a=1) ∧ ∀ i,x i=∑ a,w a*f a i}
  have hOC : Convex ℝ O := by
    intro x hx y hy u v hu hv huv i
    change u*x i+v*y i<c
    have hxi := hx i
    have hyi := hy i
    change x i<c at hxi
    change y i<c at hyi
    by_cases hu0 : u=0
    · have hv1 : v=1 := by linarith
      simpa [hu0,hv1] using hyi
    · have hup : 0<u := lt_of_le_of_ne hu (Ne.symm hu0)
      calc
        _ < u*c+v*c := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi hup) (mul_le_mul_of_nonneg_left hyi.le hv)
        _ = c := by rw [←add_mul,huv,one_mul]
  have hOO : IsOpen O := by
    have hh : O=⋂ i:I,{x:E | x i<c} := by ext x; simp [O]
    rw [hh]
    exact isOpen_iInter_of_finite (fun i=>isOpen_lt (continuous_apply i) continuous_const)
  have hCC : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    obtain ⟨w,hw,hs,he⟩ := hx
    obtain ⟨z,hz,ht,hg⟩ := hy
    refine ⟨fun a=>u*w a+v*z a,fun a=>add_nonneg (mul_nonneg hu (hw a)) (mul_nonneg hv (hz a)),?_,?_⟩
    · rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hs,ht]
      simpa using huv
    · intro i
      change u*x i+v*y i=∑ a,(u*w a+v*z a)*f a i
      rw [he,hg,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
  have hdisj : Disjoint O C := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨w,hw,hn,hxw⟩ := hy
    obtain ⟨i,hi⟩ := h w hw hn
    exact (not_lt_of_ge (show c≤x i by rwa [hxw i])) (hx i)
  obtain ⟨L,t,hlo,hhi⟩ := geometric_hahn_banach_open hOC hOO hCC hdisj
  let lmb (i : I) := L (Pi.single i (1:ℝ))
  have hL (x : E) : L x=∑ i, x i*lmb i := by
    have ex : x=∑ i:I,x i • Pi.single i (1:ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
    rw [ex]
    simp only [map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp [lmb,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  let a0 := Classical.choice hA
  have hprof (a : A) : f a ∈ C := by
    refine ⟨fun b=>if b=a then 1 else 0,?_,?_,?_⟩
    · intro b; change (0:ℝ) ≤ if b=a then 1 else 0; split_ifs <;> positivity
    · simp
    · intro i; simp
  let base : E := fun _=>c-1
  have hb : base∈O := by intro i; change c-1<c; linarith
  have hlmb : ∀ i,0≤lmb i := by
    intro i
    by_contra! hn
    let τ := (t-L base+1)/(lmb i)
    have hτ : τ≤0 := div_nonpos_of_nonneg_of_nonpos (by linarith [hlo base hb]) hn.le
    let q : E := base+τ • Pi.single i 1
    have hq : q∈O := by
      intro j
      change base j+τ*(Pi.single (M:=fun _ : I => ℝ) i (1:ℝ)) j<c
      by_cases hj : j=i
      · subst j; simp [base]; linarith
      · simp [base,hj]
    have hval := hlo q hq
    have hh : L q = L base+τ*lmb i := by simp [q,lmb,smul_eq_mul]
    rw [hh] at hval
    have hτlmb : τ*lmb i=t-L base+1 := by dsimp [τ]; field_simp [ne_of_lt hn]
    linarith
  let s : ℝ := ∑ i, lmb i
  have hs0 : 0≤s := Finset.sum_nonneg (fun i _=>hlmb i)
  have hs : 0<s := by
    by_contra! hs'
    have he : s=0 := le_antisymm hs' hs0
    have hz (i : I) : lmb i=0 := by
      have hh : lmb i≤s := Finset.single_le_sum (f:=lmb) (fun j _=>hlmb j) (Finset.mem_univ i)
      linarith [hlmb i]
    have hzero (x:E) : L x=0 := by rw [hL]; simp [hz]
    have hb' := hlo base hb
    have ha' := hhi (f a0) (hprof a0)
    rw [hzero] at hb' ha'
    linarith
  have ht : c*s≤t := by
    by_contra! ht'
    let ε := (c*s-t)/(2*s)
    have he : 0<ε := div_pos (sub_pos.mpr ht') (by positivity)
    let q : E := fun _=>c-ε
    have hq : q∈O := by intro i; change c-ε<c; linarith
    have hp := hlo q hq
    rw [hL] at hp
    change ∑ i:I,(c-ε)*lmb i<t at hp
    rw [←Finset.mul_sum] at hp
    change (c-ε)*s<t at hp
    have heq : ε*s=(c*s-t)/2 := by dsimp [ε]; field_simp
    nlinarith
  refine ⟨fun i=>lmb i/s,fun i=>div_nonneg (hlmb i) hs.le,?_,?_⟩
  · simp only [div_eq_mul_inv,←Finset.sum_mul]
    change s*s⁻¹=1
    exact mul_inv_cancel₀ hs.ne'
  · intro a
    have hh := ht.trans (hhi (f a) (hprof a))
    rw [hL] at hh
    have hs' : c ≤ (∑ i, f a i*lmb i)/s := (le_div_iff₀ hs).2 hh
    convert hs' using 1
    simp only [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

#print axioms finite_minmax
end FranklJoinImage
