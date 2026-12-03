import EntropyCouplingCoreWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A B I:Type*} [Fintype A] [Fintype B] [Fintype I]

theorem push_mix (W:Law I) (K:I→Law A) (f:A→B) :
    push (mixLaw W K) f=mixLaw W (fun i=>push (K i) f) := by
  classical
  apply Law.ext_mass
  funext b
  simp only [push_mass,pushMass,mixLaw]
  calc
    (∑ a,if f a=b then ∑ i,W.mass i*(K i).mass a else 0)=
      ∑ a,∑ i,W.mass i*(if f a=b then (K i).mass a else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        split <;> simp
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

theorem CID_mix_eq {A:Type} [Fintype A] (R:Law (A×A)) (W:Law I) (Q:I→Law A)
    (h:∀ a b,R.mass (a,b)=∑ j,W.mass j*(Q j).mass a*(Q j).mass b) :
    R=mixLaw W (fun j=>independent (Q j) (Q j)) := by
  apply Law.ext_mass
  funext ab
  obtain ⟨a,b⟩:=ab
  rw [h]
  simp [mixLaw,independent,mul_assoc]

theorem CID_push {A B:Type} [Fintype A] [Fintype B] (R:Law (A×A))
    (f:A→B) (hR:CID R) : CID (push R (fun aa=>(f aa.1,f aa.2))) := by
  obtain ⟨J,hJ,W,Q,hR⟩:=hR
  let : Fintype J := hJ
  have he:=CID_mix_eq R W Q hR
  refine ⟨J,hJ,W,fun j=>push (Q j) f,?_⟩
  intro b b'
  rw [he,push_mix]
  simp_rw [push_independent]
  simp [mixLaw,independent,mul_assoc]

theorem CID_left_eq {A:Type} [Fintype A] (R:Law (A×A)) (W:Law I) (Q:I→Law A)
    (h:∀ a b,R.mass (a,b)=∑ j,W.mass j*(Q j).mass a*(Q j).mass b) :
    leftMarg R=mixLaw W Q := by
  apply Law.ext_mass
  funext a
  simp only [leftMarg,mixLaw]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,Law.total,mul_one]

theorem CID_symmetric {A:Type} [Fintype A] (R:Law (A×A)) (hR:CID R) :
    ∀ a b,R.mass (a,b)=R.mass (b,a) := by
  obtain ⟨J,hJ,W,Q,hR⟩:=hR
  let : Fintype J := hJ
  intro a b
  rw [hR,hR]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem CID_marginal_eq {A:Type} [Fintype A] (R:Law (A×A)) (hR:CID R) :
    rightMarg R=leftMarg R := by
  apply Law.ext_mass
  funext a
  simp only [rightMarg,leftMarg]
  apply Finset.sum_congr rfl
  intro b _
  exact CID_symmetric R hR b a

theorem square_mean_le_mean_square (W:Law I) (f:I→ℝ) :
    (∑ i,W.mass i*f i)^2≤∑ i,W.mass i*(f i)^2 := by
  let u:=∑ i,W.mass i*f i
  have h:0≤∑ i,W.mass i*(f i-u)^2 :=
    Finset.sum_nonneg (fun i _=>mul_nonneg (W.nonneg _) (sq_nonneg _))
  have ee:(∑ i,W.mass i*(f i-u)^2)=∑ i,W.mass i*(f i)^2-u^2 := by
    calc
      (∑ i,W.mass i*(f i-u)^2)=∑ i,(W.mass i*(f i)^2-2*u*(W.mass i*f i)+W.mass i*u^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,W.total]
        change (∑ i,W.mass i*f i^2)-2*u*u+1*u^2=_
        ring
  rw [ee] at h
  exact sub_nonneg.mp h

/-- Positive-correlation inequality used by Liu's conditional-i.i.d.
entropy protocol, for arbitrary finite history alphabet. -/
theorem CID_product_ge {A:Type} [Fintype A] (R:Law (A×A)) (hR:CID R) (f:A→ℝ) :
    (∑ a,(leftMarg R).mass a*f a)^2
       ≤ ∑ a,∑ b,R.mass (a,b)*f a*f b := by
  obtain ⟨J,hJ,W,Q,hR⟩:=hR
  let : Fintype J := hJ
  rw [CID_left_eq R W Q hR]
  have h1:(∑ a,(mixLaw W Q).mass a*f a)=
      ∑ j,W.mass j*(∑ a,(Q j).mass a*f a) := by
    simp only [mixLaw]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h1]
  refine (square_mean_le_mean_square W (fun j=>∑ a,(Q j).mass a*f a)).trans_eq ?_
  simp_rw [hR,Finset.sum_mul]
  -- swap the inner tag sum and both history sums.
  have e1:(∑ a,∑ b,∑ j,W.mass j*(Q j).mass a*(Q j).mass b*f a*f b)=
      ∑ j,∑ a,∑ b,W.mass j*(Q j).mass a*(Q j).mass b*f a*f b := by
    calc
      (∑ a,∑ b,∑ j,W.mass j*(Q j).mass a*(Q j).mass b*f a*f b)=
        ∑ a,∑ j,∑ b,W.mass j*(Q j).mass a*(Q j).mass b*f a*f b := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  rw [e1]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_two,Finset.mul_sum]
  -- direct expansion of square by two finite sums
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

#print axioms CID_product_ge
end FranklEntropy
