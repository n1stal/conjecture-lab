import SingletonTwirl
import ConcaveEntropy
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

/-- Product-law marginal identity on finite dependent coordinate spaces. -/
lemma product_marginal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {κ : ι→Type*} [∀ i,Fintype (κ i)]
    (p : ∀ i,κ i→R) (hp : ∀ i,∑ a,p i a=1)
    (i : ι) (g : κ i→R) :
    (∑ v : ∀ j,κ j,(∏ j,p j (v j))*g (v i))=∑ a,p i a*g a := by
  let f (j : ι) (x : κ j) : R := if h:j=i then p j x*g (h ▸ x) else p j x
  have hi (x : κ i) : f i x=p i x*g x := by simp [f]
  have ho (j : ι) (h:j≠i) (x : κ j) : f j x=p j x := by simp [f,h]
  have hprod (v : ∀j,κ j) : (∏ j,f j (v j))=(∏ j,p j (v j))*g (v i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j=>f j (v j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j=>p j (v j)) (Finset.mem_univ i),hi]
    have hh : (∏ j∈Finset.univ.erase i,f j (v j))=(∏ j∈Finset.univ.erase i,p j (v j)) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact ho j (Finset.mem_erase.mp hj).1 (v j)
    rw [hh]
    ring
  have hsum : (∏ j,∑ x,f j x)=∑ x,p i x*g x := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j=>∑ x,f j x) (Finset.mem_univ i)]
    simp_rw [hi]
    have hh : (∏ j∈Finset.univ.erase i,∑ x,f j x)=1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp_rw [ho j (Finset.mem_erase.mp hj).1,hp]
    rw [hh,mul_one]
  rw [← hsum,Fintype.prod_sum]
  simp_rw [hprod]

lemma QSpec.entry {k : Type*} [Fintype k] [DecidableEq k] {A : Sq k} (a : QSpec A)
    (x y : k) : A x y = ∑ j,(a.val j:ℂ)*a.U x j*conj (a.U y j) := by
  calc
    A x y = (a.U*rd a.val*a.Uᴴ) x y := congrArg (fun Z : Sq k => Z x y) a.eqn
    _ = _ := by
      rw [Matrix.mul_apply]
      simp only [mul_rd,Matrix.conjTranspose_apply]
      apply Finset.sum_congr rfl
      intro j _
      change a.U x j*(a.val j:ℂ)*conj (a.U y j)=_
      ring

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
abbrev RetStates (n : ℕ) (s : Type*) := (i : Fin n)→Sq (RestBits i×s)
abbrev ChooseSpec (n : ℕ) (s : Type*) := (i : Fin n)→RestBits i×s

/-- The original physical mixed-retained-state model, with one uniformly noisy qubit. -/
def singletonDensity (p : Fin n→ℝ) (τ : RetStates n s) : Sq (Bits n×s) :=
  fun x y => ∑ i, if x.1 i=y.1 i then ((p i/2:ℝ):ℂ)*
    τ i (cutBits i x.1,x.2) (cutBits i y.1,y.2) else 0

def chooseProg {τ : RetStates n s} (a : ∀i,QSpec (τ i)) (v : ChooseSpec n s) :
    Prog n s := fun i x => (a i).U x (v i)

def chooseWeight {τ : RetStates n s} (a : ∀i,QSpec (τ i)) (v : ChooseSpec n s) : ℝ :=
  ∏ i,(a i).val (v i)

lemma chooseProg_mass {τ : RetStates n s} (a : ∀i,QSpec (τ i)) (v : ChooseSpec n s) (i : Fin n) :
    massV (chooseProg a v i)=1 := normSq_col (a i).U (a i).left (v i)

lemma chooseWeight_pos {τ : RetStates n s} (a : ∀i,QSpec (τ i))
    (ha : ∀i j,0≤(a i).val j) (v : ChooseSpec n s) : 0≤chooseWeight a v :=
  Finset.prod_nonneg (fun i _=>ha i (v i))

lemma chooseWeight_total {τ : RetStates n s} (a : ∀i,QSpec (τ i))
    (ht : ∀i,rt (τ i)=1) : ∑ v,chooseWeight a v=1 := by
  unfold chooseWeight
  rw [← Fintype.prod_sum]
  simp_rw [← QSpec.rt_eq,ht,Finset.prod_const_one]

lemma mixed_mean (p : Fin n→ℝ) (τ : RetStates n s) (a : ∀i,QSpec (τ i))
    (ht : ∀i,rt (τ i)=1) :
    (∑ v,chooseWeight a v•singletonPureDensity p (chooseProg a v))=singletonDensity p τ := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,singletonPureDensity,
    singletonDensity,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext i
  by_cases he : x.1 i=y.1 i
  · simp only [he,ite_true,chooseProg,chooseWeight,Complex.ofReal_prod]
    have hmass (j : Fin n) : (∑ k : RestBits j×s,((a j).val k:ℂ))=1 := by
      rw [← Complex.ofReal_sum,← (a j).rt_eq,ht j,Complex.ofReal_one]
    have hMarg := product_marginal (fun j k=>(((a j).val k:ℝ):ℂ)) hmass i
      (fun j=>(a i).U (cutBits i x.1,x.2) j * conj ((a i).U (cutBits i y.1,y.2) j))
    rw [(a i).entry]
    have hh (v : ChooseSpec n s) :
        (∏ j,((a j).val (v j):ℂ))*(((p i/2:ℝ):ℂ)*
          (a i).U (cutBits i x.1,x.2) (v i) * conj ((a i).U (cutBits i y.1,y.2) (v i))) =
        ((p i/2:ℝ):ℂ)*((∏ j,((a j).val (v j):ℂ))*
          ((a i).U (cutBits i x.1,x.2) (v i)*conj ((a i).U (cutBits i y.1,y.2) (v i)))) := by ring
    simp_rw [hh,← Finset.mul_sum,hMarg]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [he]

lemma singletonDensity_psd (p : Fin n→ℝ) (τ : RetStates n s) (hp : ∀ i,0≤p i)
    (hτ : ∀i,(τ i).PosSemidef) (ht : ∀i,rt (τ i)=1) : (singletonDensity p τ).PosSemidef := by
  let a (i : Fin n) := canonical (hτ i).isHermitian
  rw [← mixed_mean p τ a ht]
  exact Matrix.posSemidef_sum _ fun v _=>
    (singletonPureDensity_psd p (chooseProg a v) hp).smul
      (chooseWeight_pos a (fun i=>canonical_nonneg (hτ i)) v)

/-- White one-erasure alignment holds for arbitrary mixed and entangled retained states,
on all finite qubit arrays and any common spectator. -/
theorem singleton_white (p : Fin n→ℝ) (τ : RetStates n s)
    (hp : ∀i,0≤p i) (hp1 : ∑i,p i=1) (hτ : ∀i,(τ i).PosSemidef)
    (ht : ∀i,rt (τ i)=1) :
    Real.log 2+shannon p/2 ≤ S (singletonDensity_psd p τ hp hτ ht).isHermitian := by
  let a (i : Fin n) := canonical (hτ i).isHermitian
  let F (v : ChooseSpec n s) := singletonPureDensity p (chooseProg a v)
  let w (v : ChooseSpec n s) := chooseWeight a v
  let b (v : ChooseSpec n s) := canonical (singletonPureDensity_psd p (chooseProg a v) hp).isHermitian
  let c := canonical (singletonDensity_psd p τ hp hτ ht).isHermitian
  have he : (∑ v,w v•F v)=singletonDensity p τ := mixed_mean p τ a ht
  have hh := entropyQ_concave w (chooseWeight_pos a (fun i=>canonical_nonneg (hτ i))) (chooseWeight_total a ht)
    F b (c.cast he.symm) (fun v=>canonical_nonneg (singletonPureDensity_psd p (chooseProg a v) hp))
    (fun j=>by rw [QSpec.cast_val]; exact canonical_nonneg (singletonDensity_psd p τ hp hτ ht) j)
  have hc : entropyQ (c.cast he.symm)=entropyQ c := by simp [entropyQ]
  rw [hc] at hh
  have hlow (v : ChooseSpec n s) : Real.log 2+shannon p/2≤entropyQ (b v) :=
    singleton_white_pure p (chooseProg a v) hp hp1 (chooseProg_mass a v)
  apply le_trans _ hh
  have hs := Finset.sum_le_sum (fun v (_:v∈Finset.univ) =>
    mul_le_mul_of_nonneg_left (hlow v) (chooseWeight_pos a (fun i=>canonical_nonneg (hτ i)) v))
  change (∑ v : ChooseSpec n s,w v*(Real.log 2+shannon p/2))≤∑ v,w v*entropyQ (b v) at hs
  have hsum : (∑ v : ChooseSpec n s,w v*(Real.log 2+shannon p/2))=Real.log 2+shannon p/2 := by
    rw [← Finset.sum_mul,show (∑ v : ChooseSpec n s,w v)=1 from chooseWeight_total a ht,one_mul]
  rwa [hsum] at hs

#print axioms singleton_white
end
end SpinEntropy
