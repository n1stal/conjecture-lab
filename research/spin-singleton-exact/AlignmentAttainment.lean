import SingletonBiased
import TensorUnitary
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
variable {k : Type*} [Fintype k] [DecidableEq k]

def oneRay (x : k) : Sq k := rd fun y=>if y=x then 1 else 0
lemma oneRay_psd (x : k) : (oneRay x).PosSemidef := by
  apply (diagPSD_iff _).2
  intro y
  split <;> norm_num
lemma oneRay_trace (x : k) : rt (oneRay x)=1 := by
  rw [oneRay,rt_rd]
  simp

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

def allZero (s₀ : s) : Phys n s := (fun _=>false,s₀)
def oneTrue (i : Fin n) (s₀ : s) : Phys n s := (fun j=>if j=i then true else false,s₀)
def restZero (i : Fin n) (s₀ : s) : RestBits i×s := (fun _=>false,s₀)

lemma oneTrue_ne_zero (i : Fin n) (s₀ : s) : oneTrue i s₀≠allZero s₀ := by
  intro h
  have he := congrArg (fun x : Phys n s=>x.1 i) h
  simp [oneTrue,allZero] at he

lemma oneTrue_inj (i j : Fin n) (s₀ : s) (h : oneTrue i s₀=oneTrue j s₀) : i=j := by
  by_contra hn
  have he := congrArg (fun x : Phys n s=>x.1 i) h
  simp [oneTrue,hn] at he

@[simp] lemma cut_zero_pair (i : Fin n) (s₀ : s) :
    (cutBits i (allZero (n:=n) s₀).1,(allZero (n:=n) s₀).2)=restZero i s₀ := rfl
@[simp] lemma cut_one_pair (i : Fin n) (s₀ : s) :
    (cutBits i (oneTrue i s₀).1,(oneTrue i s₀).2)=restZero i s₀ := by
  apply Prod.ext
  · funext j
    simp [cutBits,oneTrue,restZero,j.property]
  · rfl
@[simp] lemma bit_zero (i : Fin n) (s₀ : s) : (allZero (n:=n) s₀).1 i=false := rfl
@[simp] lemma bit_one (i : Fin n) (s₀ : s) : (oneTrue i s₀).1 i=true := by simp [oneTrue]

lemma cut_restZero (i : Fin n) (s₀ : s) (x : Phys n s) :
    (cutBits i x.1,x.2)=restZero i s₀ ↔ x=allZero s₀ ∨ x=oneTrue i s₀ := by
  constructor
  · intro h
    cases hb : x.1 i
    · left
      apply (splitPhys i).injective
      change (x.1 i,(cutBits i x.1,x.2))=(false,restZero i s₀)
      rw [hb,h]
    · right
      apply (splitPhys i).injective
      change (x.1 i,(cutBits i x.1,x.2))=_
      rw [hb,h]
      simp only [splitPhys,Equiv.coe_fn_mk,bit_one,cut_one_pair]
  · intro h
    rcases h with h|h
    · subst x; rfl
    · subst x
      exact cut_one_pair i s₀

def alignedRet (s₀ : s) : RetStates n s := fun i=>oneRay (restZero i s₀)
def alignedEmpty (s₀ : s) : Sq (Phys n s) := oneRay (allZero s₀)

lemma alignedRet_psd (s₀ : s) (i : Fin n) : (alignedRet s₀ i).PosSemidef := oneRay_psd _
lemma alignedRet_trace (s₀ : s) (i : Fin n) : rt (alignedRet s₀ i)=1 := oneRay_trace _
lemma alignedEmpty_psd (s₀ : s) : (alignedEmpty (n:=n) s₀).PosSemidef := oneRay_psd _
lemma alignedEmpty_trace (s₀ : s) : rt (alignedEmpty (n:=n) s₀)=1 := oneRay_trace _

lemma aligned_lift (q : ℝ) (i : Fin n) (s₀ : s) :
    liftPort i (biasedNoise q) (alignedRet s₀ i)=rd
      (fun x : Phys n s=>if x=allZero s₀ then 1-q else if x=oneTrue i s₀ then q else 0) := by
  ext x y
  by_cases he:x=y
  · subst y
    by_cases hz:x=allZero s₀
    · subst x
      simp only [liftPort,biasedNoise,alignedRet,oneRay,rd_apply,cut_zero_pair,bit_zero,ite_true,
        Bool.false_eq_true,ite_false,Complex.ofReal_one,mul_one]
    · by_cases hi:x=oneTrue i s₀
      · subst x
        simp only [liftPort,biasedNoise,alignedRet,oneRay,rd_apply,cut_one_pair,bit_one,oneTrue_ne_zero,
          ite_true,ite_false,Complex.ofReal_one,mul_one]
      · have hcut : (cutBits i x.1,x.2)≠restZero i s₀ := by
          intro h
          rcases (cut_restZero i s₀ x).1 h with h|h
          · exact hz h
          · exact hi h
        simp [liftPort,biasedNoise,alignedRet,oneRay,rd,Matrix.diagonal,hz,hi,hcut]
  · by_cases hb:x.1 i=y.1 i
    · have hrest : (cutBits i x.1,x.2)≠(cutBits i y.1,y.2) := by
        intro h
        apply he
        apply (splitPhys i).injective
        exact Prod.ext hb h
      simp [liftPort,biasedNoise,alignedRet,oneRay,rd,Matrix.diagonal,he,hrest]
    · simp [liftPort,biasedNoise,alignedRet,oneRay,rd,Matrix.diagonal,he,hb]

def alignedSpectrum (p : Fin n→ℝ) (q r : ℝ) (s₀ : s) (x : Phys n s) : ℝ :=
  (if x=allZero s₀ then 1-r*q else 0)+∑i,if x=oneTrue i s₀ then r*q*p i else 0

lemma aligned_density (p : Fin n→ℝ) (q r : ℝ) (s₀ : s) (hp1 : ∑i,p i=1) :
    biasedSingletonDensity p q r (alignedRet s₀) (alignedEmpty s₀)=rd (alignedSpectrum p q r s₀) := by
  ext x y
  simp only [biasedSingletonDensity,aligned_lift,alignedEmpty,oneRay,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sum_apply,Complex.real_smul]
  by_cases he:x=y
  · subst y
    simp only [rd_apply,alignedSpectrum]
    by_cases hz:x=allZero s₀
    · subst x
      have hn (i : Fin n) : allZero s₀≠oneTrue i s₀ := Ne.symm (oneTrue_ne_zero i s₀)
      simp only [ite_true,hn,ite_false,Finset.sum_const_zero,add_zero]
      have hh : (∑i,(p i:ℂ))=1 := by rw [← Complex.ofReal_sum,hp1,Complex.ofReal_one]
      rw [← Finset.sum_mul,hh,one_mul]
      simp
      ring
    · simp only [hz,ite_false,zero_add,mul_zero,add_zero]
      rw [Finset.mul_sum,Complex.ofReal_sum]
      simp only [Complex.ofReal_zero,mul_zero,add_zero]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi:x=oneTrue i s₀ <;> simp [hi]; ring
  · simp [rd,Matrix.diagonal,he]

lemma aligned_entropy_pointwise (p : Fin n→ℝ) (q r : ℝ) (s₀ : s) (x : Phys n s) :
    Real.negMulLog (alignedSpectrum p q r s₀ x) =
    (if x=allZero s₀ then Real.negMulLog (1-r*q) else 0)+
       ∑i,if x=oneTrue i s₀ then Real.negMulLog (r*q*p i) else 0 := by
  by_cases hz:x=allZero s₀
  · subst x
    simp [alignedSpectrum,show ∀ i:Fin n,allZero s₀≠oneTrue i s₀ from
      fun i=>Ne.symm (oneTrue_ne_zero i s₀)]
  · by_cases he : ∃i,x=oneTrue i s₀
    · obtain ⟨i,hi⟩ := he
      subst x
      have hsum (F:Fin n→ℝ) : (∑ j,if oneTrue i s₀=oneTrue j s₀ then F j else 0)=F i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [show oneTrue i s₀≠oneTrue j s₀ from fun h=>hji (oneTrue_inj i j s₀ h).symm]
        · simp
      simp only [alignedSpectrum,oneTrue_ne_zero,ite_false,zero_add,hsum]
    · push Not at he
      simp [alignedSpectrum,hz,he,Real.negMulLog]

lemma aligned_diag_entropy (p : Fin n→ℝ) (q r : ℝ) (s₀ : s)
    (hp : ∀i,0≤p i) (hp1 : ∑i,p i=1) (hq : 0≤q) (hr : 0≤r) :
    entropyQ (QSpec.diag (alignedSpectrum p q r s₀))=
      binaryEntropy (r*q)+(r*q)*shannon p := by
  simp only [entropyQ,QSpec.diag,aligned_entropy_pointwise,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  have hsum (z : Phys n s) (v : ℝ) : (∑ x : Phys n s,if x=z then v else 0)=v := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  simp_rw [hsum]
  simp_rw [negMulLog_scale _ _ (mul_nonneg hr hq) (hp _),Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,hp1,one_mul]
  unfold binaryEntropy shannon
  ring

/-- The exact lower bound is attained by common top-eigenvector product programs.
This gives the actual minimum, rather than just a numerical entropy estimate. -/
theorem singleton_biased_attained (p : Fin n→ℝ) (q r : ℝ) (s₀ : s)
    (hp : ∀i,0≤p i) (hp1 : ∑i,p i=1) (hq : 0≤q) (hq1 : q≤1/2)
    (hr : 0≤r) (hr1 : r≤1) :
    S (biasedSingleton_psd p q r (alignedRet s₀) (alignedEmpty s₀)
        hp hp1 hq hq1 hr hr1 (alignedRet_psd s₀) (alignedRet_trace s₀)
        (alignedEmpty_psd s₀) (alignedEmpty_trace s₀)).isHermitian =
      binaryEntropy (r*q)+(r*q)*shannon p := by
  let hA := biasedSingleton_psd p q r (alignedRet s₀) (alignedEmpty s₀)
    hp hp1 hq hq1 hr hr1 (alignedRet_psd s₀) (alignedRet_trace s₀)
    (alignedEmpty_psd s₀) (alignedEmpty_trace s₀)
  let d := QSpec.diag (alignedSpectrum p q r s₀)
  let ds := d.cast (aligned_density p q r s₀ hp1).symm
  calc
    S hA.isHermitian=entropyQ ds := entropyQ_eq _ _
    _ = entropyQ d := by simp [entropyQ,ds]
    _ = _ := aligned_diag_entropy p q r s₀ hp hp1 hq hr

#print axioms singleton_biased_attained
end
end SpinEntropy
