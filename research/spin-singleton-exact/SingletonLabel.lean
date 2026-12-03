import Reflection
import SingletonModel
import PairEntropy
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

lemma inner_transform (t : QTree n) (ht : t.Good) (A B : Bits n→ℂ) :
    (∑ z,conj (∑ x,t.coeff z x*A x)*(∑ y,t.coeff z y*B y)) =
      ∑ x,conj (A x)*B x := by
  simp_rw [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext x
  rw [Finset.sum_comm]
  have hh (y : Bits n) :
      (∑ z,conj (t.coeff z x)*conj (A x)*(t.coeff z y*B y)) =
        (∑ z,conj (t.coeff z x)*t.coeff z y)*conj (A x)*B y := by
    simp only [Finset.sum_mul]
    congr 1; ext z
    ring
  simp_rw [hh,t.coeff_unitary ht]
  simp [ite_mul,Finset.sum_ite_eq]

def Graw (p : Fin n→ℝ) (f : Prog n s) : Sq (Lab n) :=
  (amplitude p f)ᴴ*(amplitude p f)

def leafGram (t : QTree n) (p : Fin n→ℝ) (f : Prog n s) (z : Bits n) : Sq (Lab n) :=
  (2:ℝ)^n • ((transformedAmp t p f z)ᴴ*transformedAmp t p f z)

lemma leaf_psd (t : QTree n) (p : Fin n→ℝ) (f : Prog n s) (z : Bits n) :
    (leafGram t p f z).PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self _).smul (by positivity)

lemma Graw_psd (p : Fin n→ℝ) (f : Prog n s) : (Graw p f).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

def weight (n : ℕ) : ℝ := 1/(2:ℝ)^n

@[simp] lemma weight_scale (n : ℕ) : weight n*(2:ℝ)^n=1 := by simp [weight,pow_ne_zero]

lemma weights_total (n : ℕ) : (∑ _ : Bits n,weight n)=1 := by
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_comm,weight_scale]

lemma gram_rt {k : Type*} [Fintype k] [DecidableEq k] (M : Matrix s k ℂ) :
    rt (Mᴴ*M)=∑ a,∑ k',Complex.normSq (M a k') := by
  calc
    rt (Mᴴ*M)=∑ i,∑ a,Complex.normSq (M a i) := by
      unfold rt Matrix.trace
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      change ((Mᴴ*M) i i).re = _
      rw [Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re,Complex.normSq_apply]
    _ = _ := Finset.sum_comm

lemma leaf_trace (t : QTree n) (p : Fin n→ℝ) (f : Prog n s)
    (hbal : t.Balanced (rawAmp p f)) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i=1)
    (hf : ∀i,massV (f i)=1) (z : Bits n) : rt (leafGram t p f z)=1 := by
  rw [leafGram,rt_smul,gram_rt]
  change (2:ℝ)^n * (∑ a : s,∑ k : Label n,Complex.normSq (transform t (rawAmp p f) z (a,k)))=1
  have hh : (∑ a : s,∑ k : Label n,Complex.normSq (transform t (rawAmp p f) z (a,k))) =
      massV (transform t (rawAmp p f) z) := by
    unfold massV
    rw [Fintype.sum_prod_type]
  rw [hh]
  rw [hbal z,amplitude_mass p f hp hp1 hf,← weight,mul_comm,weight_scale]

lemma leaf_mean (t : QTree n) (ht : t.Good) (p : Fin n→ℝ) (f : Prog n s) :
    (∑ z,weight n•leafGram t p f z)=Graw p f := by
  simp only [leafGram,smul_smul,weight_scale,one_smul,Graw]
  ext k l
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    transformedAmp,transform,rawAmp]
  change (∑ z : Bits n,∑ a : s,
      conj (∑ x,t.coeff z x*amplitude p f (x,a) k) *
        (∑y,t.coeff z y*amplitude p f (y,a) l)) =
      ∑ x : Bits n,∑ a : s,conj (amplitude p f (x,a) k)*amplitude p f (x,a) l
  rw [Finset.sum_comm]
  simp_rw [inner_transform t ht]
  rw [Finset.sum_comm]

lemma label_mul_rect {m : Type*} (A : Fin n→Q2) (X : Matrix (Lab n) m ℂ)
    (i : Fin n) (b : Bool) (j : m) :
    (block2 A*X) (i,b) j=∑ c,A i b c*X (i,c) j := by
  simp [block2,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]

lemma D_fixes_transform (t : QTree n) (ht : t.Good) (p : Fin n→ℝ) (f : Prog n s)
    (z : Bits n) :
    Dlabel t z*(transformedAmp t p f z)ᴴ=(transformedAmp t p f z)ᴴ := by
  ext ⟨i,b⟩ a
  unfold Dlabel
  rw [label_mul_rect]
  obtain ⟨c,hc⟩ := transformed_factor t p f z i a
  simp only [Matrix.conjTranspose_apply,hc]
  change (∑ j, reflect (t.local z i) (z i) b j *
      conj (t.local z i (z i) j*c)) = conj (t.local z i (z i) b*c)
  simp only [map_mul,← mul_assoc,← Finset.sum_mul]
  rw [reflect_row _ (t.local_good ht z i)]

lemma D_fixes_leaf_left (t : QTree n) (ht : t.Good) (p : Fin n→ℝ) (f : Prog n s)
    (z : Bits n) :
    Dlabel t z*leafGram t p f z=leafGram t p f z := by
  rw [leafGram,Matrix.mul_smul,← Matrix.mul_assoc,D_fixes_transform t ht]

lemma D_fixes_leaf_right (t : QTree n) (ht : t.Good) (p : Fin n→ℝ) (f : Prog n s)
    (z : Bits n) :
    leafGram t p f z*Dlabel t z=leafGram t p f z := by
  have he := congrArg Matrix.conjTranspose (D_fixes_leaf_left t ht p f z)
  simpa [(leaf_psd t p f z).isHermitian.eq,Matrix.conjTranspose_mul,Dlabel_h] using he

lemma D_neg_leaf (t : QTree n) (ht : t.Good) (hsym : t.opp=t) (p : Fin n→ℝ) (f : Prog n s)
    (z : Bits n) :
    Dlabel t z*leafGram t p f (negBits z)= -leafGram t p f (negBits z) := by
  have h := D_fixes_leaf_left t ht p f (negBits z)
  rw [Dlabel_neg t hsym,neg_mul] at h
  exact neg_eq_iff_eq_neg.mp h

lemma neg_leaf_D (t : QTree n) (ht : t.Good) (hsym : t.opp=t) (p : Fin n→ℝ) (f : Prog n s)
    (z : Bits n) :
    leafGram t p f (negBits z)*Dlabel t z= -leafGram t p f (negBits z) := by
  have he := congrArg Matrix.conjTranspose (D_neg_leaf t ht hsym p f z)
  simpa [(leaf_psd t p f (negBits z)).isHermitian.eq,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_neg,Dlabel_h] using he

lemma matrix_eq_neg_zero {k : Type*} [Fintype k] (X : Sq k) (h : X=-X) : X=0 := by
  have hh : X+X=0 := by
    rw (occs := .pos [2]) [h]
    exact add_neg_cancel _
  have hsm : (2:ℝ)•X=0 := by simpa [two_smul] using hh
  exact (smul_eq_zero.mp hsm).resolve_left (by norm_num)

lemma leaves_orthogonal (t : QTree n) (ht : t.Good) (hsym : t.opp=t)
    (p : Fin n→ℝ) (f : Prog n s) (z : Bits n) :
    leafGram t p f z*leafGram t p f (negBits z)=0 := by
  apply matrix_eq_neg_zero
  calc
    _ = (leafGram t p f z*Dlabel t z)*leafGram t p f (negBits z) := by
      rw [D_fixes_leaf_right t ht]
    _ = leafGram t p f z*(Dlabel t z*leafGram t p f (negBits z)) := by rw [Matrix.mul_assoc]
    _ = _ := by rw [D_neg_leaf t ht hsym,mul_neg]

def leafPair (t : QTree n) (p : Fin n→ℝ) (f : Prog n s) (z : Bits n) : Sq (Lab n) :=
  (1/2:ℝ)•(leafGram t p f z+leafGram t p f (negBits z))

lemma pair_psd (t : QTree n) (p : Fin n→ℝ) (f : Prog n s) (z : Bits n) :
    (leafPair t p f z).PosSemidef :=
  ((leaf_psd t p f z).add (leaf_psd t p f (negBits z))).smul (by norm_num)

lemma pair_invariant (t : QTree n) (ht : t.Good) (hsym : t.opp=t)
    (p : Fin n→ℝ) (f : Prog n s) (z : Bits n) :
    Dlabel t z*leafPair t p f z*(Dlabel t z)ᴴ=leafPair t p f z := by
  unfold leafPair
  rw [Dlabel_h,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    D_fixes_leaf_left t ht, D_neg_leaf t ht hsym,D_fixes_leaf_right t ht,
    neg_mul,neg_leaf_D t ht hsym,neg_neg]

lemma pair_entropy (t : QTree n) (ht : t.Good) (hsym : t.opp=t)
    (p : Fin n→ℝ) (f : Prog n s) (hbal : t.Balanced (rawAmp p f))
    (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i=1) (hf : ∀i,massV (f i)=1) (z : Bits n) :
    Real.log 2 ≤ entropyQ (canonical (pair_psd t p f z).isHermitian) := by
  have hz := leaves_orthogonal t ht hsym p f z
  have hz' := leaves_orthogonal t ht hsym p f (negBits z)
  rw [negBits_negBits] at hz'
  exact orthogonal_pair_entropy _ _ (leaf_psd _ _ _ _) (leaf_psd _ _ _ _)
    (leaf_trace t p f hbal hp hp1 hf z)
    (leaf_trace t p f hbal hp hp1 hf (negBits z)) hz hz' _

lemma pair_mean (t : QTree n) (ht : t.Good) (p : Fin n→ℝ) (f : Prog n s) :
    (∑ z,weight n•leafPair t p f z)=Graw p f := by
  have hn : ∑ z,weight n•leafGram t p f (negBits z) = Graw p f := by
    rw [← leaf_mean t ht]
    exact Fintype.sum_equiv (negEquiv (n:=n)) _ _ (fun _=>rfl)
  calc
    _ = (1/2:ℝ)•((∑ z,weight n•leafGram t p f z)+(∑ z,weight n•leafGram t p f (negBits z))) := by
      rw [smul_add,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      simp [leafPair,smul_smul,smul_add,mul_comm]
    _ = _ := by
      rw [leaf_mean t ht,hn]
      ext k l
      simp [Matrix.smul_apply,Matrix.add_apply,Complex.real_smul]
      ring

#print axioms D_fixes_transform
#print axioms leaf_mean
#print axioms pair_entropy
end
end SpinEntropy
