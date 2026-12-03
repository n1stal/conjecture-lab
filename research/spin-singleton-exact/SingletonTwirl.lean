import SingletonLabel
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

def blockOf (A : Sq (Lab n)) (i j : Fin n) : Q2 :=
  fun b c => A (i,b) (j,c)

lemma block_conjugation (t : QTree n) (z : Bits n) (A : Sq (Lab n)) (i j : Fin n) :
    blockOf (Dlabel t z*A*(Dlabel t z)ᴴ) i j =
      Rsite t z i*blockOf A i j*Rsite t z j := by
  ext b c
  change (Dlabel t z*A*(Dlabel t z)ᴴ) (i,b) (j,c)=_
  rw [Dlabel_h]
  unfold Dlabel
  rw [block2_mul_right]
  simp_rw [block2_mul_left]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.sum_mul,blockOf]

lemma Graw_diagonal_block (p : Fin n→ℝ) (f : Prog n s) (hp : ∀ i,0≤p i)
    (hf : ∀ i,massV (f i)=1) (i : Fin n) :
    blockOf (Graw p f) i i=(p i/2)•(1:Q2) := by
  ext b c
  unfold Graw blockOf
  rw [amplitude_gram_block p f hp hf]
  by_cases he:b=c <;> simp [he,Matrix.smul_apply,Complex.real_smul,Matrix.one_apply]

def labelDiagonal (p : Fin n→ℝ) : Sq (Lab n) := rd fun k => p k.1/2

lemma diagonal_blocks (p : Fin n→ℝ) (i j : Fin n) :
    blockOf (labelDiagonal p) i j=if i=j then (p i/2)•(1:Q2) else 0 := by
  ext b c
  by_cases he:i=j <;> by_cases hb:b=c <;>
    simp [labelDiagonal,blockOf,rd,Matrix.diagonal,Matrix.one_apply,he,hb,
      Matrix.smul_apply,Complex.real_smul,Prod.ext_iff]

lemma labelDiagonal_fixed (t : QTree n) (ht : t.Good) (p : Fin n→ℝ) (z : Bits n) :
    Dlabel t z*labelDiagonal p*(Dlabel t z)ᴴ=labelDiagonal p := by
  have hb (i j : Fin n) :
      blockOf (Dlabel t z*labelDiagonal p*(Dlabel t z)ᴴ) i j=
      blockOf (labelDiagonal p) i j := by
    rw [block_conjugation,diagonal_blocks]
    by_cases h:i=j
    · subst j
      simp only [ite_true,Matrix.mul_smul,mul_one,Matrix.smul_mul]
      rw [show Rsite t z i*Rsite t z i=1 from reflect_sq _ (t.local_good ht z i) _]
    · simp [h]
  ext ⟨i,b⟩ ⟨j,c⟩
  exact congrArg (fun A:Q2 => A b c) (hb i j)

lemma flip_cancel (k : Fin n) (F : Bits n→Q2) (h : ∀z,F (flipAt z k)=-F z) :
    ∑ z,F z=0 := by
  have he : (∑ z,F (flipAt z k))=∑ z,F z :=
    Fintype.sum_equiv (flipEquiv k) _ _ (fun _=>rfl)
  simp_rw [h,Finset.sum_neg_distrib] at he
  exact matrix_eq_neg_zero _ he.symm

lemma twirled_blocks (t : QTree n) (ht : t.Good) (p : Fin n→ℝ) (f : Prog n s)
    (hp : ∀i,0≤p i) (hf : ∀i,massV (f i)=1) :
    (∑ z,weight n•(Dlabel t z*Graw p f*(Dlabel t z)ᴴ))=labelDiagonal p := by
  have hb (i j : Fin n) :
      blockOf (∑ z,weight n•(Dlabel t z*Graw p f*(Dlabel t z)ᴴ)) i j=
      ∑ z,weight n•(Rsite t z i*blockOf (Graw p f) i j*Rsite t z j) := by
    ext b c
    simp only [blockOf,Matrix.sum_apply,Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    exact congrArg (fun X:Q2 => X b c) (block_conjugation t z (Graw p f) i j)
  have hfina (i j : Fin n) :
      blockOf (∑ z,weight n•(Dlabel t z*Graw p f*(Dlabel t z)ᴴ)) i j=
      blockOf (labelDiagonal p) i j := by
    rw [hb,diagonal_blocks]
    by_cases he:i=j
    · subst j
      simp only [Graw_diagonal_block p f hp hf,ite_true,Matrix.mul_smul,mul_one,Matrix.smul_mul]
      have hR (z : Bits n) : Rsite t z i*Rsite t z i=1 := reflect_sq _ (t.local_good ht z i) _
      simp_rw [hR,smul_smul]
      rw [← Finset.sum_smul,← Finset.sum_mul,weights_total,one_mul]
    · simp only [he,ite_false]
      by_cases hij:i.val ≤ j.val
      · apply flip_cancel j
        intro z
        rw [Rsite_flip _ _ _ _ hij,Rsite_flip _ _ _ _ (le_refl j.val)]
        simp [he,mul_neg,smul_neg]
      · have hji : j.val ≤ i.val := Nat.le_of_lt (lt_of_not_ge hij)
        apply flip_cancel i
        intro z
        rw [Rsite_flip _ _ _ _ (le_refl i.val),Rsite_flip _ _ _ _ hji]
        simp [Ne.symm he,neg_mul,smul_neg]
  ext ⟨i,b⟩ ⟨j,c⟩
  exact congrArg (fun A:Q2 => A b c) (hfina i j)

def shannon (p : Fin n→ℝ) : ℝ := ∑ i,Real.negMulLog (p i)

lemma half_log_split (x : ℝ) (_hx : 0≤x) :
    Real.negMulLog (x/2)+Real.negMulLog (x/2)=Real.negMulLog x+x*Real.log 2 := by
  by_cases hz:x=0
  · simp [hz,Real.negMulLog]
  · simp only [Real.negMulLog, Real.log_div hz (by norm_num : (2:ℝ)≠0)]
    ring

lemma diagonal_entropy (p : Fin n→ℝ) (hp : ∀i,0≤p i) (hp1 : ∑ i,p i=1) :
    entropyQ (QSpec.diag (fun k : Lab n => p k.1/2))=shannon p+Real.log 2 := by
  simp only [entropyQ,QSpec.diag,Fintype.sum_prod_type,Fintype.sum_bool,half_log_split _ (hp _)]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hp1,one_mul]
  rfl

lemma singletonPureDensity_psd (p : Fin n→ℝ) (f : Prog n s) (hp : ∀i,0≤p i) :
    (singletonPureDensity p f).PosSemidef := by
  rw [← amplitude_physical p f hp]
  exact Matrix.posSemidef_self_mul_conjTranspose _

lemma S_congr {k : Type*} [Fintype k] [DecidableEq k] {A B : Sq k}
    (he:A=B) (hA:A.IsHermitian) (hB:B.IsHermitian) : S hA=S hB := by
  subst B
  rfl

/-- The original spin-alignment entropy inequality for every finite number of qubit
sites, arbitrary one-erased-site distribution, arbitrary pure entangled retained
programs on all other sites plus any common spectator. Uses actual tensor states. -/
theorem singleton_white_pure (p : Fin n→ℝ) (f : Prog n s)
    (hp : ∀i,0≤p i) (hp1 : ∑i,p i=1) (hf : ∀ i,massV (f i)=1) :
    Real.log 2+shannon p/2 ≤ S (singletonPureDensity_psd p f hp).isHermitian := by
  obtain ⟨t,ht,hsym,hbal⟩ := QTree.choose_symmetric (rawAmp p f)
  let G := Graw p f
  let a := canonical (Graw_psd p f).isHermitian
  let d := QSpec.diag (fun k : Lab n => p k.1/2)
  let k (z : Bits n) := canonical (pair_psd t p f z).isHermitian
  have hh := twirl_entropy (fun _ : Bits n => weight n) (fun _=>by unfold weight; positivity)
    (weights_total n) (leafPair t p f) (Dlabel t) G (labelDiagonal p)
    k a d (fun z=>canonical_nonneg (pair_psd t p f z))
    (canonical_nonneg (Graw_psd p f)) (fun j=>div_nonneg (hp j.1) (by norm_num))
    (fun z=>by rw [Dlabel_h,Dlabel_sq t ht]) (fun z=>by rw [Dlabel_h,Dlabel_sq t ht])
    (pair_mean t ht p f) (twirled_blocks t ht p f hp hf)
    (pair_invariant t ht hsym p f) (labelDiagonal_fixed t ht p)
  have kk : Real.log 2 ≤ ∑ z : Bits n,weight n*entropyQ (k z) := by
    have h := Finset.sum_le_sum (fun z (_:z∈Finset.univ) =>
      mul_le_mul_of_nonneg_left (pair_entropy t ht hsym p f hbal hp hp1 hf z) (show 0≤weight n by unfold weight; positivity))
    have hsum : (∑ z : Bits n,weight n*Real.log 2)=Real.log 2 := by
      rw [← Finset.sum_mul,weights_total,one_mul]
    rw [hsum] at h
    exact h
  have hd : entropyQ d=shannon p+Real.log 2 := diagonal_entropy p hp hp1
  change entropyQ d+(∑ z : Bits n,weight n*entropyQ (k z))≤2*entropyQ a at hh
  rw [hd] at hh
  have he : entropyQ a=S (singletonPureDensity_psd p f hp).isHermitian := by
    change S (Matrix.posSemidef_conjTranspose_mul_self (amplitude p f)).isHermitian=_
    rw [gram_entropy]
    exact S_congr (amplitude_physical p f hp) _ _
  rw [← he]
  linarith

#print axioms singleton_white_pure
end
end SpinEntropy
