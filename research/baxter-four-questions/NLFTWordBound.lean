module
public import NLFTLaurent

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Coefficientwise absolute majorant in the actual convolution ring. -/
def absLaurent (p:Laurent):Laurent :=
  ∑ k ∈ supp p,mono k (‖coef p k‖:ℂ)

@[simp] lemma absLaurent_coef (p:Laurent)(k:ℤ):
    coef (absLaurent p) k=(‖coef p k‖:ℂ) := by
  unfold absLaurent
  rw [coef_sum]
  simp_rw [coef_mono]
  classical
  by_cases hk:k∈supp p
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hne;rw [ite_eq_right hne]
    · intro hn;exact (hn hk).elim
  · rw [coef_eq_zero_of_notMem hk,norm_zero,Complex.ofReal_zero]
    apply Finset.sum_eq_zero
    intro j hj
    rw [ite_eq_right (by intro h;subst j;exact hk hj)]

lemma absLaurent_support (p:Laurent):supp (absLaurent p)=supp p := by
  ext k
  simp [mem_supp_iff]

@[simp] lemma Wnorm_absLaurent (p:Laurent):Wnorm (absLaurent p)=Wnorm p := by
  unfold Wnorm
  rw [absLaurent_support]
  simp_rw [absLaurent_coef,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

/-- A genuine coefficientwise real nonnegative Laurent polynomial. -/
def PosCoef (p:Laurent):Prop:=∀ k:ℤ,coef p k=((coef p k).re:ℂ) ∧ 0≤(coef p k).re

structure Major (p q:Laurent):Prop where
  positive : PosCoef q
  bound : ∀ k:ℤ,‖coef p k‖≤(coef q k).re

lemma absLaurent_positive (p:Laurent):PosCoef (absLaurent p):=by
  intro k
  rw [absLaurent_coef,Complex.ofReal_re]
  exact ⟨rfl,norm_nonneg _⟩

lemma major_abs (p:Laurent):Major p (absLaurent p) :=
  ⟨absLaurent_positive p,fun k=>by rw [absLaurent_coef,Complex.ofReal_re]⟩

lemma posCoef_one:PosCoef (1:Laurent) := by
  intro k
  by_cases h:(0:ℤ)=k <;> simp [h]

lemma major_one:Major (1:Laurent) 1 := by
  refine ⟨posCoef_one,?_⟩
  intro k
  by_cases h:(0:ℤ)=k <;> simp [h]

lemma posCoef_mul_eq (p q:Laurent)(hp:PosCoef p)(hq:PosCoef q)(k:ℤ):
    coef (p*q) k=((∑ i ∈ supp p,(coef p i).re*(coef q (k-i)).re:ℝ):ℂ) := by
  rw [coef_mul_left,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.ofReal_mul,←(hp i).1,←(hq (k-i)).1]

lemma posCoef_mul (p q:Laurent)(hp:PosCoef p)(hq:PosCoef q):PosCoef (p*q) := by
  intro k
  rw [posCoef_mul_eq p q hp hq k,Complex.ofReal_re]
  refine ⟨rfl,?_⟩
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hp i).2 (hq (k-i)).2

lemma major_support {p q:Laurent}(h:Major p q):supp p⊆supp q := by
  intro k hk
  by_contra hn
  have he:=coef_eq_zero_of_notMem hn
  have hh:=h.bound k
  rw [he,Complex.zero_re] at hh
  exact (mem_supp_iff _ _).mp hk (norm_le_zero_iff.mp hh)

/-- Ignoring phase cancellation is an exact order bound under
convolution; it is not a numerical coefficient estimate. -/
lemma major_mul {p q r s:Laurent}(hp:Major p q)(hr:Major r s):
    Major (p*r) (q*s) := by
  refine ⟨posCoef_mul _ _ hp.positive hr.positive,?_⟩
  intro k
  rw [coef_mul_left, posCoef_mul_eq q s hp.positive hr.positive,Complex.ofReal_re]
  calc
    _ ≤ ∑ i ∈ supp p,‖coef p i * coef r (k-i)‖:=norm_sum_le _ _
    _ ≤ ∑ i ∈ supp p,(coef q i).re*(coef s (k-i)).re := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul (hp.bound i) (hr.bound (k-i)) (norm_nonneg _) (hp.positive i).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (major_support hp)
      (fun i hi hj=>mul_nonneg (hp.positive i).2 (hr.positive (k-i)).2)

lemma major_project {p q:Laurent}(h:Major p q)(P:ℤ→Prop):Major (project P p) q := by
  refine ⟨h.positive,?_⟩
  intro k
  classical
  by_cases hk:P k
  · rw [coef_project,ite_eq_left hk];exact h.bound k
  · rw [coef_project,ite_eq_right hk,norm_zero];exact (h.positive k).2

lemma posCoef_reflect {p:Laurent}(h:PosCoef p):PosCoef (reflect p) := by
  intro k
  rw [coef_reflect,(h (-k)).1,show star ((coef p (-k)).re:ℂ)=((coef p (-k)).re:ℂ) by simp,Complex.ofReal_re]
  exact ⟨rfl,(h (-k)).2⟩

lemma major_reflect {p q:Laurent}(h:Major p q):Major (reflect p) (reflect q) := by
  refine ⟨posCoef_reflect h.positive,?_⟩
  intro k
  rw [coef_reflect,coef_reflect,norm_star,(h.positive (-k)).1,
    show star ((coef q (-k)).re:ℂ)=((coef q (-k)).re:ℂ) by simp,Complex.ofReal_re]
  exact h.bound (-k)

/-- Actual right-tail operator from the Riemann--Hilbert identity. -/
def finiteK (b:Laurent)(n:ℤ)(u:Laurent):Laurent :=
  project (fun j=>0≤j) (reflect b*project (fun j=>n<j) (b*u))

def finiteIter (b:Laurent)(n:ℤ):ℕ→Laurent
  | 0=>1
  | r+1=>finiteK b n (finiteIter b n r)

lemma finiteIter_major (b:Laurent)(n:ℤ)(r:ℕ):
    Major (finiteIter b n r) ((reflect (absLaurent b)*absLaurent b)^r) := by
  induction r with
  | zero => simpa [finiteIter] using major_one
  | succ r ih =>
    have h₁:=major_mul (major_abs b) ih
    have h₂:=major_project h₁ (fun j=>n<j)
    have h₃:=major_mul (major_reflect (major_abs b)) h₂
    have h₄:=major_project h₃ (fun j=>0≤j)
    have he:reflect (absLaurent b)*(absLaurent b*(reflect (absLaurent b)*absLaurent b)^r)=
      (reflect (absLaurent b)*absLaurent b)^(r+1) := by rw [pow_succ'];ring
    rw [he] at h₄
    exact h₄

lemma Wnorm_pow_le (p:Laurent)(r:ℕ):Wnorm (p^r)≤Wnorm p^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ]
    exact (Wnorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (Wnorm_nonneg _))

lemma sum_norm_coeff_le (p:Laurent)(S:Finset ℤ):
    (∑ i ∈ S,‖coef p i‖)≤Wnorm p := by
  classical
  have h:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i:ℤ=>‖coef p i‖)
    (Finset.subset_union_left (s₁:=S) (s₂:=supp p)) (fun i hi hj=>norm_nonneg _)
  rw [←Wnorm_on_superset p (S∪supp p) Finset.subset_union_right] at h
  exact h

/-- One common convolution envelope counts each output frequency once.
In particular the n-dependent projections do not cost a second sum or
an additional constant. This is the exact unit-radius mechanism. -/
theorem finite_neumann_word_bound (b:Laurent)(S:Finset ℤ)(r:ℕ):
    (∑ n ∈ S,‖coef (b*finiteIter b n r) n‖)≤Wnorm b^(2*r+1) := by
  let P:=absLaurent b
  let Q:=P*(reflect P*P)^r
  have hpoint:∀n:ℤ,‖coef (b*finiteIter b n r) n‖≤‖coef Q n‖ := by
    intro n
    have H:=major_mul (major_abs b) (finiteIter_major b n r)
    exact (H.bound n).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  calc
    _ ≤ ∑ n ∈ S,‖coef Q n‖:=Finset.sum_le_sum (fun n hn=>hpoint n)
    _ ≤ Wnorm Q:=sum_norm_coeff_le _ _
    _ ≤ Wnorm P*Wnorm (reflect P*P)^r := by
      exact (Wnorm_mul _ _).trans (mul_le_mul_of_nonneg_left (Wnorm_pow_le _ _) (Wnorm_nonneg _))
    _ ≤ Wnorm P*(Wnorm P*Wnorm P)^r := by
      apply mul_le_mul_of_nonneg_left _ (Wnorm_nonneg _)
      have h:=Wnorm_mul (reflect P) P
      rw [Wnorm_reflect] at h
      exact pow_le_pow_left₀ (Wnorm_nonneg _) h _
    _ = _ := by
      dsimp [P]
      rw [Wnorm_absLaurent,pow_succ,pow_mul,pow_two,mul_comm]

#print axioms major_mul
#print axioms finiteIter_major
#print axioms finite_neumann_word_bound
end BaxterNLFT
end
