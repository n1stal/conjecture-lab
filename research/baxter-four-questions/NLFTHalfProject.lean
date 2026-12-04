module
public import NLFTDFT
public import NLFTWordBound
public import NLFTAntiEval
public import Mathlib.Data.Int.Interval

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

/-- Exterior half-Riesz projection: strictly negative frequencies and
half the constant. Its adjoint reflection completes a real symbol. -/
def halfNeg (p:Laurent):Laurent :=
  project (fun j=>j<0) p+scalar (coef p 0/2)

lemma halfNeg_coef (p:Laurent)(j:ℤ):
    coef (halfNeg p) j=if j<0 then coef p j else if j=0 then coef p 0/2 else 0 := by
  unfold halfNeg scalar
  rw [coef_add,coef_project,coef_mono]
  by_cases h:j<0
  · have hn:(0:ℤ)≠j:=by omega
    simp [h,hn]
  · by_cases hz:j=0 <;> simp [h,hz,eq_comm]

@[simp] lemma halfNeg_zero:halfNeg 0=0:=by
  apply laurent_ext;intro j;rw [halfNeg_coef];simp

lemma halfNeg_add (p q:Laurent):halfNeg (p+q)=halfNeg p+halfNeg q := by
  apply laurent_ext
  intro j
  rw [coef_add,halfNeg_coef,halfNeg_coef,halfNeg_coef]
  split_ifs <;> simp [coef_add] <;> ring

lemma halfNeg_sub (p q:Laurent):halfNeg (p-q)=halfNeg p-halfNeg q := by
  apply laurent_ext
  intro j
  rw [coef_sub,halfNeg_coef,halfNeg_coef,halfNeg_coef]
  split_ifs <;> simp [coef_sub] <;> ring

lemma halfNeg_scalar (c:ℂ)(p:Laurent):halfNeg (scalar c*p)=scalar c*halfNeg p := by
  apply laurent_ext
  intro j
  rw [coef_scalar_mul,halfNeg_coef,halfNeg_coef]
  split_ifs <;> simp <;> ring

lemma halfNeg_nonpos (p:Laurent):
    HasSupport (halfNeg p) (fun j=>j≤0) := by
  intro j hj
  by_contra h
  exact (mem_supp_iff _ _).mp hj (by rw [halfNeg_coef];simp [show ¬j<0 by omega,show j≠0 by omega])

lemma halfNeg_support {p:Laurent}{P:ℤ→Prop}(hp:HasSupport p P)
    (h0:P 0):
    HasSupport (halfNeg p) (fun j=>P j ∧ j≤0) := by
  intro j hj
  have hn:=halfNeg_nonpos p j hj
  refine ⟨?_,hn⟩
  by_cases hz:j=0
  · simpa [hz] using h0
  · have hh:j<0:=by omega
    apply hp j
    apply (mem_supp_iff _ _).mpr
    intro h
    exact (mem_supp_iff _ _).mp hj (by rw [halfNeg_coef,ite_eq_left hh,h])

/-- Exact complementary half projection on Hermitian Fourier symbols. -/
theorem halfNeg_complete (p:Laurent)(hp:reflect p=p):
    halfNeg p+reflect (halfNeg p)=p := by
  have hr (j:ℤ):star (coef p (-j))=coef p j := by rw [←coef_reflect,hp]
  apply laurent_ext
  intro j
  rw [coef_add,coef_reflect,halfNeg_coef,halfNeg_coef]
  rcases lt_trichotomy j 0 with hj|hj|hj
  · rw [ite_eq_left hj,ite_eq_right (by omega),ite_eq_right (by omega),star_zero,add_zero]
  · subst j
    change coef p 0/2+star (coef p 0/2)=coef p 0
    have h:star (coef p 0)=coef p 0:=by simpa using hr 0
    have hdiv:star (coef p 0/2)=coef p 0/2 := by
      change (starRingEnd ℂ) (coef p 0/2)=_
      rw [map_div₀]
      change star (coef p 0)/(starRingEnd ℂ) (2:ℂ)=_
      rw [h,map_ofNat]
    rw [hdiv]
    ring
  · have hlt:-j<0:=by omega
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hlt,zero_add,hr]

lemma halfNeg_pos {p:Laurent}(h:PosCoef p):PosCoef (halfNeg p) := by
  intro j
  rw [halfNeg_coef]
  rcases lt_trichotomy j 0 with hj|hj|hj
  · rw [ite_eq_left hj];exact h j
  · subst j
    change coef p 0/2=((coef p 0/2).re:ℂ) ∧ 0≤(coef p 0/2).re
    rw [(h 0).1,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,←Complex.ofReal_div,Complex.ofReal_re]
    exact ⟨rfl,div_nonneg (h 0).2 (by norm_num)⟩
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    simp

lemma major_halfNeg {p q:Laurent}(h:Major p q):Major (halfNeg p) q := by
  refine ⟨h.positive,?_⟩
  intro j
  rw [halfNeg_coef]
  rcases lt_trichotomy j 0 with hj|hj|hj
  · rw [ite_eq_left hj];exact h.bound j
  · subst j
    change ‖coef p 0/2‖≤(coef q 0).re
    rw [norm_div,Complex.norm_ofNat]
    have H:=h.bound 0
    linarith [norm_nonneg (coef p 0)]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),norm_zero]
    exact (h.positive j).2

def Band (D:ℕ)(p:Laurent):Prop:=
  HasSupport p (fun j=> -(D:ℤ)≤j ∧ j≤(D:ℤ))
def AntiBand (D:ℕ)(p:Laurent):Prop:=
  HasSupport p (fun j=> -(D:ℤ)≤j ∧ j≤0)
def CircleBound (p:Laurent)(B:ℝ):Prop:=
  ∀ z:ℂ,∀ hz:‖z‖=1,‖evalL p z (norm_one_ne_zero hz)‖≤B

lemma antiBand_to_band {D:ℕ}{p:Laurent}(h:AntiBand D p):Band D p:=by
  intro j hj
  have H:=h j hj
  exact ⟨H.1,by omega⟩

lemma halfNeg_band {D:ℕ}{p:Laurent}(h:Band D p):AntiBand D (halfNeg p) := by
  have H:=halfNeg_support h (by omega : -(D:ℤ)≤0 ∧ (0:ℤ)≤D)
  intro j hj
  exact ⟨(H j hj).1.1,(H j hj).2⟩

lemma antiBand_reflect_mul {D:ℕ}{p q:Laurent}(hp:AntiBand D p)(hq:AntiBand D q):
    Band D (p*reflect q) :=
  support_mul hp (support_reflect hq) (fun i j hi hj=>by omega)

lemma band_sub {D:ℕ}{p q:Laurent}(hp:Band D p)(hq:Band D q):Band D (p-q):=support_sub hp hq
lemma antiBand_add {D:ℕ}{p q:Laurent}(hp:AntiBand D p)(hq:AntiBand D q):AntiBand D (p+q):=support_add hp hq
lemma antiBand_sub {D:ℕ}{p q:Laurent}(hp:AntiBand D p)(hq:AntiBand D q):AntiBand D (p-q):=support_sub hp hq
lemma antiBand_zero (D:ℕ):AntiBand D (0:Laurent):=support_zero _
lemma antiBand_one (D:ℕ):AntiBand D (1:Laurent):=support_one _ (by omega)

lemma circle_zero:CircleBound (0:Laurent) 0:=by intro z hz;simp
lemma circle_one:CircleBound (1:Laurent) 1:=by intro z hz;simp
lemma circle_nonneg {p:Laurent}{B:ℝ}(h:CircleBound p B):0≤B:=(norm_nonneg _).trans (h 1 (by simp))
lemma circle_weaken {p:Laurent}{B C:ℝ}(h:CircleBound p B)(hc:B≤C):CircleBound p C:=
  fun z hz=>(h z hz).trans hc
lemma circle_add {p q:Laurent}{B C:ℝ}(hp:CircleBound p B)(hq:CircleBound q C):CircleBound (p+q) (B+C) := by
  intro z hz
  rw [eval_add]
  exact (norm_add_le _ _).trans (add_le_add (hp z hz) (hq z hz))
lemma circle_sub {p q:Laurent}{B C:ℝ}(hp:CircleBound p B)(hq:CircleBound q C):CircleBound (p-q) (B+C) := by
  intro z hz
  rw [eval_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hp z hz) (hq z hz))
lemma circle_mul {p q:Laurent}{B C:ℝ}(hp:CircleBound p B)(hq:CircleBound q C):CircleBound (p*q) (B*C) := by
  intro z hz
  rw [eval_mul,norm_mul]
  exact mul_le_mul (hp z hz) (hq z hz) (norm_nonneg _) (circle_nonneg hp)
lemma circle_reflect {p:Laurent}{B:ℝ}(hp:CircleBound p B):CircleBound (reflect p) B := by
  intro z hz
  rw [eval_reflect p z hz,norm_star]
  exact hp z hz
lemma circle_scalar (c:ℂ){p:Laurent}{B:ℝ}(hp:CircleBound p B):CircleBound (scalar c*p) (‖c‖*B) := by
  intro z hz
  rw [eval_mul,eval_scalar,norm_mul]
  exact mul_le_mul_of_nonneg_left (hp z hz) (norm_nonneg _)
lemma circle_neg {p:Laurent}{B:ℝ}(hp:CircleBound p B):CircleBound (-p) B:=by intro z hz;rw [eval_neg,norm_neg];exact hp z hz

lemma circle_pow {p:Laurent}{B:ℝ}(hp:CircleBound p B)(n:ℕ):CircleBound (p^n) (B^n) := by
  induction n with
  | zero => simpa using circle_one
  | succ n ih => rw [pow_succ,pow_succ];exact circle_mul ih hp

lemma band_support_card {p:Laurent}{D:ℕ}(h:Band D p):(supp p).card≤2*D+1 := by
  calc
    _ ≤ (Finset.Icc (-(D:ℤ)) (D:ℤ)).card:=Finset.card_le_card (fun j hj=>Finset.mem_Icc.mpr (h j hj))
    _ = _:=by rw [Int.card_Icc];omega

lemma antiBand_support_card {p:Laurent}{D:ℕ}(h:AntiBand D p):(supp p).card≤D+1 := by
  calc
    _ ≤ (Finset.Icc (-(D:ℤ)) 0).card:=Finset.card_le_card (fun j hj=>Finset.mem_Icc.mpr (h j hj))
    _ = _:=by rw [Int.card_Icc];omega

theorem circle_Wnorm_le {p:Laurent}{B:ℝ}(h:CircleBound p B):Wnorm p≤((supp p).card:ℝ)*B := by
  unfold Wnorm
  calc
    _ ≤ ∑ _k ∈ supp p,B:=Finset.sum_le_sum (fun k hk=>coef_le_circle p B h k)
    _ = _:=by simp [nsmul_eq_mul]

lemma antiBand_pow {D:ℕ}{p:Laurent}(h:AntiBand D p)(n:ℕ):AntiBand (D*n) (p^n) := by
  induction n with
  | zero => rw [Nat.mul_zero,pow_zero];exact antiBand_one 0
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ]
    exact support_mul ih h (fun i j hi hj=>by push_cast at *;omega)

theorem antiBand_power_norm {D:ℕ}{p:Laurent}{B:ℝ}(hp:AntiBand D p)(hB:CircleBound p B)(n:ℕ):
    Wnorm (p^n)≤((D*n+1:ℕ):ℝ)*B^n :=
  (circle_Wnorm_le (circle_pow hB n)).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast antiBand_support_card (antiBand_pow hp n)) (pow_nonneg (circle_nonneg hB) _))

#print axioms halfNeg_complete
#print axioms halfNeg_band
#print axioms antiBand_power_norm
end BaxterNLFT
end
