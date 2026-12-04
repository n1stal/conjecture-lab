module
-- Reused from the same project's earlier exact A38 Rudin--Shapiro proof.

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- The genuine Rudin--Shapiro recurrences on consecutive coefficient
blocks; only indices below 2^r are used in evaluation. -/
def rsPair : ℕ→ (ℕ→ℝ)×(ℕ→ℝ)
  | 0 => (fun _=>1,fun _=>1)
  | r+1 =>
    let p := (rsPair r).1
    let q := (rsPair r).2
    (fun j=>if j<2^r then p j else q (j-2^r),
      fun j=>if j<2^r then p j else -q (j-2^r))

lemma rsPair_sign (r j:ℕ):
    (((rsPair r).1 j=1)∨((rsPair r).1 j= -1)) ∧
      (((rsPair r).2 j=1)∨((rsPair r).2 j= -1)) := by
  induction r generalizing j with
  | zero => simp [rsPair]
  | succ r ih =>
    by_cases hj:j<2^r
    · simp only [rsPair,ite_eq_left hj]
      exact ⟨(ih j).1,(ih j).1⟩
    · simp only [rsPair,ite_eq_right hj]
      rcases (ih (j-2^r)).2 with h|h <;> simp [h]

def rsScale (r:ℕ):ℝ := (rsPair r).1 (2^r-1)

/-- A global sign is harmless to the bound and also permits a positive
last coefficient if desired by the phase construction. -/
def rs (r:ℕ)(k:Fin (2^r)):ℝ := rsScale r * (rsPair r).1 k.val

lemma rsScale_sign (r:ℕ):rsScale r=1∨rsScale r= -1 := (rsPair_sign r _).1

lemma rs_sign (r:ℕ)(k:Fin (2^r)):rs r k=1∨rs r k= -1 := by
  rcases rsScale_sign r with hs|hs <;>
    rcases (rsPair_sign r k.val).1 with h|h <;> simp [rs,hs,h]

lemma rs_last (r:ℕ):rs r ⟨2^r-1,Nat.sub_lt (by positivity) (by decide)⟩=1 := by
  change rsScale r*rsScale r=1
  rcases rsScale_sign r with h|h <;> simp [h]

def rsPpoly (r:ℕ)(z:ℂ):ℂ := ∑ j ∈ Finset.range (2^r),((rsPair r).1 j:ℂ)*z^j

def rsQpoly (r:ℕ)(z:ℂ):ℂ := ∑ j ∈ Finset.range (2^r),((rsPair r).2 j:ℂ)*z^j

/-- Exact concatenation of two adjacent coefficient blocks. -/
lemma combined_poly (N:ℕ)(p q:ℕ→ℝ)(ε:ℝ)(z:ℂ):
    (∑ j ∈ Finset.range (N+N),((if j<N then p j else ε*q (j-N):ℝ):ℂ)*z^j)=
      (∑ j ∈ Finset.range N,(p j:ℂ)*z^j)+
        (ε:ℂ)*z^N*(∑ j ∈ Finset.range N,(q j:ℂ)*z^j) := by
  rw [Finset.sum_range_add]
  have h₀ : (∑ j ∈ Finset.range N,((if j<N then p j else ε*q (j-N):ℝ):ℂ)*z^j)=
      ∑ j ∈ Finset.range N,(p j:ℂ)*z^j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [ite_eq_left (Finset.mem_range.mp hj)]
  have h₁ : (∑ j ∈ Finset.range N,((if N+j<N then p (N+j) else ε*q (N+j-N):ℝ):ℂ)*z^(N+j))=
      (ε:ℂ)*z^N*(∑ j ∈ Finset.range N,(q j:ℂ)*z^j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ite_eq_right (by omega : ¬N+j<N),Nat.add_sub_cancel_left,Complex.ofReal_mul,pow_add]
    ring
  rw [h₀,h₁]

lemma rsPpoly_succ (r:ℕ)(z:ℂ):
    rsPpoly (r+1) z=rsPpoly r z+z^(2^r)*rsQpoly r z := by
  unfold rsPpoly rsQpoly
  rw [show (2:ℕ)^(r+1)=2^r+2^r by rw [pow_succ];omega]
  simpa only [rsPair,one_mul,Complex.ofReal_one] using
    combined_poly (2^r) (rsPair r).1 (rsPair r).2 1 z

lemma rsQpoly_succ (r:ℕ)(z:ℂ):
    rsQpoly (r+1) z=rsPpoly r z-z^(2^r)*rsQpoly r z := by
  unfold rsPpoly rsQpoly
  rw [show (2:ℕ)^(r+1)=2^r+2^r by rw [pow_succ];omega]
  simpa only [rsPair,neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,sub_eq_add_neg] using
    combined_poly (2^r) (rsPair r).1 (rsPair r).2 (-1) z

lemma complex_parallelogram (z w:ℂ):
    ‖z+w‖^2+‖z-w‖^2=2*(‖z‖^2+‖w‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]
  ring

/-- The exact energy identity, not a numerically tested cancellation. -/
lemma rs_energy (r:ℕ)(z:ℂ)(hz:‖z‖=1):
    ‖rsPpoly r z‖^2+‖rsQpoly r z‖^2=2*(2:ℝ)^r := by
  induction r with
  | zero => norm_num [rsPpoly,rsQpoly,rsPair]
  | succ r ih =>
    rw [rsPpoly_succ,rsQpoly_succ,complex_parallelogram,norm_mul,norm_pow,hz,one_pow,one_mul,ih,pow_succ]
    ring

lemma rsPpoly_bound (r:ℕ)(z:ℂ)(hz:‖z‖=1):
    ‖rsPpoly r z‖≤Real.sqrt (2*(2:ℝ)^r) := by
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  nlinarith [rs_energy r z hz,sq_nonneg ‖rsQpoly r z‖]

lemma rs_poly_eq (r:ℕ)(z:ℂ):
    (∑ k:Fin (2^r),(rs r k:ℂ)*z^k.val)=(rsScale r:ℂ)*rsPpoly r z := by
  unfold rs rsPpoly
  rw [Finset.mul_sum]
  simp only [Complex.ofReal_mul,mul_assoc]
  exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>(rsScale r:ℂ)*(((rsPair r).1 i:ℂ)*z^i)) (2^r)

lemma rs_scale_norm (r:ℕ):‖(rsScale r:ℂ)‖=1 := by
  rcases rsScale_sign r with h|h <;> simp [h]

lemma rs_bound_unit (r:ℕ)(z:ℂ)(hz:‖z‖=1):
    ‖∑ k:Fin (2^r),(rs r k:ℂ)*z^k.val‖≤Real.sqrt (2*(2:ℝ)^r) := by
  rw [rs_poly_eq,norm_mul,rs_scale_norm,one_mul]
  exact rsPpoly_bound r z hz

lemma exp_pow_phase (t:ℝ)(k:ℕ):
    Complex.exp (Complex.I*((k:ℝ):ℂ)*(t:ℂ))=(Complex.exp (Complex.I*(t:ℂ)))^k := by
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Exact uniform complex trigonometric estimate on the full real line. -/
theorem rs_bound (r:ℕ)(t:ℝ):
    ‖∑ k:Fin (2^r),(rs r k:ℂ)*Complex.exp (Complex.I*((k.val:ℝ):ℂ)*(t:ℂ))‖≤
      Real.sqrt (2*(2:ℝ)^r) := by
  simp_rw [exp_pow_phase]
  exact rs_bound_unit r _ (Complex.norm_exp_I_mul_ofReal t)

lemma realpart_sum {ι:Type*}(s:Finset ι)(f:ι→ℂ):
    (∑ i ∈ s,f i).re=∑ i ∈ s,(f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,Complex.add_re,ih]

/-- The shifted cosine polynomial needed for carriers at (k+1)L:
choose t=L*angle and δ=L*angle. -/
theorem rs_cos_bound_shift (r:ℕ)(t δ:ℝ):
    |∑ k:Fin (2^r),rs r k*Real.cos ((k.val:ℝ)*t+δ)|≤Real.sqrt (2*(2:ℝ)^r) := by
  let z:=Complex.exp (Complex.I*(t:ℂ))
  let u:=Complex.exp (Complex.I*(δ:ℂ))
  let S:=∑ k:Fin (2^r),(rs r k:ℂ)*z^k.val
  have hz:‖z‖=1 := Complex.norm_exp_I_mul_ofReal t
  have hu:‖u‖=1 := Complex.norm_exp_I_mul_ofReal δ
  have hphase (k:ℕ):u*z^k=Complex.exp ((((k:ℝ)*t+δ:ℝ):ℂ)*Complex.I) := by
    dsimp [u,z]
    rw [←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    push_cast
    ring
  have he : (∑ k:Fin (2^r),rs r k*Real.cos ((k.val:ℝ)*t+δ))=(u*S).re := by
    dsimp [S]
    rw [Finset.mul_sum,realpart_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show u*((rs r k:ℂ)*z^k.val)=(rs r k:ℂ)*(u*z^k.val) by ring,hphase,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
    ring
  rw [he]
  calc
    _ ≤ ‖u*S‖:=Complex.abs_re_le_norm _
    _ = ‖S‖:=by rw [norm_mul,hu,one_mul]
    _ ≤ _:=rs_bound_unit r z hz

#print axioms rs_sign
#print axioms rs_last
#print axioms rs_energy
#print axioms rs_bound
#print axioms rs_cos_bound_shift
end BaxterNLFT
end
