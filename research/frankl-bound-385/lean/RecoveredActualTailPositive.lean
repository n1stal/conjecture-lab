import RecoveredClosedTail
import RecoveredOneSided
noncomputable section
open Real FranklEntropy
open scoped BigOperators
namespace FranklRecovery.Verified
open Scalar Features NativeTail OneSided
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000

theorem point_defect_nonneg {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
  0≤entropyDefect x y:=by
  rcases x0.eq_or_lt with h|h
  · subst x;simp [entropyDefect]
  rcases x1.eq_or_lt with h'|h'
  · subst x;simp [entropyDefect]
  rcases y0.eq_or_lt with h''|h''
  · subst y;simp [entropyDefect]
  rcases y1.eq_or_lt with hh|hh
  · subst y;simp [entropyDefect]
  rw [entropyDefect_eq_gram h h'']
  exact mul_nonneg (mul_nonneg h.le h''.le) (gramK_nonneg h h' h'' hh)

theorem profile_defect_nonneg {A:Type}[Fintype A](R:Law A)(x:A→ℝ)
    (h0:∀a,0≤x a)(h1:∀a,x a≤1):0≤(actualProfile R x).defect:=
  Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>
    mul_nonneg (mul_nonneg (R.nonneg a) (R.nonneg b))
      (point_defect_nonneg (h0 a) (h1 a) (h0 b) (h1 b))))

/-- Every genuine low-entropy coordinate has nonnegative contribution, with
strict surplus unless its conditional entropy vanishes. No regularization. -/
theorem native_tail_positive {Ω U V:Type}[Fintype Ω][Fintype U][Fintype V]
    (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(d:Ω→V)(e:U→V)(he:d=e∘u)
    (hs:s0-eps≤(push P x).mass false)(low:posteriorMoment P x u binEntropy≤z0):
    let X:=actualProfile (push P u) (localProb P x u)
    X.e/25000≤lam*((2*X.s-1)*X.e-X.defect)+mu*(Q*X.p^2-X.defect-2*(m-X.s)*X.e)+
      Atrace P x u d-m*X.e:=by
  dsimp only
  let R:=push P u
  let b:=localProb P x u
  let X:=actualProfile R b
  have h0(i:U):0≤b i:=(localProb_bounds P x u i).1
  have h1(i:U):b i≤1:=(localProb_bounds P x u i).2
  have sx:X.s=(push P x).mass false:=posteriorMoment_mean P x u
  have e0:0≤X.e:=(actual_entropy_bounds R b h0 h1).1
  have d0:0≤X.defect:=profile_defect_nonneg R b h0 h1
  have db:X.defect≤(X.s/4+7/25*X.e)*X.e:=tail_defect U R b h0 h1
    (fun y y0 y1=>(gate y y0 y1).2.1)
  have p:=income P x u d e he low
  have dmono:=mul_le_mul_of_nonneg_right (income_mono hs (mass_le_one _ _)) d0
  exact tail_positive_onesided X _ (sx.ge.trans' hs) ⟨e0,low⟩ ⟨d0,db⟩ (dmono.trans p)

#print axioms native_tail_positive
end FranklRecovery.Verified

