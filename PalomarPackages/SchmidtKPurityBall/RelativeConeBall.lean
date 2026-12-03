module
public import ObliqueWitnessMargin
public import SNkComplete

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B][DecidableEq K][DecidableEq A][DecidableEq B]

theorem projector_compression_form(P H:Matrix K K ℂ)(hp:P.IsHermitian)(z:K→ℂ):
    ses (P*H*P) z z=ses H (P*ᵥz) (P*ᵥz):=by
  unfold ses
  rw [Matrix.star_mulVec,hp.eq,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem compression_hermitian(P H:Matrix K K ℂ)(hp:P.IsHermitian)(hh:H.IsHermitian):
    (P*H*P).IsHermitian:=by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hp.eq,hh.eq,Matrix.mul_assoc]

theorem supported_adjoint(P H:Matrix K K ℂ)(hp:P.IsHermitian)(hh:H.IsHermitian)(hr:H*P=H):
    P*H=H:=by
  have t:=congrArg Matrix.conjTranspose hr
  rwa [Matrix.conjTranspose_mul,hp.eq,hh.eq] at t

theorem compression_pair(P H Y:Matrix K K ℂ)(hp:P.IsHermitian)(hy:Y.IsHermitian)(hyP:Y*P=Y):
    (P*H*P*Y).trace=(H*Y).trace:=by
  have e:P*Y=Y:=supported_adjoint P Y hp hy hyP
  calc
    _=(P*H*Y).trace:=by rw [Matrix.mul_assoc (P*H) P Y,e]
    _=(H*Y*P).trace:=by rw [Matrix.mul_assoc P H Y,Matrix.trace_mul_comm]
    _=_:=by rw [Matrix.mul_assoc H,hyP]

/-- Relative cone membership follows from the already-proved global
strict separator, so there is no need for a separate relative closure
or extension theorem. -/
theorem relative_margin_ball [Nonempty A][Nonempty B]{k:ℕ}(hk:1≤k)
    (P:Mat A B)(hp:P.IsHermitian)(hi:P*P=P)(c:ℝ)
    (hm:∀H:Mat A B,H.IsHermitian→H*P=H → relativeKPositive k P H→c*‖H‖≤H.trace.re)
    (Y:Mat A B)(hy:Y.IsHermitian)(hyP:Y*P=Y)(hnear:‖Y-P‖≤c):schmidtK k Y:=by
  by_contra hn
  obtain ⟨H,hh,hb,hsep⟩:=strict_kBP_separator hk hy hn
  let R:=P*H*P
  have hR:R.IsHermitian:=compression_hermitian P H hp hh
  have rP:R*P=R:=by unfold R;rw [Matrix.mul_assoc (P*H),hi]
  have hrel:relativeKPositive k P R:=by
    intro z hz hr
    rw [show R=P*H*P from rfl,projector_compression_form P H hp,hz]
    exact hb z hr
  have m:=hm R hR rP hrel
  have t:(R*Y).trace=(H*Y).trace:=compression_pair P H Y hp hy hyP
  have e:(R*(Y-P)).trace.re=(R*Y).trace.re-R.trace.re:=by
    rw [Matrix.mul_sub,rP,Matrix.trace_sub,Complex.sub_re]
  have b:=frob_pairing_bound R (Y-P) hR
  have b':|(R*(Y-P)).trace.re|≤‖R‖*c:=b.trans (mul_le_mul_of_nonneg_left hnear (norm_nonneg R))
  rw [e] at b'
  have b'' := (abs_le.mp b').1
  rw [t] at b''
  nlinarith

theorem schmidtOne_separable {Y:Mat A B}(h:schmidtK 1 Y):Separable Y:=by
  obtain ⟨N,w,z,hw,hz,hY⟩:=h
  have each(i:Fin N):∃a:A→ℂ,∃b:B→ℂ,z i=prodVec a b:=by
    obtain ⟨a,b,he⟩:=hz i
    exact ⟨a 0,b 0,by simpa [Fin.sum_univ_one] using he⟩
  choose a b hab using each
  refine ⟨N,w,a,b,hw,?_⟩
  rw [hY]
  apply sum_congr rfl
  intro i _
  rw [hab i]
  rfl

def entangledSeparableMargin(t:ℝ):ℝ:=
  (1/4:ℝ)^4*(t/2)/(52:ℝ)^8

theorem entangled_relative_separable_ball [Nonempty A][Nonempty B]
    (q:A×B→ℂ)(hq:mass q=1)(t:ℝ)(ht:0≤t)
    (hgap:((1-t) •(1:Matrix B B ℂ)-reducedB q).PosSemidef)
    (Y:Mat A B)(hy:Y.IsHermitian)(hY:Y*holeProj q=Y)
    (hd:‖Y-holeProj q‖≤entangledSeparableMargin t):Separable Y:=by
  apply schmidtOne_separable
  apply relative_margin_ball (k:=1) le_rfl (holeProj q) (holeProj_hermitian q) (holeProj_idem q hq)
    (entangledSeparableMargin t) _ Y hy hY hd
  intro H hh hs hrel
  have hP:relativeProductPositive q H:=by
    intro a b hz
    exact hrel _ (holeProj_fixed q _ hz) (rankK_prod 1 le_rfl a b)
  have m:=entangled_hole_witness_margin q hq t ht hgap H hh hs hP
  rw [←frob_sq_eFrob,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg H)] at m
  unfold entangledSeparableMargin
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [mul_comm ((52:ℝ)^8) H.trace.re] using m.2

end
end SchmidtCollar
#print axioms SchmidtCollar.relative_margin_ball
#print axioms SchmidtCollar.entangled_relative_separable_ball
