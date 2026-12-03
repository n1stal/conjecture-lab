module
public import SmallestWeightedSelection

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {K I:Type*}[Fintype K][Fintype I][DecidableEq K][DecidableEq I]

theorem hole_trace(Q:Matrix K I ℂ)(hq:Qᴴ*Q=1):
    (Q*Qᴴ).trace.re=(Fintype.card I:ℝ):=by
  rw [Matrix.trace_mul_comm,hq,Matrix.trace_one,Complex.natCast_re]
theorem comp_hole_trace(Q:Matrix K I ℂ)(hq:Qᴴ*Q=1):
    (orthoCompProj Q).trace.re=(Fintype.card K:ℝ)-(Fintype.card I:ℝ):=by
  unfold orthoCompProj
  rw [Matrix.trace_sub,Complex.sub_re,Matrix.trace_one,Complex.natCast_re,hole_trace Q hq]

theorem hole_distance_sq(X:Matrix K K ℂ)(hx:X.IsHermitian)
    (Q:Matrix K I ℂ)(hq:Qᴴ*Q=1):
    ‖X-orthoCompProj Q‖^2=‖X‖^2+(Fintype.card K:ℝ)-(Fintype.card I:ℝ)
      -2*X.trace.re+2*(X*(Q*Qᴴ)).trace.re:=by
  let S:=orthoCompProj Q
  have hs:S.IsHermitian:=orthoCompProj_hermitian Q
  have hi:S*S=S:=orthoCompProj_idem Q hq
  change ‖X-S‖^2=_
  rw [frob_sq_trace,(hx.sub hs).eq]
  have e:(X-S)*(X-S)=X*X-X*S-S*X+S:=by
    calc
      _=X*X-X*S-S*X+S*S:=by noncomm_ring
      _=_:=by rw [hi]
  rw [e,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub,Complex.add_re,Complex.sub_re,Complex.sub_re]
  have ex:(X*X).trace.re=‖X‖^2:=by rw [frob_sq_trace,hx.eq]
  have es:(S*X).trace=(X*S).trace:=Matrix.trace_mul_comm S X
  have t:(X*S).trace.re=X.trace.re-(X*(Q*Qᴴ)).trace.re:=by
    unfold S orthoCompProj
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re]
  rw [ex,es,t,comp_hole_trace Q hq]
  ring

theorem spec_trace_weights(U:unitary (Matrix K K ℂ))(f:K→ℝ)(W:Matrix K K ℂ):
    (specM U f*W).trace.re=
      ∑i,f i*(((U:Matrix K K ℂ)ᴴ*W*(U:Matrix K K ℂ)) i i).re:=by
  let M:Matrix K K ℂ:=U
  let Y:=Mᴴ*W*M
  change (M*diagonal (fun i=>(f i:ℂ))*Mᴴ*W).trace.re=∑i,f i*(Y i i).re
  have e:(M*diagonal (fun i=>(f i:ℂ))*Mᴴ*W).trace=(diagonal (fun i=>(f i:ℂ))*Y).trace:=by
    simp only [Matrix.mul_assoc,Y]
    rw [Matrix.trace_mul_comm M]
    simp only [Matrix.mul_assoc]
  rw [e,Matrix.trace,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp [Matrix.diag,Matrix.diagonal_mul,Complex.mul_re]

theorem unitary_hole_weights(U:unitary (Matrix K K ℂ))(Q:Matrix K I ℂ)(hq:Qᴴ*Q=1):
    let p (i:K):ℝ:=(((U:Matrix K K ℂ)ᴴ*(Q*Qᴴ)*(U:Matrix K K ℂ)) i i).re
    (∀i,0≤p i)∧(∀i,p i≤1)∧∑i,p i=(Fintype.card I:ℝ):=by
  let M:Matrix K K ℂ:=U
  let W:=Q*Qᴴ
  let V:=Mᴴ*W*M
  let p(i:K):ℝ:=(V i i).re
  have hp:W.PosSemidef:=Matrix.posSemidef_self_mul_conjTranspose Q
  have hv:V.PosSemidef:=hp.conjTranspose_mul_mul_same M
  have hc:(1-V).PosSemidef:=by
    have h:orthoCompProj Q=1-W:=rfl
    have hp':(Mᴴ*(orthoCompProj Q)*M).PosSemidef:=(orthoCompProj_psd Q hq).conjTranspose_mul_mul_same M
    have e:Mᴴ*(orthoCompProj Q)*M=1-V:=by
      rw [h,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,show Mᴴ*M=1 from U.property.1]
    rwa [e] at hp'
  change (∀i,0≤p i)∧(∀i,p i≤1)∧∑i,p i=(Fintype.card I:ℝ)
  refine ⟨fun i=>(Complex.nonneg_iff.mp (hv.diag_nonneg (i:=i))).1,?_,?_⟩
  · intro i
    have h:0≤((1-V) i i).re:=(Complex.nonneg_iff.mp (hc.diag_nonneg (i:=i))).1
    rw [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re] at h
    linarith
  · have t:V.trace=W.trace:=by unfold V;rw [Matrix.trace_mul_cycle,show M*Mᴴ=1 from U.property.2,Matrix.one_mul]
    change (∑i,(V i i).re)=_
    rw [←Complex.re_sum]
    change V.trace.re=_
    rw [t,hole_trace Q hq]

def holeIndicator(w:Finset K)(i:K):ℝ:=if i∈w then 1 else 0

theorem selected_column_projector (U:unitary (Matrix K K ℂ))(w:Finset K)(k:ℕ)(hw:w.card=k):
    ∃Q:Matrix K (Fin k) ℂ,Qᴴ*Q=1∧Q*Qᴴ=specM U (holeIndicator w):=by
  let M:Matrix K K ℂ:=U
  let e:Fin k≃w:=Fintype.equivOfCardEq (by simp [Fintype.card_coe,hw])
  let Q:Matrix K (Fin k) ℂ:=fun i j=>M i (e j).val
  refine ⟨Q,?_,?_⟩
  · ext i j
    change linf (fun a=>M a (e i).val) (fun a=>M a (e j).val)=_
    rw [isometry_col_inner M U.property.1,Matrix.one_apply]
    have ee:((e i).val=(e j).val)↔i=j:=by
      constructor
      · intro eq;exact e.injective (Subtype.ext eq)
      · rintro rfl;rfl
    simp only [ee]
  · ext a b
    unfold specM
    change (Q*Qᴴ) a b=(M*diagonal (fun i=>((holeIndicator w i):ℂ))*Mᴴ) a b
    simp only [Matrix.mul_diagonal,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Q]
    calc
      _=∑ j:w,M a j.val*conj (M b j.val):=e.sum_comp _
      _=∑j∈w,M a j*conj (M b j):=w.sum_coe_sort (fun j:K=>M a j*conj (M b j))
      _=∑j,(M a j*(holeIndicator w j:ℂ))*conj (M b j):=by
        have e0:(∑j∈w,M a j*conj (M b j))=∑j:K,if j∈w then M a j*conj (M b j) else 0:=by
          rw [←sum_filter]
          simp
        rw [e0]
        apply sum_congr rfl
        intro j _
        by_cases hj:j∈w <;> simp [holeIndicator,hj]
      _=∑j,(∑l,M a l*diagonal (fun i=>((holeIndicator w i):ℂ)) l j)*conj (M b j):=by
        apply sum_congr rfl
        intro j _
        simp [Matrix.diagonal_apply,mul_ite]

theorem complement_selected_spectral (U:unitary (Matrix K K ℂ))(w:Finset K)
    {k:ℕ}(Q:Matrix K (Fin k) ℂ)(hQ:Q*Qᴴ=specM U (holeIndicator w)):
    orthoCompProj Q=specM U (fun i=>if i∈w then 0 else 1):=by
  unfold orthoCompProj
  rw [hQ,←specM_one U,specM_sub]
  congr 1
  funext i
  by_cases hi:i∈w <;> simp [holeIndicator,hi]

/-- Exact nearest codimension-k projection using the k smallest
eigenvalues, including repeated eigenvalues and singular states. -/
theorem nearest_hole_projection (X:Matrix K K ℂ)(hx:X.IsHermitian)
    {k:ℕ}(Q:Matrix K (Fin k) ℂ)(hq:Qᴴ*Q=1)(hk:k≤Fintype.card K):
    ∃w:Finset K,∃R:Matrix K (Fin k) ℂ,w.card=k∧Rᴴ*R=1∧
      orthoCompProj R=specM hx.eigenvectorUnitary (fun i=>if i∈w then 0 else 1)∧
      ‖X-orthoCompProj R‖≤‖X-orthoCompProj Q‖:=by
  let U:=hx.eigenvectorUnitary
  let f:=hx.eigenvalues
  have hX:X=specM U f:=by
    simpa [specM,U,f,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hx.spectral_theorem
  obtain ⟨w,hw,hwc,horder⟩:=select_smallest f k univ (by simpa using hk)
  obtain ⟨R,hR,hRR⟩:=selected_column_projector U w k hwc
  refine ⟨w,R,hwc,hR,complement_selected_spectral U w R hRR,?_⟩
  let p(i:K):ℝ:=(((U:Matrix K K ℂ)ᴴ*(Q*Qᴴ)*(U:Matrix K K ℂ)) i i).re
  obtain ⟨hp,hp1,hpt⟩:=unitary_hole_weights U Q hq
  change ∑i,p i=(Fintype.card (Fin k):ℝ) at hpt
  rw [Fintype.card_fin,←hwc] at hpt
  have hwgt:=smallest_weighted_sum f p w (fun i hi j hj=>horder i hi j (mem_univ j) hj) hp hp1 hpt
  have t1:(X*(Q*Qᴴ)).trace.re=∑i,f i*p i:=by rw [hX,spec_trace_weights]
  have t2:(X*(R*Rᴴ)).trace.re=∑i∈w,f i:=by
    rw [hX,hRR,specM_mul,specM_trace]
    have e(i:K):f i*holeIndicator w i=(if i∈w then f i else 0):=by
      by_cases hi:i∈w <;> simp [holeIndicator,hi]
    simp_rw [e]
    rw [←sum_filter]
    simp
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hole_distance_sq X hx R hR,hole_distance_sq X hx Q hq,t1,t2]
  linarith
end
end SchmidtCollar
#print axioms SchmidtCollar.nearest_hole_projection
