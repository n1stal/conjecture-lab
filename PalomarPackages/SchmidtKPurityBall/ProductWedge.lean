module
public import EuclideanPhysicalNorm

@[expose] public section
open Finset Matrix Complex PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {K J A B:Type*}[Fintype K][Fintype J][Fintype A][Fintype B]
  [DecidableEq K][DecidableEq J][DecidableEq A][DecidableEq B]

theorem eNorm_reindex(e:J≃K)(v:K→ℂ):eNorm (v∘e)=eNorm v:=by
  have h:(∑ j:J,normSq (v (e j)))=(∑ i:K,normSq (v i)):=
    Fintype.sum_equiv e (fun j=>normSq (v (e j))) (fun i=>normSq (v i)) (fun _=>rfl)
  have hs:eNorm (v∘e)^2=eNorm v^2:=by
    rw [eNorm_sq,eNorm_sq]
    exact h
  exact ((sq_le_sq₀ (eNorm_nonneg _) (eNorm_nonneg _)).mp hs.le).antisymm
    ((sq_le_sq₀ (eNorm_nonneg _) (eNorm_nonneg _)).mp hs.ge)

def bobCross : ((A×B)×(A×B))≃((A×B)×(A×B)) where
  toFun p:=((p.1.1,p.2.2),(p.2.1,p.1.2))
  invFun p:=((p.1.1,p.2.2),(p.2.1,p.1.2))
  left_inv p:=by rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩;rfl
  right_inv p:=by rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩;rfl
def crossWedge (v:A×B→ℂ):((A×B)×(A×B))→ℂ:=
  prodVec v v-(prodVec v v)∘bobCross
theorem crossWedge_product(a:A→ℂ)(b:B→ℂ):crossWedge (prodVec a b)=0:=by
  funext ⟨⟨i,j⟩,⟨k,l⟩⟩
  simp [crossWedge,bobCross,prodVec]
  ring

theorem eNorm_outer_sub(v w:K→ℂ):
    eNorm (prodVec v v-prodVec w w)≤(eNorm v+eNorm w)*eNorm (v-w):=by
  rw [show prodVec v v-prodVec w w=prodVec (v-w) v+prodVec w (v-w) by
    funext ⟨i,j⟩;simp [prodVec];ring]
  calc
    _ ≤ eNorm (prodVec (v-w) v)+eNorm (prodVec w (v-w)):=eNorm_add _ _
    _ = _:=by rw [eNorm_product,eNorm_product];ring

theorem eNorm_crossWedge_sub(v w:A×B→ℂ):
    eNorm (crossWedge v-crossWedge w)≤2*(eNorm v+eNorm w)*eNorm (v-w):=by
  let E:=prodVec v v-prodVec w w
  have h:crossWedge v-crossWedge w=E-E∘bobCross:=by
    funext ⟨⟨i,j⟩,⟨k,l⟩⟩
    simp [E,crossWedge,bobCross]
    abel
  rw [h]
  calc
    _ ≤ eNorm E+eNorm (E∘bobCross):=eNorm_sub _ _
    _ = 2*eNorm E:=by rw [eNorm_reindex];ring
    _ ≤ _:=by linarith only [eNorm_outer_sub v w]

theorem antisym_norm_sq(a c:A→ℂ)(ha:eNorm a=1)(hc:eNorm c=1):
    eNorm (prodVec a c-prodVec c a)^2=2*(1-‖linf a c‖^2):=by
  rw [eNorm_sub_pow,←eNorm_sq,←eNorm_sq,eNorm_product,eNorm_product,ha,hc,
    SchmidtTwo.linf_tensor,←linf_conj a c,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  ring

def crossGrouping: ((A×B)×(A×B))≃((A×A)×(B×B)) where
  toFun p:=((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p:=((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv p:=by rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩;rfl
  right_inv p:=by rcases p with ⟨⟨a,c⟩,⟨b,d⟩⟩;rfl

theorem holeFrameScale_norm_sq:‖holeFrameScale‖^2=1/2:=by
  rw [←Complex.normSq_eq_norm_sq,holeFrameScale_norm]
theorem holeFrameScale_norm_le:‖holeFrameScale‖≤1:=by
  nlinarith [holeFrameScale_norm_sq,sq_nonneg (‖holeFrameScale‖-1)]

theorem wedge_normalized_product_sum(a c:A→ℂ)(b d:B→ℂ)
    (ha:eNorm a=1)(hc:eNorm c=1)(hb:eNorm b=1)(hd:eNorm d=1):
    eNorm (crossWedge (holeFrameScale •(prodVec a b+prodVec c d)))^2=
      (1-‖linf a c‖^2)*(1-‖linf b d‖^2):=by
  have h:crossWedge (holeFrameScale •(prodVec a b+prodVec c d))=
      holeFrameScale^2 •(prodVec (prodVec a c-prodVec c a) (prodVec b d-prodVec d b)∘crossGrouping):=by
    funext ⟨⟨i,j⟩,⟨k,l⟩⟩
    simp [crossWedge,prodVec,bobCross,crossGrouping,Pi.smul_apply]
    ring
  rw [h,eNorm_smul,eNorm_reindex,eNorm_product,norm_pow,mul_pow,mul_pow,
    antisym_norm_sq a c ha hc,antisym_norm_sq b d hb hd,holeFrameScale_norm_sq]
  ring

theorem product_sum_wedge_bound(a c:A→ℂ)(b d:B→ℂ)(ha:eNorm a=1)(hc:eNorm c=1)
    (hb:eNorm b=1)(hd:eNorm d=1)(u:A×B→ℂ)(x:A→ℂ)(y:B→ℂ)
    (hx:eNorm x=1)(hy:eNorm y=1){η:ℝ}(he:0≤η)
    (hnear:eNorm (holeFrameScale •(prodVec a b+prodVec c d)-u)≤2*η)
    (hu:eNorm (u-prodVec x y)≤η):
    (1-‖linf a c‖^2)*(1-‖linf b d‖^2)≤324*η^2:=by
  let v:=holeFrameScale •(prodVec a b+prodVec c d)
  let w:=prodVec x y
  have hv:eNorm v≤2:=by
    unfold v
    rw [eNorm_smul]
    have h:=eNorm_add (prodVec a b) (prodVec c d)
    rw [eNorm_product,eNorm_product,ha,hb,hc,hd] at h
    have h1:=mul_le_mul_of_nonneg_left h (norm_nonneg holeFrameScale)
    nlinarith only [h1,holeFrameScale_norm_le]
  have hw:eNorm w=1:=by simp [w,eNorm_product,hx,hy]
  have hdist:eNorm (v-w)≤3*η:=
    (eNorm_triangle_sub v u w).trans (by linarith)
  have hwedge:crossWedge w=0:=crossWedge_product _ _
  have hbound:=eNorm_crossWedge_sub v w
  rw [hwedge,sub_zero,hw] at hbound
  have h1:2*(eNorm v+1)*eNorm (v-w)≤18*η:=by
    calc
      _ ≤ 2*(2+1)*eNorm (v-w):=by
        gcongr
        exact eNorm_nonneg _
      _ ≤ _:=by linarith
  have h2:= (sq_le_sq₀ (eNorm_nonneg (crossWedge v)) (by positivity:0≤18*η)).mpr (hbound.trans h1)
  unfold v at h2
  rw [wedge_normalized_product_sum a c b d ha hc hb hd] at h2
  linarith

end
end SchmidtCollar
#print axioms SchmidtCollar.product_sum_wedge_bound
