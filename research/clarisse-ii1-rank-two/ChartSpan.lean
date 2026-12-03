module
public import HoleChart

@[expose] public section
open Matrix Finset Complex
open scoped Topology ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def isProduct (q:A×B→ℂ) : Prop := ∃x y,q=prodVec x y
def chartPivot (q:A×B→ℂ) (j:B) : Prop := ∃ (b:B) (u v:A→ℂ),
  colForm q j u≠0 ∧ colForm q j v=0 ∧ colForm q b v≠0

theorem chartPivot_exists {q:A×B→ℂ} (h:¬isProduct q) : ∃j,chartPivot q j := by
  classical
  have hn : q≠0 := by rintro rfl; exact h ⟨0,0,by ext; simp [prodVec]⟩
  obtain ⟨⟨i,j⟩,hij⟩:=Function.ne_iff.mp hn
  change q (i,j)≠0 at hij
  have hb : ∃ (l:A) (b:B),q (i,j)*q (l,b) ≠ q (l,j)*q (i,b) := by
    by_contra! ho
    apply h; refine ⟨fun l=>q (l,j),fun b=>q (i,b)/q (i,j),?_⟩
    funext ⟨l,b⟩; change q (l,b)=q (l,j)*(q (i,b)/q (i,j))
    field_simp; linear_combination ho l b
  obtain ⟨l,b,hb⟩:=hb
  let v : A→ℂ := conj (q (i,j)) • Pi.single l 1 - conj (q (l,j)) • Pi.single i 1
  have calcV (k:B) : colForm q k v=conj (q (i,j)*q (l,k)-q (l,j)*q (i,k)) := by
    simp [v,colForm_sub,colForm_smul,colForm_std]
  exact ⟨j,b,Pi.single i 1,v,by simpa [colForm_std] using hij,by rw [calcV]; simp [mul_comm],
    by rw [calcV]; exact (map_ne_zero (starRingEnd ℂ)).2 (sub_ne_zero.mpr hb)⟩

theorem chart_annihilator {q z:A×B→ℂ} {j:B} (hj:chartPivot q j)
    (hz:∀x y,linf z (chart q j x y)=0) : ∃c:ℂ,z=c • q := by
  obtain ⟨b,u,v,hu,hv,hb⟩:=hj
  have rule (k:B) (x:A→ℂ) : colForm q j x*colForm z k x=colForm q k x*colForm z j x := by
    have h:=hz x (Pi.single k 1)
    rw [chart,linf_prodVec,contraction_sub,contraction_smul,contraction_smul,
      contraction_single,contraction_single,contraction_single] at h
    exact sub_eq_zero.mp h
  have kill' (x:A→ℂ) (h0:colForm q j x=0) (h1:colForm q b x≠0) : colForm z j x=0 := by
    have hr:=rule b x; rw [h0,zero_mul] at hr; exact (mul_eq_zero.mp hr.symm).resolve_left h1
  have kill (x:A→ℂ) (h0:colForm q j x=0) : colForm z j x=0 := by
    by_cases hx:colForm q b x=0
    · have hv':=kill' v hv hb
      have ha:=kill' (x+v) (by simp [colForm_add,h0,hv]) (by simp [colForm_add,hx,hb])
      simpa [colForm_add,hv'] using ha
    · exact kill' x h0 hx
  let c:=colForm z j u/colForm q j u
  have single (x:A→ℂ) : colForm z j x=c*colForm q j x := by
    have ha:=kill (x-(colForm q j x/colForm q j u) • u)
      (by rw [colForm_sub,colForm_smul,div_mul_cancel₀ _ hu,sub_self])
    rw [colForm_sub,colForm_smul] at ha
    dsimp [c]; field_simp at ha ⊢; linear_combination ha
  have other' (k:B) (x:A→ℂ) (h0:colForm q j x≠0) : colForm z k x=c*colForm q k x := by
    have hr:=rule k x;rw [single] at hr
    apply mul_left_cancel₀ h0; linear_combination hr
  have other (k:B) (x:A→ℂ) : colForm z k x=c*colForm q k x := by
    by_cases h0:colForm q j x=0
    · have hh:=other' k (x+u) (by simpa [colForm_add,h0] using hu)
      rw [colForm_add,colForm_add,other' k u hu,mul_add] at hh
      exact add_right_cancel hh
    · exact other' k x h0
  refine ⟨conj c,?_⟩; funext ⟨i,k⟩
  have hh:=congrArg conj (other k (Pi.single i 1));simpa [colForm_std] using hh

theorem pure_hyperplane_chart_detector_zero {q:A×B→ℂ} {j:B} (hj:chartPivot q j)
    (hn:linf q q≠0) {H:Matrix (A×B) (A×B) ℂ} (hH:H.IsHermitian)
    (hk:H*ᵥq=0) (h:∀x y,ses H (chart q j x y) (chart q j x y)=0) : H=0 := by
  have killed (z:A×B→ℂ) (hz:∀x y,linf z (chart q j x y)=0) (h0:linf z q=0) : z=0 := by
    obtain ⟨c,rfl⟩:=chart_annihilator hj hz
    have e : conj c * linf q q=0 := by simpa [linf,star_smul,smul_dotProduct] using h0
    have hc : c=0 := by simpa using (mul_eq_zero.mp e).resolve_right hn
    simp [hc]
  have move (x y:A×B→ℂ) : linf (H*ᵥx) y=ses H x y := by
    simp [linf,ses,star_mulVec,dotProduct_mulVec,hH.eq]
  have h1 (x:A→ℂ) (y:B→ℂ) : H*ᵥ(chart q j x y)=0 := by
    apply killed
    · intro u v;rw [move]; exact chart_polar j h x u y v
    · rw [move]; simp [ses,hk]
  have h2 (p:A×B) : H*ᵥ(Pi.single p 1)=0 := by
    apply killed
    · intro x y;rw [move]; simp [ses,h1]
    · rw [move]; simp [ses,hk]
  ext a b; have ht:=congrFun (h2 b) a
  simpa [Matrix.mulVec_single] using ht
#print axioms pure_hyperplane_chart_detector_zero
end
end PPTBoundary
