module
public import EveryCompression

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {J : Type*} [Fintype J] [DecidableEq J]
def linf (u x : J→ℂ) : ℂ := star u ⬝ᵥ x
def ses (H : Matrix J J ℂ) (x y : J→ℂ) : ℂ := star x ⬝ᵥ (H *ᵥ y)
def modulusPair (H : Matrix J J ℂ) (u v : J→ℂ) : Prop :=
  ∀ y, normSq (ses H y y)=normSq (linf u y) * normSq (linf v y)
@[simp] theorem linf_add (u x y:J→ℂ) : linf u (x+y)=linf u x+linf u y := dotProduct_add _ _ _
@[simp] theorem linf_smul (u x:J→ℂ) (c:ℂ) : linf u (c • x)=c*(linf u x) := by simp [linf,dotProduct_smul]
@[simp] theorem linf_sub (u x y:J→ℂ) : linf u (x-y)=linf u x-linf u y := dotProduct_sub _ _ _
@[simp] theorem ses_addl (H : Matrix J J ℂ) (x y z:J→ℂ) : ses H (x+y) z=ses H x z+ses H y z := by simp [ses,add_dotProduct]
@[simp] theorem ses_addr (H : Matrix J J ℂ) (x y z:J→ℂ) : ses H x (y+z)=ses H x y+ses H x z := by simp [ses,Matrix.mulVec_add,dotProduct_add]
@[simp] theorem ses_smull (H : Matrix J J ℂ) (x y:J→ℂ) (c:ℂ) : ses H (c • x) y=conj c*ses H x y := by
  simp [ses,star_smul,smul_dotProduct]
@[simp] theorem ses_smulr (H : Matrix J J ℂ) (x y:J→ℂ) (c:ℂ) : ses H x (c • y)=c*ses H x y := by
  simp [ses, Matrix.mulVec_smul,dotProduct_smul]
@[simp] theorem ses_subl (H : Matrix J J ℂ) (x y z:J→ℂ) : ses H (x-y) z=ses H x z-ses H y z := by
  simp [ses,sub_dotProduct]
@[simp] theorem ses_subr (H : Matrix J J ℂ) (x y z:J→ℂ) : ses H x (y-z)=ses H x y-ses H x z := by
  simp [ses, Matrix.mulVec_sub,dotProduct_sub]

theorem shifted_normSq_joint {a b:ℂ} (h1:normSq (a+b)=normSq a)
    (h2:normSq (a-b)=normSq a) : b=0 := by
  apply Complex.ext
  · simp [Complex.normSq_apply] at h1 h2
    simp only [Complex.zero_re]; nlinarith [sq_nonneg b.im]
  · simp [Complex.normSq_apply] at h1 h2
    simp only [Complex.zero_im]; nlinarith [sq_nonneg b.re]

theorem ses_killed {H : Matrix J J ℂ} {u v r:J→ℂ} (h:modulusPair H u v)
    (hu:linf u r=0) (hv:linf v r=0) (y:J→ℂ) :
    ses H y r=0 ∧ ses H r y=0 := by
  have rr : ses H r r=0 := by simpa [hu,hv] using h r
  have symm (w:J→ℂ) (huw:linf u w=0) (hvw:linf v w=0) (hww:ses H w w=0) :
      ses H y w + ses H w y=0 := by
    apply shifted_normSq_joint (a:=ses H y y)
    · have hz := h (y+w); have h0 := h y
      simp only [ses_addl,ses_addr,linf_add,huw,hvw,hww,add_zero] at hz
      rw [← h0] at hz
      convert hz using 2; ring
    · have hz := h (y-w); have h0 := h y
      simp only [ses_subl,ses_subr,linf_sub,huw,hvw,hww,sub_zero] at hz
      rw [← h0] at hz
      convert hz using 2; ring
  have h1:=symm r hu hv rr
  have h2:=symm (Complex.I • r) (by simp [hu]) (by simp [hv]) (by simp [rr])
  simp only [ses_smulr,ses_smull,Complex.conj_I,neg_mul] at h2
  have he : Complex.I*(ses H y r-ses H r y)=0 := by linear_combination h2
  have hd := (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  constructor
  · linear_combination (h1+hd)/2
  · linear_combination (h1-hd)/2

theorem scalar_orientation {a b:ℂ}
    (h : ∀ z:ℂ, normSq (a*z + b*conj z) = normSq z) :
    (a=0 ∧ normSq b=1) ∨ (b=0 ∧ normSq a=1) := by
  have h1:=h 1; have hi:=h Complex.I; have hq:=h (1+Complex.I)
  simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] at h1 hi hq
  have hr : (a*conj b).re=0 := by simp [Complex.mul_re]; nlinarith [h1,hi]
  have hj : (a*conj b).im=0 := by simp [Complex.mul_im]; nlinarith [h1,hi,hq]
  have oh : a*conj b=0 := Complex.ext hr hj
  rcases mul_eq_zero.mp oh with ha|hb
  · left; exact ⟨ha,by simpa [ha] using h 1⟩
  · have hzero : b=0 := by simpa using hb
    right; exact ⟨hzero,by simpa [hzero] using h 1⟩

end
end PPTBoundary

