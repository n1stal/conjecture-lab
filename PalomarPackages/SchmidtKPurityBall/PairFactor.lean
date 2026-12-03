module
public import PairForms

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {J : Type*} [Fintype J] [DecidableEq J]
def dyad (u v : J→ℂ) : Matrix J J ℂ := vecMulVec u (star v)
@[simp] theorem dyad_apply (u v:J→ℂ) (i j:J) : dyad u v i j = u i * conj (v j) := rfl
@[simp] theorem ses_coord (H : Matrix J J ℂ) (i j:J) :
    ses H (Pi.single i 1) (Pi.single j 1) = H i j := by
  simp [ses,Matrix.mulVec_single,Pi.single_apply,dotProduct,apply_ite conj,ite_mul]
@[simp] theorem linf_coord (u:J→ℂ) (i:J) : linf u (Pi.single i 1)=conj (u i) := by
  simp [linf,Pi.single_apply,dotProduct,mul_ite]
theorem trace_dyad (u v:J→ℂ) : (dyad u v).trace=linf v u := by
  simp [trace,dyad,vecMulVec,linf,dotProduct,mul_comm]
theorem linf_self_ne_zero (u:J→ℂ) (h:u≠0) : linf u u≠0 := by
  intro hz
  exact h ((dotProduct_star_self_eq_zero.mp (by
    simpa [linf,dotProduct_comm] using hz)))

theorem form_pair_dependent {H:Matrix J J ℂ} {u v e:J→ℂ} (h:modulusPair H u v)
    {s:ℂ} (he:linf u e=1) (hs:∀ y, linf v y=s*linf u y) :
    H=ses H e e • dyad u u := by
  have hn (z:J→ℂ) : linf u (z-linf u z • e)=0 := by simp [he]
  have hn' (z:J→ℂ) : linf v (z-linf u z • e)=0 := by rw [hs,hn,mul_zero]
  have form (x y:J→ℂ) : ses H x y=conj (linf u x)*linf u y*ses H e e := by
    have l := (ses_killed h (hn x) (hn' x) y).2
    have r := (ses_killed h (hn y) (hn' y) e).1
    simp only [ses_subl,ses_subr,ses_smull,ses_smulr] at l r
    linear_combination l+conj (linf u x)*r
  ext i j
  have hxy := form (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.smul_apply,mul_comm (ses H e e),mul_assoc] using hxy

theorem form_pair_independent {H:Matrix J J ℂ} {u v e f:J→ℂ} (h:modulusPair H u v)
    (heu:linf u e=1) (hev:linf v e=0) (hfu:linf u f=0) (hfv:linf v f=1) :
    ∃ s:ℂ, normSq s=1 ∧ (H=s • dyad u v ∨ H=s • dyad v u) := by
  let p (y:J→ℂ) := linf u y • e + linf v y • f
  have hn (z:J→ℂ) : linf u (z-p z)=0 := by simp [p,heu,hfu]
  have hn' (z:J→ℂ) : linf v (z-p z)=0 := by simp [p,hev,hfv]
  have ee : ses H e e = 0 := by simpa [heu,hev] using h e
  have ff : ses H f f = 0 := by simpa [hfu,hfv] using h f
  have form (x y:J→ℂ) : ses H x y=conj (linf u x)*linf v y*ses H e f+
      conj (linf v x)*linf u y*ses H f e := by
    have l := (ses_killed h (hn x) (hn' x) y).2
    have r := (ses_killed h (hn y) (hn' y) (p x)).1
    have he : ses H x y=ses H (p x) (p y) := by
      simp only [ses_subl,ses_subr] at l r; linear_combination l+r
    rw [he]
    simp [p,ee,ff]; ring
  have hm (z:ℂ) : normSq (ses H e f*z + ses H f e*conj z)=normSq z := by
    have h1:=h (e+z • f)
    rw [form] at h1
    simpa [heu,hev,hfu,hfv,mul_comm] using h1
  rcases scalar_orientation hm with ⟨h1,h2⟩|⟨h1,h2⟩
  · refine ⟨ses H f e,h2,Or.inr ?_⟩
    ext i j; have hi:=form (Pi.single i 1) (Pi.single j 1)
    simpa [h1,Matrix.smul_apply,mul_comm (ses H f e),mul_assoc] using hi
  · refine ⟨ses H e f,h2,Or.inl ?_⟩
    ext i j; have hi:=form (Pi.single i 1) (Pi.single j 1)
    simpa [h1,Matrix.smul_apply,mul_comm (ses H e f),mul_assoc] using hi

theorem zero_form_of_vanishing (H:Matrix J J ℂ) (h:∀y, ses H y y = 0) : H=0 := by
  have hn : modulusPair H 0 0 := by intro y; simp [h,linf]
  ext i j; have hz := (ses_killed hn (r:=Pi.single j 1) (by simp [linf]) (by simp [linf]) (Pi.single i 1)).1
  simpa using hz

#print axioms form_pair_independent
end
end PPTBoundary

