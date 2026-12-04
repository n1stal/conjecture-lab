module
public import BaxterHomogeneous

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- The sign at order n+1: (−1)^n σ^(n+1), written in the
two actual source modes to simplify all exact sign identities. -/
def homSign (s:Mode)(n:ℕ):ℂ :=
  match s with
  | .compact => -1
  | .split => (-1:ℂ)^n

@[simp] lemma homSign_zero (s:Mode):homSign s 0=(signR s:ℂ) := by
  cases s <;> simp [homSign]
@[simp] lemma homSign_star (s:Mode)(n:ℕ):star (homSign s n)=homSign s n := by
  cases s <;> simp [homSign,star_pow]
@[simp] lemma homSign_norm (s:Mode)(n:ℕ):‖homSign s n‖=1 := by
  cases s <;> simp [homSign,norm_pow]

lemma homSign_pair (s:Mode)(n:ℕ)(i:Fin (n+1)):
    homSign s i.val * homSign s (n-i.val)= -homSign s (n+1) := by
  cases s with
  | compact => simp [homSign]
  | split =>
    unfold homSign
    rw [←pow_add,show i.val+(n-i.val)=n by omega,pow_succ]
    ring

/-- Signed homogeneous expansion corresponding literally to
aa*−σbb*=1 and the exterior half-projection. -/
def signedHom (s:Mode)(X:Laurent):ℕ→Laurent
  | 0 => 1
  | n+1 => scalar (homSign s n)*homPos X n

@[simp] lemma signedHom_zero (s:Mode)(X:Laurent):signedHom s X 0=1:=rfl
lemma signedHom_one (s:Mode)(X:Laurent):
    signedHom s X 1=signL s*halfNeg X := by
  change scalar (homSign s 0)*homPos X 0=_
  change scalar (homSign s 0)*homPos X 0=scalar (signR s:ℂ)*halfNeg X
  rw [homSign_zero,homPos_zero]

lemma signedHom_next (s:Mode)(X:Laurent)(n:ℕ):
    signedHom s X (n+2)= -halfNeg (∑ i:Fin (n+1),
      signedHom s X (i.val+1)*reflect (signedHom s X (n-i.val+1))) := by
  have he(i:Fin (n+1)):signedHom s X (i.val+1)*reflect (signedHom s X (n-i.val+1)) =
      scalar (-homSign s (n+1))*(homPos X i.val*reflect (homPos X (n-i.val))) := by
    change (scalar (homSign s i.val)*homPos X i.val)*
      reflect (scalar (homSign s (n-i.val))*homPos X (n-i.val))=_
    rw [reflect_mul,reflect_scalar,homSign_star]
    calc
      _ = (scalar (homSign s i.val)*scalar (homSign s (n-i.val))) *
          (homPos X i.val*reflect (homPos X (n-i.val))) := by ring
      _ = _ := by rw [scalar_mul_scalar,homSign_pair]
  simp_rw [he,←Finset.mul_sum]
  rw [halfNeg_scalar,scalar_neg,neg_mul,neg_neg]
  change scalar (homSign s (n+1))*homPos X (n+1)=_
  rw [homPos_next]

lemma signedHom_coef_norm (s:Mode)(X:Laurent)(n:ℕ)(j:ℤ):
    ‖coef (signedHom s X n) j‖=‖coef (homogeneous X n) j‖ := by
  cases n with
  | zero => rfl
  | succ n =>
    change ‖coef (scalar (homSign s n)*homPos X n) j‖=_
    change ‖coef (scalar (homSign s n)*homPos X n) j‖=‖coef (homPos X n) j‖
    rw [coef_scalar_mul,norm_mul,homSign_norm,one_mul]

lemma signedHom_band (s:Mode){X:Laurent}{D:ℕ}(hX:Band D X)(n:ℕ):
    AntiBand (n*D) (signedHom s X n) := by
  intro j hj
  apply homogeneous_band hX n j
  apply (mem_supp_iff _ _).mpr
  intro he
  have hn:=signedHom_coef_norm s X n j
  rw [he,norm_zero] at hn
  exact (mem_supp_iff _ _).mp hj (norm_eq_zero.mp hn)

#print axioms signedHom_one
#print axioms signedHom_next
#print axioms signedHom_coef_norm
end BaxterNLFT
end
