module
public import BaxterTwist
public import BaxterHomogeneousMass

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

lemma posCoef_mono_real (j:ℤ)(c:ℝ)(hc:0≤c):PosCoef (mono j (c:ℂ)) := by
  intro k
  by_cases he:j=k <;> simp [he,hc]

lemma unsignedBank_pos {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(hc:0≤c):PosCoef (unsignedBank a c) := by
  unfold unsignedBank
  exact posCoef_sum _ _ (fun i hi=>posCoef_mono_real _ _ hc)

lemma Wnorm_unsignedBank {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(hc:0≤c):
    Wnorm (unsignedBank a c)=(m:ℝ)*c := by
  unfold unsignedBank
  rw [Wnorm_pos_sum]
  · simp [Wnorm_mono,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,nsmul_eq_mul]
  · intro i hi
    exact posCoef_mono_real _ _ hc

lemma Wnorm_signedBank {m R:ℕ}{a:Fin m→ℕ}(hD:Dissociated (2*R) a)
    (ε:Fin m→ℝ)(hε:∀i,ε i=1∨ε i= -1)(c:ℝ)(hc:0≤c)(hR:1≤R):
    Wnorm (signedBank a ε c)=(m:ℝ)*c := by
  have h:=bank_twist hD ε c hR
  rw [←Wnorm_unsignedBank a c hc]
  unfold Wnorm
  rw [twist_support_eq hε hR h]
  exact Finset.sum_congr rfl (fun i hi=>twist_norm hε hR h i)

lemma unsignedBank_interval {m D:ℕ}(a:Fin m→ℕ)(ha:∀i,a i≤D)(c:ℝ):
    HasSupport (unsignedBank a c) (fun j=>0≤j ∧ j≤(D:ℤ)) := by
  unfold unsignedBank
  apply support_sum_hom
  intro i hi
  exact support_mono _ _ _ ⟨by positivity,by exact_mod_cast ha i⟩

lemma signedBank_interval {m D:ℕ}(a:Fin m→ℕ)(ha:∀i,a i≤D)(ε:Fin m→ℝ)(c:ℝ):
    HasSupport (signedBank a ε c) (fun j=>0≤j ∧ j≤(D:ℤ)) := by
  unfold signedBank
  apply support_sum_hom
  intro i hi
  exact support_mono _ _ _ ⟨by positivity,by exact_mod_cast ha i⟩

lemma symbol_band_of_interval {p:Laurent}{D:ℕ}
    (hp:HasSupport p (fun j=>0≤j ∧ j≤(D:ℤ))):Band D (bankSymbol p) :=
  support_mul hp (support_reflect hp) (fun i j hi hj=>by omega)

lemma symbol_reflect (p:Laurent):reflect (bankSymbol p)=bankSymbol p := by
  simp [bankSymbol,mul_comm]

lemma unsigned_symbol_pos {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(hc:0≤c):
    PosCoef (bankSymbol (unsignedBank a c)) :=
  posCoef_mul _ _ (unsignedBank_pos a c hc) (posCoef_reflect (unsignedBank_pos a c hc))

lemma unsigned_symbol_mass {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(hc:0≤c):
    Wnorm (bankSymbol (unsignedBank a c))=((m:ℝ)*c)^2 := by
  unfold bankSymbol
  rw [Wnorm_pos_mul (unsignedBank_pos a c hc) (posCoef_reflect (unsignedBank_pos a c hc)),
    Wnorm_reflect,Wnorm_unsignedBank a c hc,pow_two]

lemma eval_signedBank {m:ℕ}(a:Fin m→ℕ)(ε:Fin m→ℝ)(c:ℝ)(z:ℂ)(hz:z≠0):
    evalL (signedBank a ε c) z hz=(c:ℂ)*(∑ i,(ε i:ℂ)*z^(a i)) := by
  unfold signedBank
  rw [eval_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_mono,Complex.ofReal_mul,zpow_natCast]
  ring

lemma signedBank_circle {m:ℕ}(a:Fin m→ℕ)(ε:Fin m→ℝ)(c T:ℝ)(hc:0≤c)
    (h:∀z:ℂ,‖z‖=1→‖∑ i,(ε i:ℂ)*z^(a i)‖≤T):
    CircleBound (signedBank a ε c) (c*T) := by
  intro z hz
  rw [eval_signedBank,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h z hz) hc

lemma bankSymbol_circle {p:Laurent}{B:ℝ}(hp:CircleBound p B):
    CircleBound (bankSymbol p) (B^2) := by
  unfold bankSymbol
  rw [pow_two]
  exact circle_mul hp (circle_reflect hp)

lemma homPos_mass_invariant {X Y:Laurent}(hX:PosCoef X)(hY:PosCoef Y)
    (hrX:reflect X=X)(hrY:reflect Y=Y)(he:Wnorm X=Wnorm Y)(n:ℕ):
    Wnorm (homPos X n)=Wnorm (homPos Y n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [homPos_mass_zero hX hrX,homPos_mass_zero hY hrY,he]
    | succ n =>
      rw [homPos_mass_next hX,homPos_mass_next hY]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i.val (by omega),ih (n-i.val) (by omega)]

lemma homogeneous_mass_invariant {X Y:Laurent}(hX:PosCoef X)(hY:PosCoef Y)
    (hrX:reflect X=X)(hrY:reflect Y=Y)(he:Wnorm X=Wnorm Y)(n:ℕ):
    Wnorm (homogeneous X n)=Wnorm (homogeneous Y n) := by
  cases n with
  | zero => rfl
  | succ n => exact homPos_mass_invariant hX hY hrX hrY he n

/-- Universal scalar mass depends only on the total unsigned
bank mass, not on the number or positions of its frequencies. -/
def universalMass (B:ℝ)(k:ℕ):ℝ :=
  Wnorm (homogeneous (scalar ((B^2:ℝ):ℂ)) k)

lemma scalar_mass_pos (B:ℝ):PosCoef (scalar ((B^2:ℝ):ℂ)) :=
  posCoef_mono_real _ _ (sq_nonneg B)
lemma scalar_mass_reflect (B:ℝ):reflect (scalar ((B^2:ℝ):ℂ))=scalar ((B^2:ℝ):ℂ) := by simp
lemma scalar_mass_norm (B:ℝ):Wnorm (scalar ((B^2:ℝ):ℂ))=B^2 := by
  rw [Wnorm_scalar,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg B)]

theorem universalMass_unbounded (B:ℝ)(hB:1<B)(M:ℝ):
    ∃ k:ℕ,0<k ∧ M<universalMass B k :=
  homogeneous_mass_unbounded (scalar_mass_pos B) (scalar_mass_reflect B) B hB (scalar_mass_norm B) M

lemma unsigned_homogeneous_mass {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(hc:0≤c)(k:ℕ):
    Wnorm (homogeneous (bankSymbol (unsignedBank a c)) k)=universalMass ((m:ℝ)*c) k := by
  apply homogeneous_mass_invariant (unsigned_symbol_pos a c hc)
    (scalar_mass_pos _) (symbol_reflect _) (scalar_mass_reflect _)
  rw [unsigned_symbol_mass a c hc,scalar_mass_norm]

#print axioms Wnorm_signedBank
#print axioms eval_signedBank
#print axioms universalMass_unbounded
#print axioms unsigned_homogeneous_mass
end BaxterNLFT
end
