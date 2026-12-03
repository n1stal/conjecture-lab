import EntropyMixedLowerWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A:Type*} [Fintype A] [DecidableEq A]

def restrictLaw (P:Law A) (s:Finset A) (hs:∀a∉s,P.mass a=0):Law s := by
  classical
  refine ⟨fun a=>P.mass a,fun a=>P.nonneg a,?_⟩
  rw [Finset.sum_coe_sort]
  rw [←P.total]
  exact Finset.sum_subset (Finset.subset_univ s) (fun a _ ha=>hs a ha)

theorem H_restrict (P:Law A) (s:Finset A) (hs:∀a∉s,P.mass a=0):
    H (restrictLaw P s hs)=H P := by
  unfold H Hmass restrictLaw
  change (∑ a : s,Real.negMulLog (P.mass a.val)) = ∑ a,Real.negMulLog (P.mass a)
  rw [Finset.sum_coe_sort s (fun a=>Real.negMulLog (P.mass a))]
  apply Finset.sum_subset (Finset.subset_univ s)
  intro a _ ha
  simp [hs a ha]

theorem H_support_le (P:Law A) (s:Finset A) (hs:∀a∉s,P.mass a=0):
    H P≤Real.log s.card := by
  rw [←H_restrict P s hs]
  have h:=H_max (restrictLaw P s hs)
  simpa using h

def bitUC {n:ℕ} (F:Finset (Fin n→Bool)):Prop :=
  ∀ a∈F,∀ b∈F,unionBits id (a,b)∈F

def uniformBits {n:ℕ} (F:Finset (Fin n→Bool)) (hF:F.Nonempty):Law (Fin n→Bool) := by
  classical
  let : Nonempty F:=⟨⟨hF.choose,hF.choose_spec⟩⟩
  exact push (uniformLaw F) Subtype.val

theorem uniformBits_entropy {n:ℕ} (F:Finset (Fin n→Bool)) (hF:F.Nonempty):
    H (uniformBits F hF)=Real.log F.card := by
  classical
  let : Nonempty F:=⟨⟨hF.choose,hF.choose_spec⟩⟩
  unfold uniformBits
  rw [H_push_inj _ Subtype.val_injective,H_uniformLaw]
  simp

theorem uniformBits_outside {n:ℕ} (F:Finset (Fin n→Bool)) (hF:F.Nonempty) (a:Fin n→Bool)
    (ha:a∉F): (uniformBits F hF).mass a=0 := by
  unfold uniformBits
  rw [push_mass,pushMass_outside]
  rintro ⟨b,rfl⟩
  exact ha b.property

theorem entry_le_right {A B:Type*} [Fintype A] [Fintype B] (P:Law (A×B)) (a:A) (b:B) :
    P.mass (a,b)≤(rightMarg P).mass b :=
  Finset.single_le_sum (fun c _=>P.nonneg (c,b)) (Finset.mem_univ a)

theorem uc_union_entropy_upper {n:ℕ} (F:Finset (Fin n→Bool)) (hF:F.Nonempty) (hc:bitUC F)
    (R:Law ((Fin n→Bool)×(Fin n→Bool)))
    (hl:leftMarg R=uniformBits F hF) (hr:rightMarg R=uniformBits F hF):
    H (push R (unionBits id))≤H (uniformBits F hF) := by
  rw [uniformBits_entropy]
  apply H_support_le
  intro z hz
  simp only [push_mass,pushMass]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ _
  by_cases h:unionBits id (a,b)=z
  · have hw:R.mass (a,b)=0 := by
      by_cases ha:a∈F
      · by_cases hb:b∈F
        · exact False.elim (hz (h▸hc a ha b hb))
        · have he:=entry_le_right R a b
          rw [hr,uniformBits_outside F hF b hb] at he
          exact le_antisymm he (R.nonneg _)
      · have he:=entry_le_left R a b
        rw [hl,uniformBits_outside F hF a ha] at he
        exact le_antisymm he (R.nonneg _)
    simp [h,hw]
  · simp [h]

theorem independent_left (P:Law A) (Q:Law A):leftMarg (independent P Q)=P := by
  apply Law.ext_mass
  funext a
  change (∑ b,P.mass a*Q.mass b)=P.mass a
  rw [←Finset.mul_sum,Q.total,mul_one]

theorem independent_right (P:Law A) (Q:Law A):rightMarg (independent P Q)=Q := by
  apply Law.ext_mass
  funext b
  change (∑ a,P.mass a*Q.mass b)=Q.mass b
  rw [←Finset.sum_mul,P.total,one_mul]

def nativeH {n:ℕ} (P:Law (Fin n→Bool)) (i:Fin n):ℝ:=
  ∑ u,(histLaw P id i).mass u*Real.binEntropy (native P id i u)
def nativeMu {n:ℕ} (P:Law (Fin n→Bool)) (i:Fin n):ℝ:=
  ∑ u,(histLaw P id i).mass u*native P id i u

theorem nativeH_nonneg {n:ℕ} (P:Law (Fin n→Bool)) (i:Fin n):0≤nativeH P i :=
  Finset.sum_nonneg (fun u _=>mul_nonneg ((histLaw P id i).nonneg u)
    (Real.binEntropy_nonneg (native_nonneg _ _ _ _) (native_le_one _ _ _ _)))

theorem sum_nativeH {n:ℕ} (P:Law (Fin n→Bool)) : ∑ i:Fin n,nativeH P i=H P := by
  have h:=H_native_chain_explicit n P id
  rw [push_id] at h
  exact h.symm

#print axioms uc_union_entropy_upper
#print axioms sum_nativeH
end FranklEntropy
