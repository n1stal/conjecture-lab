module
public import AffineEnvelope

@[expose] public section
noncomputable section
namespace CrossedAffine
open CommonMonodromy
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

local instance (p:Prop):Decidable p:=Classical.propDecidable p

variable {q:ℕ}[NeZero q]{A X Y D:Type}[AddCommGroup A][Fintype A][Fintype D]

/-- Local final readout of the actual crossed circuit, with one
independent ordinary uniform shared output-label seed. -/
def readoutLaw (C:Circuit q A X Y)
    (rA:X → A → D → D)(rB:Y → A → D → D)
    (x:X)(y:Y)(a b:D):ℚ :=
  (∑ u:A,∑ v:A,∑ o:D,
      if rA x u o=a∧rB y v o=b then law C x y u v else 0)/
    (Fintype.card D:ℚ)

lemma affine_law_total (C:Circuit q A X Y)
    (L:X → Y → A≃+A)(t:X → Y → A)
    (hC:ShiftSupport C L t)(x:X)(y:Y):
    ∑ u:A,∑ v:A,law C x y u v=1:=by
  classical
  have hs(u:A):(∑ v:A,law C x y u v)=1/(Fintype.card A:ℚ):=by
    simp_rw [law_exact C L t hC]
    rw [Finset.sum_eq_single (L x y u+t x y)]
    · simp
    · intro v _ hne;simp [hne]
    · simp
  simp_rw [hs]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc:(Fintype.card A:ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp [hc]

variable (q)(G:Type)[Group G][Fintype G][Fintype (ZeroSum q G)]
variable [Fintype X][Fintype Y][Nonempty D]

/-- All monodromy order primes supported by q suffice with crossed
order, even when the group is nonsolvable. The group acts on a
q-smooth affine torsor freely, and the local chart plus shared
uniform base label implements the desired permutation action. -/
theorem smooth_group_crossed (hq:2≤q)(hG:∃ k:ℕ,Nat.card G∣q^k)
    (act:G →*Equiv.Perm D)(f:X → Y → G)
    (π:X → Y → Equiv.Perm D)(ρ:X → Equiv.Perm D)(σ:Y → Equiv.Perm D)
    (hf:∀ x y,act (f x y)*ρ x=σ y*π x y):
    ∃ C:Circuit q (ZeroSum q G) X Y,
      ∃ rA:X → ZeroSum q G → D → D,∃ rB:Y → ZeroSum q G → D → D,
        (∀ x y a b,readoutLaw C rA rB x y a b=
          if b=π x y a then 1/(Fintype.card D:ℚ) else 0) := by
  classical
  let L:X → Y → ZeroSum q G≃+ZeroSum q G:=fun x y => linearPart q G (f x y)
  let t:X → Y → ZeroSum q G:=fun x y => affineOffset q G (f x y)
  obtain ⟨C,hC,hlaw⟩:=affine_finite_crossed hq (zeroSum_card q G) L t
  let rA:X → ZeroSum q G → D → D:=fun x u o => (ρ x).symm (act (chart q G u) o)
  let rB:Y → ZeroSum q G → D → D:=fun y v o => (σ y).symm (act (chart q G v) o)
  refine ⟨C,rA,rB,?_⟩
  intro x y a b
  have hs (u v:ZeroSum q G):
      (∑ o:D,if rA x u o=a∧rB y v o=b then law C x y u v else 0)=
        if b=π x y a then law C x y u v else 0:=by
    by_cases hv:v=affine q G (f x y) u
    · have hchart:chart q G v=f x y*chart q G u:=by
        rw [hv,chart_equivariant q G hG]
      have hB(o:D):rB y v o=π x y (rA x u o):=by
        have he:act (f x y)=σ y*π x y*(ρ x)⁻¹:=
          eq_mul_inv_iff_mul_eq.mpr (hf x y)
        have hp:(σ y)⁻¹*act (chart q G v)=
            π x y*(ρ x)⁻¹*act (chart q G u):=by
          rw [hchart,map_mul,he]
          simp [mul_assoc]
        exact congrArg (fun p:Equiv.Perm D => p o) hp
      let E:Equiv.Perm D:=(ρ x)⁻¹*act (chart q G u)
      let o:=E.symm a
      have hA(o':D):rA x u o'=a↔o'=o:=by
        change E o'=a↔o'=E.symm a
        exact (E.eq_symm_apply).symm
      rw [Finset.sum_eq_single o]
      · have ha:rA x u o=a:=(hA o).2 rfl
        rw [ha,hB,ha]
        by_cases he:b=π x y a <;> simp [he,eq_comm]
      · intro o' _ hne
        have ha:rA x u o'≠a:=fun h => hne ((hA o').1 h)
        simp [ha]
      · simp
    · have hv':v≠L x y u+t x y:=hv
      rw [hlaw x y u v,ite_eq_right hv']
      simp
  unfold readoutLaw
  simp_rw [hs]
  by_cases he:b=π x y a
  · simp only [he,ite_true,affine_law_total C L t hC]
  · simp [he]

/-- The actual general group-action sufficiency includes the whole
group, not only affine actions initially given on the target labels.
A local gauge can be inverted in the final readout. -/
theorem normalized_smooth_group_crossed (hq:2≤q)(hG:∃ k:ℕ,Nat.card G∣q^k)
    (act:G →*Equiv.Perm D)(f:X → Y → G):
    ∃ C:Circuit q (ZeroSum q G) X Y,
      ∃ rA:X → ZeroSum q G → D → D,∃ rB:Y → ZeroSum q G → D → D,
        ∀ x y a b,readoutLaw C rA rB x y a b=
          if b=act (f x y) a then 1/(Fintype.card D:ℚ) else 0:=
  smooth_group_crossed q G hq hG act f (fun x y => act (f x y))
    (fun _ => 1) (fun _ => 1) (by simp)

#print axioms smooth_group_crossed
#print axioms normalized_smooth_group_crossed
end CrossedAffine
