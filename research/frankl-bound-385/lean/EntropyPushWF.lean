import FiniteEntropyWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem sum_pushMass_mul (w:A→ℝ) (f:A→B) (g:B→ℝ) :
    ∑ b,pushMass w f b*g b = ∑ a,w a*g (f a) := by
  classical
  unfold pushMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem push_comp (P:Law A) (f:A→B) (g:B→C) :
    push (push P f) g=push P (g∘f) := by
  classical
  apply Law.ext_mass
  funext c
  simp only [push_mass]
  unfold pushMass
  calc
    (∑ b, if g b=c then (push P f).mass b else 0) =
      ∑ b, (push P f).mass b * (if g b=c then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro b _
        split <;> simp_all
    _ = ∑ a, P.mass a * (if g (f a)=c then (1:ℝ) else 0) := by
      exact sum_pushMass_mul P.mass f (fun b=>if g b=c then 1 else 0)
    _ = ∑ a, if (g∘f) a=c then P.mass a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [Function.comp_apply]
      split <;> simp_all

theorem push_id (P:Law A) : push P id=P := by
  classical
  apply Law.ext_mass
  funext a
  simp [pushMass]

theorem pushMass_at_inj (w:A→ℝ) {f:A→B} (hf:Function.Injective f) (a:A) :
    pushMass w f (f a)=w a := by
  classical
  simp [pushMass,hf.eq_iff]

theorem pushMass_outside (w:A→ℝ) {f:A→B} {b:B} (hb: b∉Set.range f) :
    pushMass w f b=0 := by
  classical
  unfold pushMass
  apply Finset.sum_eq_zero
  intro a _
  have hn:f a≠b := fun h=>hb ⟨a,h⟩
  simp [hn]

theorem H_push_inj (P:Law A) {f:A→B} (hf:Function.Injective f) : H (push P f)=H P := by
  classical
  unfold H Hmass
  let s:Finset B:=Finset.univ.image f
  calc
    (∑ b,Real.negMulLog ((push P f).mass b)) =
        ∑ b∈s, Real.negMulLog ((push P f).mass b) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ s)
          intro b _ hbs
          have hn:b∉Set.range f := by
            rintro ⟨a,rfl⟩
            exact hbs (Finset.mem_image_of_mem f (Finset.mem_univ a))
          simp [pushMass_outside P.mass hn]
    _ = ∑ a, Real.negMulLog ((push P f).mass (f a)) := by
      unfold s
      rw [Finset.sum_image (fun a _ b _ h=>hf h)]
    _ = ∑ a, Real.negMulLog (P.mass a) := by
      simp only [push_mass,pushMass_at_inj P.mass hf]

theorem H_push_le (P:Law A) (f:A→B) : H (push P f)≤H P := by
  let Q:=push P (fun a=>(f a,a))
  have hi:Function.Injective (fun a=>(f a,a)) := fun _ _ h=>congrArg Prod.snd h
  have hq:H Q=H P := H_push_inj P hi
  have hp:leftMarg Q=push P f := by
    rw [leftMarg_eq_push]
    unfold Q
    rw [push_comp]
    rfl
  rw [← hp,← hq]
  exact H_left_le Q

theorem H_max (P:Law A) : H P≤Real.log (Fintype.card A) := by
  classical
  have hne:Nonempty A := by
    by_contra hh
    let : IsEmpty A := not_nonempty_iff.mp hh
    have ht:=P.total
    simp at ht
  have hn:(0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  let w:A→ℝ:=fun _=>1/(Fintype.card A :ℝ)
  have hw:∀ a∈(Finset.univ:Finset A),0≤w a := fun _ _=>by unfold w; positivity
  have hwt:(∑ a,w a)=1 := by
    simp [w,div_eq_mul_inv,ne_of_gt hn]
  have hJ:=Real.concaveOn_negMulLog.le_map_sum hw hwt
    (p:=P.mass) (fun a _=>P.nonneg a)
  simp only [smul_eq_mul] at hJ
  have hs:(∑ a,w a*P.mass a)=1/(Fintype.card A :ℝ) := by
    simp [w,← Finset.mul_sum,P.total]
  rw [hs] at hJ
  have hL:(∑ a,w a*Real.negMulLog (P.mass a))= (1/(Fintype.card A :ℝ))*H P := by
    simp [w,H,Hmass,Finset.mul_sum]
  rw [hL] at hJ
  have hr:Real.negMulLog (1/(Fintype.card A :ℝ)) =
      (1/(Fintype.card A :ℝ))*Real.log (Fintype.card A) := by
    unfold Real.negMulLog
    rw [one_div,Real.log_inv]
    ring
  rw [hr] at hJ
  exact le_of_mul_le_mul_left hJ (by positivity)

theorem H_bool (P:Law Bool) : H P=Real.binEntropy (P.mass false) := by
  have ht:=P.total
  simp only [Fintype.sum_bool] at ht
  simp only [H,Hmass,Fintype.sum_bool,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [show P.mass true=1-P.mass false by linarith]
  exact add_comm _ _

#print axioms H_push_inj
#print axioms H_push_le
#print axioms H_max
#print axioms H_bool
end FranklEntropy
