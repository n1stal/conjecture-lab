module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Finset
namespace MPI
noncomputable def phi (r : ℕ) : ℝ := Real.log (r.factorial : ℝ) / r

lemma phi_zero : phi 0=0 := by simp [phi]

lemma mul_phi (r:ℕ) : (r:ℝ)*phi r=Real.log (r.factorial:ℝ) := by
  by_cases hr:r=0
  · simp [hr,phi]
  · unfold phi
    field_simp

lemma phi_rec (d:ℕ) :
    ((d+1:ℕ):ℝ)*phi (d+1)-(d:ℝ)*phi d=Real.log ((d+1:ℕ):ℝ) := by
  rw [mul_phi,mul_phi,Nat.factorial_succ,Nat.cast_mul,Real.log_mul]
  · ring
  · positivity
  · positivity

section
variable {V:Type*} [DecidableEq V] (I:V→V→Prop) [DecidableRel I]
def width (S:Finset V) (v:V) : ℕ := (S.filter (I v)).card+1
noncomputable def potential (S:Finset V) : ℝ := ∑ v∈S, phi (width I S v)

omit [DecidableEq V] in
lemma width_pos (S:Finset V) (v:V) : 0<width I S v := Nat.succ_pos _

lemma width_erase_adj (S:Finset V) {u v:V} (hv:v∈S) (h:I u v) :
    width I (S.erase v) u+1=width I S u := by
  unfold width
  rw [Finset.filter_erase,Finset.card_erase_of_mem]
  · have hh : 0<(S.filter (I u)).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩⟩
    omega
  · exact mem_filter.mpr ⟨hv,h⟩

lemma width_erase_nonadj (S:Finset V) {u v:V} (h:¬I u v) :
    width I (S.erase v) u=width I S u := by
  unfold width
  rw [Finset.filter_erase,Finset.erase_eq_of_notMem]
  exact fun hm=>h (mem_filter.mp hm).2

lemma potential_drop (S:Finset V) (hIr:∀v,¬I v v) {v:V} (hv:v∈S) :
  potential I S - potential I (S.erase v) =
    phi (width I S v) + ∑ u∈S.filter (fun u=>I u v),
      (phi (width I S u)-phi (width I S u-1)) := by
  have hf : (S.erase v).filter (fun u=>I u v)=S.filter (fun u=>I u v) := by
    ext u
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨_,hu⟩,h⟩
      exact ⟨hu,h⟩
    · rintro ⟨hu,h⟩
      refine ⟨⟨?_,hu⟩,h⟩
      intro he
      subst u
      exact hIr v h
  unfold potential
  calc
    _ = phi (width I S v) + ∑ u∈S.erase v,
        (phi (width I S u)-phi (width I (S.erase v) u)) := by
      rw [sum_sub_distrib,←Finset.sum_erase_add _ _ hv]
      ring
    _ = phi (width I S v) + ∑ u∈(S.erase v).filter (fun u=>I u v),
      (phi (width I S u)-phi (width I S u-1)) := by
      rw [sum_filter]
      congr 1
      apply sum_congr rfl
      intro u hu
      by_cases h:I u v
      · rw [ite_eq_left h,show width I (S.erase v) u=width I S u-1 by
              have := width_erase_adj I S hv h; omega]
      · rw [ite_eq_right h,width_erase_nonadj I S h,sub_self]
    _ = _ := by rw [hf]

lemma sum_of_drops (S:Finset V) (hIr:∀v,¬I v v)
    (_hSymm:∀u v,I u v↔I v u) :
    ∑ v∈S, (potential I S-potential I (S.erase v)) =
      ∑ v∈S, Real.log (width I S v:ℝ) := by
  let g : V→ℝ := fun u => phi (width I S u)-phi (width I S u-1)
  calc
    _ = ∑ v∈S, (phi (width I S v) + ∑ u∈S.filter (fun u=>I u v), g u) := by
      apply sum_congr rfl
      intro v hv
      exact potential_drop I S hIr hv
    _ = (∑ v∈S,phi (width I S v))+
        ∑ u∈S, ((width I S u:ℝ)-1)*g u := by
      rw [sum_add_distrib]
      congr 1
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro u hu
      rw [←sum_filter]
      simp [width]
    _ = _ := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro u hu
      have hr := phi_rec ((S.filter (I u)).card)
      simp only [width,g,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hr ⊢
      nlinarith

lemma exists_good_drop (S:Finset V) (hS:S.Nonempty) (hIr:∀v,¬I v v)
    (hSymm:∀u v,I u v↔I v u) :
    ∃ v∈S, Real.log (width I S v:ℝ)≤potential I S-potential I (S.erase v) := by
  by_contra! h
  have ht:=sum_lt_sum_of_nonempty (s:=S) hS h
  rw [sum_of_drops I S hIr hSymm] at ht
  exact (lt_irrefl _) ht

theorem exp_upper (f:Finset V→ℕ) (hf0:f ∅≤1)
    (hf:∀ S:Finset V, ∀ v∈S, f S≤width I S v*f (S.erase v))
    (hIr:∀v,¬I v v) (hSymm:∀u v,I u v↔I v u) (S:Finset V) :
    (f S:ℝ)≤Real.exp (potential I S) := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hS:S.Nonempty
  · obtain ⟨v,hv,hdrop⟩:=exists_good_drop I S hS hIr hSymm
    have hlt: S.erase v ⊂ S:=Finset.erase_ssubset hv
    have hb:=ih _ hlt
    have hr:0<(width I S v:ℝ):=by exact_mod_cast width_pos I S v
    calc
      _ ≤ (width I S v:ℝ)*(f (S.erase v):ℝ) := by exact_mod_cast hf S v hv
      _ ≤ (width I S v:ℝ)*Real.exp (potential I (S.erase v)) := by gcongr
      _ = Real.exp (Real.log (width I S v:ℝ)+potential I (S.erase v)) := by rw [Real.exp_add,Real.exp_log hr]
      _ ≤ _ := by gcongr; linarith
  · have he: S=∅:=Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simpa [potential] using (show (f ∅:ℝ)≤1 by exact_mod_cast hf0)

end
end MPI
