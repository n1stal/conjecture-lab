module
public import MPIupper
@[expose] public section
open Finset
namespace MPI
section
variable {V:Type*} [DecidableEq V] (I:V→V→Prop) [DecidableRel I]

/-- Lower induction for a count with insertion ratio at least n/(degree+1). -/
theorem exp_lower (f:Finset V→ℕ) (hf0:1≤f ∅)
    (hf:∀ S:Finset V, ∀ v∈S, S.card*f (S.erase v)≤width I S v*f S)
    (hIr:∀v,¬I v v) (hSymm:∀u v,I u v↔I v u) (S:Finset V) :
    (S.card.factorial:ℝ)≤(f S:ℝ)*Real.exp (potential I S) := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hS:S.Nonempty
  · obtain ⟨v,hv,hdrop⟩:=exists_good_drop I S hS hIr hSymm
    have hlt: S.erase v ⊂ S:=Finset.erase_ssubset hv
    have hb:=ih _ hlt
    have hr:0<(width I S v:ℝ):=by exact_mod_cast width_pos I S v
    have hcard:(S.erase v).card+1=S.card:=by
      rw [card_erase_of_mem hv]
      have :=card_pos.mpr hS
      omega
    calc
      _ = (S.card:ℝ)*((S.erase v).card.factorial:ℝ) := by
        rw [←hcard,Nat.factorial_succ,Nat.cast_mul]
      _ ≤ (S.card:ℝ)*((f (S.erase v):ℝ)*Real.exp (potential I (S.erase v))) := by gcongr
      _ = ((S.card:ℝ)*(f (S.erase v):ℝ))*Real.exp (potential I (S.erase v)) := by ring
      _ ≤ ((width I S v:ℝ)*(f S:ℝ))*Real.exp (potential I (S.erase v)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact_mod_cast hf S v hv
      _ = (f S:ℝ)*Real.exp (Real.log (width I S v:ℝ)+potential I (S.erase v)) := by
        rw [Real.exp_add,Real.exp_log hr]
        ring
      _ ≤ _ := by gcongr; linarith
  · have he:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simpa [potential] using (show (1:ℝ)≤f ∅ by exact_mod_cast hf0)

theorem balanced_lower_product (f:Finset V→ℕ) (hf0:1≤f ∅)
    (hf:∀ S:Finset V, ∀ v∈S, S.card*f (S.erase v)≤width I S v*f S)
    (hIr:∀v,¬I v v) (hSymm:∀u v,I u v↔I v u)
    (S:Finset V) (k q r:ℕ) (hr:r≤k) (hn:S.card=k*q+r)
    (ht:totalWidths I S≤(k-r)*q^2+r*(q+1)^2) :
    S.card.factorial≤f S*(q.factorial^(k-r)*(q+1).factorial^r) := by
  have hpot :=exp_lower I f hf0 hf hIr hSymm S
  by_cases hq:q=0
  · subst q
    simp at hn ht ⊢
    have huv:∀v∈S,width I S v =1:=by
      intro v hv
      have hsum:∑ u∈S,(1:ℕ)≤∑ u∈S,width I S u:=sum_le_sum (fun u _=>width_pos I S u)
      have hsumEq:∑ u∈S,width I S u=∑ u∈S,(1:ℕ):=by
        apply le_antisymm _ hsum
        simpa [totalWidths,hn] using ht
      by_contra h
      have hlt:1<width I S v:=by have :=width_pos I S v; omega
      have he : (∑ u∈S,(1:ℕ)) < ∑ u∈S,width I S u :=
        sum_lt_sum (fun u _=>width_pos I S u) ⟨v,hv,hlt⟩
      rw [hsumEq] at he
      exact (lt_irrefl _) he
    have hzero:potential I S=0 :=by
      unfold potential
      apply sum_eq_zero
      intro v hv
      rw [huv v hv]
      simp [phi]
    rw [hzero,Real.exp_zero,mul_one] at hpot
    exact_mod_cast hpot
  · let a:ℕ:=(k-r)*q
    let b:ℕ:=r*(q+1)
    have hab:S.card=a+b := by
      dsimp [a,b]
      rw [hn,Nat.mul_add,Nat.mul_one,←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hr]
    have htab:totalWidths I S≤a*q+b*(q+1):=by
      dsimp [a,b]
      simpa [pow_two,Nat.mul_assoc] using ht
    have h:=potential_le_two_sizes I S q a b (by omega) hab htab
    have hcalc:(a:ℝ)*phi q+(b:ℝ)*phi (q+1)=
        ((k-r:ℕ):ℝ)*Real.log (q.factorial:ℝ)+(r:ℝ)*Real.log ((q+1).factorial:ℝ) := by
      dsimp [a,b]
      push_cast
      have h1:=mul_phi q
      have h2:=mul_phi (q+1)
      push_cast at h2
      calc
        _ = ((k-r:ℕ):ℝ)*((q:ℝ)*phi q)+(r:ℝ)*(((q:ℝ)+1)*phi (q+1)) := by ring
        _ = _ := by rw [h1,h2]
    rw [hcalc] at h
    have hE:=Real.exp_le_exp.mpr h
    have hEcalc: Real.exp (((k-r:ℕ):ℝ)*Real.log (q.factorial:ℝ)+
        (r:ℝ)*Real.log ((q+1).factorial:ℝ))=
      ((q.factorial^(k-r)*(q+1).factorial^r:ℕ):ℝ) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity),
          Real.exp_log (by positivity)]
      push_cast
      rfl
    rw [hEcalc] at hE
    have hF:=mul_le_mul_of_nonneg_left hE (by positivity : 0≤(f S:ℝ))
    exact_mod_cast hpot.trans hF
end
end MPI
