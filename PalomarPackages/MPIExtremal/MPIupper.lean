module
public import MPIbalance
@[expose] public section
open Finset
namespace MPI
section
variable {V:Type*} [DecidableEq V] (I:V→V→Prop) [DecidableRel I]

/-- Width total for an incomparability relation. -/
def totalWidths (S:Finset V):ℕ := ∑ v∈S,width I S v

omit [DecidableEq V] in
lemma potential_le_two_sizes (S:Finset V) (q a b:ℕ)
    (hq:0<q) (hn:S.card=a+b) (ht:totalWidths I S≤a*q+b*(q+1)) :
    potential I S≤(a:ℝ)*phi q+(b:ℝ)*phi (q+1) := by
  unfold potential
  have hsum: ∑ v∈S, phi (width I S v) ≤
      ∑ v∈S, (phi q+((width I S v:ℝ)-q)*delta q) :=
    sum_le_sum (fun v _=>phi_support q _ hq (width_pos I S v))
  have hsumEq:
      ∑ v∈S, (phi q+((width I S v:ℝ)-q)*delta q)=
      (S.card:ℝ)*phi q+((totalWidths I S:ℝ)-(S.card:ℝ)*q)*delta q := by
    rw [sum_add_distrib,←sum_mul,sum_sub_distrib]
    simp [totalWidths]
  rw [hsumEq] at hsum
  have hnr:(S.card:ℝ)=(a:ℝ)+b:=by exact_mod_cast hn
  have htr:(totalWidths I S:ℝ)≤(a:ℝ)*q+b*((q:ℝ)+1):=by exact_mod_cast ht
  have hbb:(totalWidths I S:ℝ)-(S.card:ℝ)*q≤b := by rw [hnr]; linarith
  have hd:=delta_nonneg q hq
  have hmul:=mul_le_mul_of_nonneg_right hbb hd
  unfold delta at hmul
  rw [hnr] at hsum hmul
  unfold delta at hsum
  linarith

/-- Abstract extremal upper bound whenever the count has the insertion recurrence. -/
theorem balanced_upper (f:Finset V→ℕ) (hf0:f ∅≤1)
    (hf:∀ S:Finset V, ∀ v∈S, f S≤width I S v*f (S.erase v))
    (hIr:∀ v,¬I v v) (hSymm:∀ u v,I u v↔I v u)
    (S:Finset V) (k q r:ℕ) (hr:r≤k) (hn:S.card=k*q+r)
    (ht:totalWidths I S≤(k-r)*q^2+r*(q+1)^2) :
    f S≤q.factorial^(k-r)*(q+1).factorial^r := by
  have hpot :=exp_upper I f hf0 hf hIr hSymm S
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
    rw [hzero,Real.exp_zero] at hpot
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
    exact_mod_cast hpot.trans hE
end
end MPI
