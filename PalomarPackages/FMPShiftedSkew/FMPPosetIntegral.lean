module
public import FMPPosetPolynomial
@[expose] public section
namespace FMPCoproduct
open Polynomial Finset FMPAlgebra
noncomputable section
set_option maxHeartbeats 1000000

def NatExpansion (d:ℕ) (P:ℚ[X]):Prop :=
  ∃ a:ℕ→ℕ,P=∑ k∈range (d+1),C (a k:ℚ)*chooseP 0 k

theorem natExpansion_zero (d:ℕ):NatExpansion d 0 := ⟨fun _=>0,by simp⟩

theorem natExpansion_one : NatExpansion 0 1:=⟨fun _=>1,by simp [chooseP_zero]⟩

theorem natExpansion_mono {d e:ℕ} (hde:d≤e) {P:ℚ[X]} (h:NatExpansion d P):
    NatExpansion e P := by
  obtain ⟨a,rfl⟩:=h
  refine ⟨fun k=>if k≤d then a k else 0,?_⟩
  calc
    _ = ∑ k∈range (d+1),C ((if k≤d then a k else 0:ℕ):ℚ)*chooseP 0 k := by
      apply sum_congr rfl
      intro k hk
      rw [ite_eq_left (by have := mem_range.mp hk; omega)]
    _ = _ := by
      apply sum_subset (range_subset_range.mpr (by omega))
      intro k hk hn
      have h:¬ k≤d:=by simpa using hn
      simp [h]

theorem natExpansion_add {d:ℕ} {P Q:ℚ[X]} (hP:NatExpansion d P)(hQ:NatExpansion d Q):
    NatExpansion d (P+Q):=by
  obtain ⟨a,rfl⟩:=hP
  obtain ⟨b,rfl⟩:=hQ
  refine ⟨fun k=>a k+b k,?_⟩
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp [add_mul]

theorem natExpansion_sum {ι:Type*} {d:ℕ} (S:Finset ι) (P:ι→ℚ[X])
    (h:∀i∈S,NatExpansion d (P i)):
    NatExpansion d (∑i∈S,P i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [natExpansion_zero]
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact natExpansion_add (h i (mem_insert_self _ _)) (ih (fun j hj=> h j (mem_insert_of_mem hj)))

theorem sumPoly_zero' : sumPoly (0:ℚ[X])=0 := by
  apply eval_nat_ext
  intro t
  rw [sumPoly_eval]
  simp

theorem sumPoly_sum {ι:Type*}(S:Finset ι)(P:ι→ℚ[X]):
    sumPoly (∑i∈S,P i)=∑i∈S,sumPoly (P i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [sumPoly_zero']
  | insert i S hi ih => rw [sum_insert hi,sumPoly_add,ih,sum_insert hi]

theorem sumPoly_choose_zero (k:ℕ):sumPoly (chooseP 0 k)=chooseP 0 (k+1) := by
  rw [sumPoly_chooseP]
  have hz : (chooseP 0 (k+1)).eval 0=0 := by
    rw [←coeff_zero_eq_eval_zero]
    simpa using chooseP_const 0 (k+1)
  simp [hz]

theorem natExpansion_sumPoly {d:ℕ} {P:ℚ[X]} (h:NatExpansion d P):
    NatExpansion (d+1) (sumPoly P) := by
  obtain ⟨a,rfl⟩:=h
  refine ⟨fun k=>if k=0 then 0 else a (k-1),?_⟩
  rw [sumPoly_sum]
  simp_rw [sumPoly_C_mul,sumPoly_choose_zero]
  conv_rhs => rw [Finset.sum_range_succ']
  simp

variable {V:Type*} [DecidableEq V] (R:V→V→Prop)

theorem omegaPoly_step {U:Finset V} (hU:U.Nonempty):
    omegaPoly R U = sumPoly (∑ I∈(ideals R U).erase U,omegaPoly R I) := by
  apply eval_nat_ext
  intro t
  induction t with
  | zero => rw [sumPoly_eval,omegaPoly_eval,count_zero R hU]; simp
  | succ t ih =>
    rw [sumPoly_eval,sum_range_succ,←sumPoly_eval,←ih,omegaPoly_eval,omegaPoly_eval,count_step]
    push_cast
    congr 1
    change _ = (evalRingHom (t:ℚ)) _
    rw [map_sum]
    apply sum_congr rfl
    intro I _
    exact (omegaPoly_eval R I t).symm

theorem omegaPoly_NatExpansion (U:Finset V):NatExpansion U.card (omegaPoly R U) := by
  classical
  induction hn:U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases he:U=∅
    · subst U
      rw [omegaPoly_empty,card_empty] at *
      subst n
      exact natExpansion_one
    have hU:U.Nonempty:=nonempty_iff_ne_empty.mpr he
    have hnpos:0<n:=by rw [←hn]; exact card_pos.mpr hU
    have hs:NatExpansion (n-1) (∑I∈(ideals R U).erase U,omegaPoly R I) := by
      apply natExpansion_sum
      intro I hI
      have hd:I.card<n:=by
        rw [←hn]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨((mem_ideals R).mp (mem_erase.mp hI).2).1,(mem_erase.mp hI).1⟩)
      exact natExpansion_mono (by omega) (ih I.card hd I rfl)
    rw [omegaPoly_step R hU]
    have h:=natExpansion_sumPoly hs
    rwa [show n-1+1=n by omega] at h

theorem chooseP_scaled_integral {k d:ℕ} (hkd:k≤d) (j:ℕ):
    ∃ z:ℤ,(d.factorial:ℚ)*(chooseP 0 k).coeff j=z := by
  obtain ⟨a,ha⟩:=Nat.factorial_dvd_factorial hkd
  let Q := descPochhammer ℤ k
  have hp: (Q.map (Int.castRingHom ℚ)) = C (k.factorial:ℚ)*chooseP 0 k := by
    rw [chooseP_scaled]
    exact descPochhammer_map _ _
  have hc:=congrArg (fun P:ℚ[X]=>P.coeff j) hp
  rw [coeff_map,coeff_C_mul] at hc
  refine ⟨(a:ℤ)*Q.coeff j,?_⟩
  rw [ha,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  change ((k.factorial:ℚ)*(a:ℚ))*(chooseP 0 k).coeff j=(a:ℚ)*(Int.castRingHom ℚ) (Q.coeff j)
  rw [hc]
  ring

/-- Exact factorial integrality for every finite relation's order polynomial. -/
theorem scaled_integral (U:Finset V) (j:ℕ):
    ∃ z:ℤ,(U.card.factorial:ℚ)*(omegaPoly R U).coeff j=z := by
  classical
  obtain ⟨a,ha⟩:=omegaPoly_NatExpansion R U
  rw [ha,Polynomial.finsetSum_coeff,mul_sum]
  simp only [coeff_C_mul]
  have hex (k:ℕ) (hk:k∈range (U.card+1)) :
      ∃ z:ℤ,(U.card.factorial:ℚ)*((a k:ℚ)*(chooseP 0 k).coeff j)=z := by
    obtain ⟨z,hz⟩:=chooseP_scaled_integral (by simpa using mem_range.mp hk) j
    refine ⟨(a k:ℤ)*z,?_⟩
    rw [Int.cast_mul,Int.cast_natCast,←hz]
    ring
  let z (k:ℕ):ℤ:=if hk:k∈range (U.card+1) then (hex k hk).choose else 0
  refine ⟨∑k∈range (U.card+1),z k,?_⟩
  push_cast
  apply sum_congr rfl
  intro k hk
  unfold z
  rw [dite_eq_left hk]
  exact (hex k hk).choose_spec

#print axioms scaled_integral
end
end FMPCoproduct
