import RecoveredActualMaskLower
open Real Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2800000
namespace FranklRecovery.Features
open FranklEntropy RecoveredMask Rank Scalar

def oavg (n:ℕ)(F:Equiv.Perm (Fin n)→ℝ):ℝ:=(∑σ,F σ)/(n.factorial:ℝ)
def cavg (n:ℕ)(t:ℝ)(F:Fin (n+1)→Equiv.Perm (Fin n)→ℝ):ℝ:=
  ∑k:Fin (n+1),mass n k t/(n.factorial:ℝ)*(∑σ,F k σ)

theorem oavg_add (n:ℕ)(F G:Equiv.Perm (Fin n)→ℝ):
    oavg n (fun σ=>F σ+G σ)=oavg n F+oavg n G:=by
  unfold oavg
  rw [Finset.sum_add_distrib,add_div]

theorem oavg_mul (n:ℕ)(c:ℝ)(F:Equiv.Perm (Fin n)→ℝ):
    oavg n (fun σ=>c*F σ)=c*oavg n F:=by
  unfold oavg
  rw [←Finset.mul_sum,mul_div_assoc]

theorem oavg_const (n:ℕ)(c:ℝ):oavg n (fun _=>c)=c:=by
  unfold oavg
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have h:(n.factorial:ℝ)≠0:=by positivity
  field_simp

theorem oavg_mono (n:ℕ)(F G:Equiv.Perm (Fin n)→ℝ)(h:∀σ,F σ≤G σ):
    oavg n F≤oavg n G:=div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _=>h σ)) (Nat.cast_nonneg _)

theorem oavg_sum {A:Type}[Fintype A](n:ℕ)(F:Equiv.Perm (Fin n)→A→ℝ):
    oavg n (fun σ=>∑a,F σ a)=∑a,oavg n (fun σ=>F σ a):=by
  unfold oavg
  rw [Finset.sum_comm]
  simp_rw [div_eq_mul_inv,Finset.sum_mul]

theorem cavg_eq (n:ℕ)(t:ℝ)(F:Fin (n+1)→Equiv.Perm (Fin n)→ℝ):
    cavg n t F=∑k:Fin (n+1),mass n k t*oavg n (F k):=by
  unfold cavg oavg
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem cavg_add (n:ℕ)(t:ℝ)(F G:Fin (n+1)→Equiv.Perm (Fin n)→ℝ):
    cavg n t (fun k σ=>F k σ+G k σ)=cavg n t F+cavg n t G:=by
  simp_rw [cavg_eq,oavg_add,mul_add,Finset.sum_add_distrib]

theorem cavg_mul (n:ℕ)(t c:ℝ)(F:Fin (n+1)→Equiv.Perm (Fin n)→ℝ):
    cavg n t (fun k σ=>c*F k σ)=c*cavg n t F:=by
  simp_rw [cavg_eq,oavg_mul,mul_left_comm (mass n _ t) c,←Finset.mul_sum]

theorem cavg_indep (n:ℕ)(t:ℝ)(F:Equiv.Perm (Fin n)→ℝ):
    cavg n t (fun _ σ=>F σ)=oavg n F:=by
  rw [cavg_eq,←Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun k=>mass n k t),mass_sum,one_mul]

theorem cavg_const (n:ℕ)(t c:ℝ):cavg n t (fun _ _=>c)=c:=by rw [cavg_indep,oavg_const]

theorem cavg_mono (n:ℕ)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)
    (F G:Fin (n+1)→Equiv.Perm (Fin n)→ℝ)(h:∀k σ,F k σ≤G k σ):
    cavg n t F≤cavg n t G:=by
  rw [cavg_eq,cavg_eq]
  exact Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (oavg_mono n _ _ (h k)) (mass_nonneg n k ht))

theorem cavg_early (n:ℕ)(t:ℝ)(φ:(Fin (n+1)→Bool)→Fin (n+1)→ℝ):
    cavg (n+1) t (fun k σ=>freshSum (n+1) k σ φ)=
      (1-t)*∑j:Fin (n+1),dens n j t*
        oavg (n+1) (fun σ=>φ (maskAt (n+1) j σ) (σ j)):=by
  unfold cavg oavg
  let d:ℝ:=((n+1).factorial:ℝ)⁻¹
  have E: (∑k:Fin (n+2),mass (n+1) k t/((n+1).factorial:ℝ)*(∑σ,freshSum (n+1) k σ φ))=
      d*(∑k:Fin (n+2),mass (n+1) k t*(∑σ,freshSum (n+1) k σ φ)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold d
    ring
  rw [E,early_rank_fubini]
  simp_rw [div_eq_mul_inv,←mul_assoc,←Finset.sum_mul]
  unfold d
  ring

theorem cavg_late (n:ℕ)(t:ℝ)(F:Equiv.Perm (Fin (n+1))→Fin (n+1)→ℝ):
    cavg (n+1) t (fun k σ=>∑j:Fin (n+1),if k.val≤j.val then F σ j else 0)=
      ∑j:Fin (n+1),surv n j t*oavg (n+1) (fun σ=>F σ j):=by
  unfold cavg oavg
  let d:ℝ:=((n+1).factorial:ℝ)⁻¹
  have E:(∑k:Fin (n+2),mass (n+1) k t/((n+1).factorial:ℝ)*
      ∑σ:Equiv.Perm (Fin (n+1)),∑j:Fin (n+1),if k.val≤j.val then F σ j else 0)=
      d*(∑k:Fin (n+2),mass (n+1) k t*∑j:Fin (n+1),if k.val≤j.val then (∑σ,F σ j) else 0):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    have H(j:Fin (n+1)):(∑σ:Equiv.Perm (Fin (n+1)),if k.val≤j.val then F σ j else 0)=
        if k.val≤j.val then (∑σ,F σ j) else 0:=by split <;> simp_all
    simp_rw [H]
    unfold d
    ring
  rw [E,late_rank_fubini]
  simp_rw [div_eq_mul_inv,←mul_assoc,←Finset.sum_mul]
  unfold d
  ring

#print axioms cavg_early
#print axioms cavg_late
end FranklRecovery.Features
