module
public import QHitRows
public import QHitWeight
@[expose] public section
namespace QHit
open Polynomial Finset Classical
open scoped BigOperators
noncomputable section
variable {K V:Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

def CoeffNonneg (p:ℚ[X]) : Prop := ∀ i,0≤p.coeff i

theorem coeffNonneg_sum {ι:Type*} (s:Finset ι) (f:ι→ℚ[X])
    (h:∀x∈s,CoeffNonneg (f x)) : CoeffNonneg (∑x∈s,f x) := by
  intro i
  rw [finsetSum_coeff]
  exact sum_nonneg (fun x hx => h x hx i)

theorem coeffNonneg_add {p q:ℚ[X]} (hp:CoeffNonneg p) (hq:CoeffNonneg q) : CoeffNonneg (p+q) := by
  intro i; rw [coeff_add]; exact add_nonneg (hp i) (hq i)

theorem coeffNonneg_X_mul {p:ℚ[X]} (hp:CoeffNonneg p) : CoeffNonneg (X*p) := by
  intro i; cases i with
  | zero => rw [coeff_X_mul_zero]
  | succ i => rw [coeff_X_mul]; exact hp i

theorem coeffNonneg_C_mul {p:ℚ[X]} {c:ℚ} (hc:0≤c) (hp:CoeffNonneg p) : CoeffNonneg (C c*p) := by
  intro i; rw [coeff_C_mul]; exact mul_nonneg hc (hp i)

theorem coeffNonneg_of_C_mul {p:ℚ[X]} {c:ℚ} (hc:0<c) (hp:CoeffNonneg (C c*p)) : CoeffNonneg p := by
  intro i
  have h := hp i
  rw [coeff_C_mul] at h
  exact nonneg_of_mul_nonneg_right h hc

theorem coeffNonneg_zero : CoeffNonneg (0:ℚ[X]) := by intro i; simp
theorem coeffNonneg_one : CoeffNonneg (1:ℚ[X]) := by
  intro i; cases i <;> norm_num [coeff_one]
theorem coeffNonneg_compScale {q:ℕ} {p:ℚ[X]} (hp:CoeffNonneg p) : CoeffNonneg (p.comp (C ((q:ℚ)⁻¹)*X)) :=
  comp_q_pos_coeff p hp

theorem count_span_nonzero (S:Submodule K V) :
    ((univ:Finset V).filter (fun v=>v∈S∧v≠0)).card=Fintype.card K ^ Module.finrank K S-1 := by
  classical
  have he : (univ:Finset V).filter (fun v=>v∈S∧v≠0) = ((univ:Finset V).filter (·∈S)).erase 0 := by
    ext v; simp [and_comm]
  rw [he,card_erase_of_mem (by simp),←Fintype.card_subtype,Module.card_eq_pow_finrank (K:=K)]

theorem count_span_outside (S:Submodule K V) :
    ((univ:Finset V).filter (·∉S)).card=Fintype.card K ^ Module.finrank K V-Fintype.card K ^ Module.finrank K S := by
  classical
  have he : (univ:Finset V).filter (·∉S) = ((univ:Finset V).filter (·∈S))ᶜ := by ext v; simp
  rw [he,card_compl,←Fintype.card_subtype,Module.card_eq_pow_finrank (K:=K) (V:=V),
    Module.card_eq_pow_finrank (K:=K) (V:=S)]

theorem average_linear (S:Submodule K V) (hr:Module.finrank K S < Module.finrank K V)
    (g:V→ℚ[X])
    (hg:∀v:V,v≠0 →
      weight (Fintype.card K) (Module.finrank K V) 1 * g v =
      if v∈S then weight (Fintype.card K) (Module.finrank K V) (Module.finrank K S)
      else weight (Fintype.card K) (Module.finrank K V) (Module.finrank K S+1)) :
    (∑ v:V, if v=0 then 0 else g v) =
      C ((Fintype.card K:ℚ)^(Module.finrank K V)-1)*
      weight (Fintype.card K) (Module.finrank K V) (Module.finrank K S) := by
  classical
  let q:=Fintype.card K
  let n:=Module.finrank K V
  let r:=Module.finrank K S
  have hq:1<q := Fintype.one_lt_card
  have hn:0<n := by omega
  apply mul_left_cancel₀ (weight_one_ne_zero hq hn)
  rw [mul_sum]
  calc
    _ = ∑ v:V, ((if v∈S∧v≠0 then weight q n r else 0) +
                    (if v∉S then weight q n (r+1) else 0)) := by
      apply sum_congr rfl
      intro v _
      by_cases hz:v=0
      · subst v; simp
      · have h := hg v hz
        by_cases hs:v∈S <;> simp [hz,hs,h,q,n,r]
    _ = (∑ v∈(univ:Finset V).filter (fun v=>v∈S∧v≠0),weight q n r)
          +(∑ v∈(univ:Finset V).filter (·∉S),weight q n (r+1)) := by
      rw [sum_add_distrib,←sum_filter,←sum_filter]
    _ = C ((q:ℚ)^r-1)*weight q n r+C ((q:ℚ)^n-(q:ℚ)^r)*weight q n (r+1) := by
      rw [sum_const,sum_const,count_span_nonzero,count_span_outside]
      change (q^r-1) • weight q n r + (q^n-q^r) • weight q n (r+1) = _
      rw [nsmul_eq_mul,nsmul_eq_mul]
      have h1:1≤q^r := Nat.one_le_pow _ _ (by omega)
      have h2:q^r≤q^n := Nat.pow_le_pow_right (by omega) hr.le
      push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
      simp only [map_sub,map_pow,map_one,←map_natCast C]
    _ = _ := by rw [weight_avg hq hr]; ring

#print axioms average_linear
end
end QHit
