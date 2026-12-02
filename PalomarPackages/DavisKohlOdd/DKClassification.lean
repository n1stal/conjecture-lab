module
public import DKInteger
@[expose] public section
namespace DK
open Finset BigOperators
def natLift {n:ℕ} (x:Fin n→ℕ) : Fin n→ℝ := fun i=>x i
noncomputable def halfLift {n:ℕ} (x:Fin n→ℕ) : Fin n→ℝ := fun i=>(x i:ℝ)+1/2
lemma int_vec_nat {n:ℕ} {d:Fin n→ℝ} (hi:∀ i,integral (d i)) (hn:∀ i,0≤d i) :
    ∃ k:Fin n→ℕ,d=natLift k := by
  choose k hk using fun i=>integral_to_nat (hi i) (hn i)
  exact ⟨k,funext hk⟩
lemma half_vec_nat {n:ℕ} {d:Fin n→ℝ} (hi:∀ i,integral (d i-1/2)) (hn:∀ i,0<d i) :
    ∃ k:Fin n→ℕ,d=halfLift k := by
  have hn':∀ i,0≤d i-1/2:=by
    intro i
    obtain ⟨k,hk⟩:=hi i
    have h: (-1:ℝ)<(k:ℝ):=by linarith [hn i]
    have h':(-1:ℤ)<k:=by exact_mod_cast h
    have hk0:0≤k:=by omega
    rw [hk];exact_mod_cast hk0
  obtain ⟨k,hk⟩:=int_vec_nat hi hn'
  refine ⟨k,?_⟩
  funext i
  have hi:=congrFun hk i
  dsimp [halfLift,natLift] at hi ⊢
  linarith
lemma linear_dichotomy {n:ℕ} (hn:Even n) {x:Fin (n+1)→ℕ} {d:Fin (n+1)→ℝ}
    (h:∀ i,(x i:ℝ)=d i+d (prv i)) (hp:∀ i,0<d i) :
    (∃ k:Fin (n+1)→ℕ,d=natLift k) ∨ (∃ k:Fin (n+1)→ℕ,d=halfLift k) := by
  obtain ⟨q,hq⟩:=integral_to_nat (linear_double_integral hn h 0) (by linarith [hp 0])
  rcases Nat.even_or_odd q with he|ho
  · left
    obtain ⟨r,hr⟩:=he
    have hi:integral (d 0):=by
      refine ⟨(r:ℤ),?_⟩
      have hh: (q:ℝ)=2*(r:ℝ):=by exact_mod_cast (show q=2*r by omega)
      rw [hh] at hq
      push_cast
      linarith
    have ha:∀ i,integral (d i):=by
      apply all_of_nxt (P:=fun i=>integral (d i)) _ ⟨0,hi⟩
      intro i hi
      have he:=h (nxt i)
      rw [prv_nxt] at he
      have hh:d (nxt i)=(x (nxt i):ℝ)-d i:=by linarith
      rw [hh]
      exact integral_sub (integral_nat _) hi
    exact int_vec_nat ha (fun i=>(hp i).le)
  · right
    obtain ⟨r,hr⟩:=ho
    have hi:integral (d 0-1/2):=by
      refine ⟨(r:ℤ),?_⟩
      have hh:(q:ℝ)=2*(r:ℝ)+1:=by exact_mod_cast hr
      rw [hh] at hq
      push_cast
      linarith
    have ha:∀ i,integral (d i-1/2):=by
      apply all_of_nxt (P:=fun i=>integral (d i-1/2)) _ ⟨0,hi⟩
      intro i hi
      have he:=h (nxt i)
      rw [prv_nxt] at he
      have hh:d (nxt i)-1/2=(x (nxt i):ℝ)-1-(d i-1/2):=by linarith
      rw [hh]
      exact integral_sub (integral_sub (integral_nat _) (show integral (1:ℝ) by simpa using integral_nat 1)) hi
    exact half_vec_nat ha hp
theorem cyclic_classify {n:ℕ} (hn:Even n) {x:Fin (n+1)→ℕ} {d:Fin (n+1)→ℝ}
    (hd:cyclic (natLift x) d) :
    (∃ k:Fin (n+1)→ℕ,d=natLift k) ∨ (∃ k:Fin (n+1)→ℕ,d=halfLift k) := by
  by_cases hz:∃ i,d i=0
  · exact Or.inl (int_vec_nat (cyclic_integral_of_zero hd hz) (cyclic_nonneg hd))
  · have hp:∀ i,0<d i:=fun i=>lt_of_le_of_ne (cyclic_nonneg hd i) (fun h=>hz ⟨i,h.symm⟩)
    exact linear_dichotomy hn (fun i=>cyclic_linear hd (hp i)) hp
theorem nat_half_disjoint {n:ℕ} (a b:Fin (n+1)→ℕ) : natLift a≠halfLift b := by
  intro h
  have he:=congrFun h 0
  dsimp [natLift,halfLift] at he
  have hz:(2*a 0:ℕ)=2*b 0+1:=by
    exact_mod_cast (show (2:ℝ)*a 0=2*b 0+1 by linarith)
  omega
lemma half_sum {n:ℕ} (r:Fin n→ℕ) :
    (∑ i,halfLift r i)=(∑ i,(r i:ℝ))+(n:ℝ)/2 := by
  simp [halfLift,sum_add_distrib,div_eq_mul_inv]
lemma half_cycle {n:ℕ} (r:Fin n→ℕ) (i:Fin n) :
    natLift (fun j=>r j+r (prv j)+1) i=halfLift r i+halfLift r (prv i) := by
  simp only [natLift,halfLift,Nat.cast_add,Nat.cast_one];ring
lemma half_cyclic {n:ℕ} (r:Fin n→ℕ) : cyclic (natLift (fun j=>r j+r (prv j)+1)) (halfLift r) := by
  intro i
  have he:=half_cycle r i
  rw [he,max_eq_right]
  · ring
  · have h:0≤halfLift r i:=by dsimp [halfLift];positivity
    linarith
#print axioms cyclic_classify
#print axioms nat_half_disjoint
end DK
