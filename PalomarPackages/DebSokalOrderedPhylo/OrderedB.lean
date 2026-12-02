module
public import OrderedA
public import Ratios
@[expose] public section
namespace OrderedPhylo

def M (i k:ℕ) : ℚ := if i%2=0 then T (i/2) k else R ((i+1)/2) k
def w (i:ℕ) : ℚ := if i%2=0 then r (i/2) else q ((i+1)/2)

lemma M_even (m k:ℕ) : M (2*m) k=T m k := by
  unfold M
  rw [ite_eq_left (by omega),show (2*m)/2=m by omega]
lemma M_odd (m k:ℕ) : M (2*m+1) k=R (m+1) k := by
  unfold M
  rw [ite_eq_right (by omega),show (2*m+1+1)/2=m+1 by omega]
lemma w_even (m:ℕ) : w (2*m)=r m := by
  unfold w; rw [ite_eq_left (by omega),show (2*m)/2=m by omega]
lemma w_odd (m:ℕ) : w (2*m+1)=q (m+1) := by
  unfold w; rw [ite_eq_right (by omega),show (2*m+1+1)/2=m+1 by omega]
lemma w_nonneg (i:ℕ) : 0≤w i := by unfold w; split; exact r_nonneg _; exact q_nonneg _
lemma M_zero_k (i:ℕ) : M i 0=1 := by unfold M; split; exact T_zero_k _; exact R_zero_k _
lemma M_zero_row (k:ℕ) : M 0 k = if k=0 then 1 else 0 := by
  cases k with
  | zero => simp [M_zero_k]
  | succ k => rw [show 0=2*0 by rfl,M_even,T_zero _ _ (by omega)]; simp
lemma M_rec (i j:ℕ) : M (i+1) (j+1)= M i (j+1)+ w (i+1)*M (i-1) j := by
  by_cases h : i%2=0
  · obtain ⟨m,hm⟩ : ∃ m, i=2*m := ⟨i/2,by omega⟩
    subst i
    rw [M_odd,M_even,w_odd,R_rec]
    cases m with
    | zero =>
      congr 1
      congr 1
      cases j with
      | zero => simp [R_zero_k,M_zero_k]
      | succ j => rw [R_zero _ _ (by omega)]; simp [M_zero_row]
    | succ m => rw [show 2*(m+1)-1=2*m+1 by omega,M_odd]
  · obtain ⟨m,hm⟩ : ∃ m, i=2*m+1 := ⟨i/2,by omega⟩
    subst i
    rw [show 2*m+1+1=2*(m+1) by omega,M_even,M_odd,w_even,T_rec _ _ (by omega)]
    rw [show 2*m+1-1=2*m by omega,M_even,show m+1-1=m by omega]

lemma M_tp : TP M := tp_matching M w w_nonneg M_zero_row M_zero_k M_rec
lemma R_eq_M (m k:ℕ) : R m k=M (2*m-1) k := by
  cases m with
  | zero =>
    cases k with
    | zero => simp [R_zero_k,M_zero_k]
    | succ k => rw [R_zero _ _ (by omega)]; simp [M_zero_row]
  | succ m => rw [show 2*(m+1)-1=2*m+1 by omega,M_odd]
lemma R_tp : TP R := by
  intro N
  have h : TPM (fun i j => M (2*i-1) j) N :=
    monotoneRows_tp (M_tp (2*N)) (fun m => 2*m-1)
      (by intro a b hab; dsimp; omega) (by intro m hm; omega)
  have he : R = fun i j => M (2*i-1) j := by funext i j; exact R_eq_M i j
  rwa [← he] at h

def Dia (n:ℕ) : ℚ := ((2*n).factorial:ℚ)/(n.factorial:ℚ)
lemma Dia_nonneg (n:ℕ) : 0≤Dia n := by unfold Dia; positivity

lemma Drev_eq : Drev = fun n k => Dia n * R (n-1) k := by
  funext n k
  cases n with
  | zero =>
    cases k with
    | zero => norm_num [Drev,D,Dia,R_zero_k]
    | succ k => simp [Drev,Dia,R_zero _ _ (by omega : 0<k+1)]
  | succ m =>
    by_cases hk : k≤m
    · unfold Drev
      rw [ite_eq_left (by omega : k≤m+1)]
      rw [show m+1-k=(m-k)+1 by omega]
      simp only [D, Nat.add_sub_cancel]
      unfold Dia R c
      rw [Nat.choose_symm hk]
      rw [ratChoose (m+1) k (by omega),ratChoose (2*m+2) k (by omega)]
      rw [show m+(m-k)+2=2*m+2-k by omega,show m-k+1=m+1-k by omega,
        show 2*(m+1)=2*m+2 by omega]
      have h1 : (k.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have h2 : ((m+1-k).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+1-k)
      have h3 : ((m+1).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+1)
      have h4 : ((2*m+2).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*m+2)
      have h5 : ((2*m+2-k).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*m+2-k)
      field_simp [h1,h2,h3,h4,h5]
    · rw [show m+1-1=m by omega,R_zero _ _ (by omega),mul_zero]
      unfold Drev
      by_cases h : k≤m+1
      · rw [ite_eq_left h,show m+1-k=0 by omega]; rfl
      · rw [ite_eq_right h]

/-- Deb–Sokal Conjecture 4.17(b). -/
theorem ordered_reversed_tp_proof : TP Drev := by
  intro N
  have hR : TPM (fun i j => R (i-1) j) N := monotoneRows_tp (R_tp N) (fun i => i-1)
    (fun _ _ h => Nat.sub_le_sub_right h 1) (fun i hi => by omega)
  have h := rowScale_tp hR Dia Dia_nonneg
  rwa [← Drev_eq] at h
#print axioms ordered_reversed_tp_proof
end OrderedPhylo
