module

public import LadderStandard
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace VerkamaSharp

open D5.S3.Combinatorics.Permutation.Verkama62Local

abbrev Role (N : ℕ) := Fin N × Bool

def posA (i : ℕ) : ℕ := if i = 0 then 0 else 2*i-1
def posB (N i : ℕ) : ℕ := if i+1=N then 2*N-1 else 2*i+2

def rolePos (N : ℕ) (a : Role N) : ℕ :=
  if a.2 then posB N a.1.val else posA a.1.val

theorem rolePos_lt {N : ℕ} (hN : 2 ≤ N) (a : Role N) :
    rolePos N a < 2*N := by
  rcases a with ⟨i,b⟩
  have hi := i.isLt
  cases b <;> simp [rolePos,posA,posB] <;> split <;> omega

theorem posA_mono {i j : ℕ} : posA i < posA j ↔ i < j := by
  simp only [posA]
  split <;> split <;> omega

theorem posB_mono {N i j : ℕ} (hi : i<N) (hj : j<N) :
    posB N i < posB N j ↔ i < j := by
  simp only [posB]
  split <;> split <;> omega

theorem posA_posB {N i j : ℕ} (hN : 2≤N) (hi : i<N) (hj : j<N) :
    posA i < posB N j ↔ i ≤ j+1 := by
  simp only [posA,posB]
  split <;> split <;> omega

theorem posA_ne_posB {N i j : ℕ} (hN : 2≤N) (hi : i<N) (hj : j<N) :
    posA i ≠ posB N j := by
  simp only [posA,posB]
  split <;> split <;> omega

theorem rolePos_injective {N : ℕ} (hN : 2≤N) : Function.Injective (rolePos N) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c
  · apply Prod.ext
    · apply Fin.ext
      change i.val = j.val
      have h := posA_mono (i:=i.val) (j:=j.val)
      have h' := posA_mono (i:=j.val) (j:=i.val)
      change posA i.val = posA j.val at he
      omega
    · rfl
  · change posA i.val = posB N j.val at he
    exact (posA_ne_posB hN hi hj he).elim
  · change posB N i.val = posA j.val at he
    exact (posA_ne_posB hN hj hi he.symm).elim
  · apply Prod.ext
    · apply Fin.ext
      change i.val = j.val
      have h := posB_mono hi hj
      have h' := posB_mono hj hi
      change posB N i.val = posB N j.val at he
      omega
    · rfl

noncomputable def posEquiv {N : ℕ} (hN : 2≤N) : Role N ≃ Fin (2*N) :=
  Equiv.ofBijective (fun a => ⟨rolePos N a, rolePos_lt hN a⟩)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
      intro a b h
      exact rolePos_injective hN (congrArg Fin.val h), by
      simp [Role,Nat.mul_comm]⟩)

/-- Upward and downward swaps are indexed by the block boundary. -/
def UpSwap (k N i : ℕ) : Prop := (i + 1) % (k + 1) = 0 ∧ i + 1 < N
def DownSwap (k i : ℕ) : Prop := i % (k + 1) = 0 ∧ 0 < i

instance (k N i : ℕ) : Decidable (UpSwap k N i) := by unfold UpSwap; infer_instance
instance (k i : ℕ) : Decidable (DownSwap k i) := by unfold DownSwap; infer_instance

def indexSwap (k N : ℕ) (i : Fin N) : Fin N :=
  if hu : UpSwap k N i.val then ⟨i.val+1,hu.2⟩
  else if hd : DownSwap k i.val then ⟨i.val-1,by have := i.isLt; omega⟩
  else i

theorem up_mod {k N i : ℕ} (h : UpSwap k N i) : i%(k+1)=k :=
  Nat.succ_mod_succ_eq_zero_iff.mp h.1

theorem up_not_down {k N i : ℕ} (hk : 1≤k) (hu : UpSwap k N i) : ¬ DownSwap k i := by
  intro hd
  have hm := up_mod hu
  have hm' := hd.1
  omega

theorem down_pred_up {k N i : ℕ} (hi : i<N) (hd : DownSwap k i) :
    UpSwap k N (i-1) := by
  have hpos := hd.2
  have he : i-1+1=i := by omega
  exact ⟨by simpa [he] using hd.1, by omega⟩

theorem swap_involutive {k N : ℕ} (hk : 1≤k) :
    Function.Involutive (indexSwap k N) := by
  intro i
  by_cases hu : UpSwap k N i.val
  · let j : Fin N := ⟨i.val+1,hu.2⟩
    have hjd : DownSwap k j.val := ⟨hu.1,by dsimp [j]; omega⟩
    have hju : ¬ UpSwap k N j.val := fun h => up_not_down hk h hjd
    have he : indexSwap k N i = j := by simp [indexSwap,hu,j]
    rw [he]
    simp only [indexSwap,hju,dif_neg,hjd,dif_pos]
    apply Fin.ext
    simp [j]
  · by_cases hd : DownSwap k i.val
    · let j : Fin N := ⟨i.val-1,by have := i.isLt; omega⟩
      have hju : UpSwap k N j.val := down_pred_up i.isLt hd
      have he : indexSwap k N i = j := by simp [indexSwap,hu,hd,j]
      rw [he]
      simp only [indexSwap,hju,dif_pos]
      apply Fin.ext
      have hp := hd.2
      dsimp [j]
      omega
    · simp [indexSwap,hu,hd]

def indexEquiv (k N : ℕ) (hk : 1≤k) : Fin N ≃ Fin N :=
  (swap_involutive (k:=k) (N:=N) hk).toPerm _

theorem swap_val_close {k N : ℕ} (i : Fin N) :
    (indexSwap k N i).val ≤ i.val+1 ∧ i.val ≤ (indexSwap k N i).val+1 := by
  unfold indexSwap
  split
  · change i.val + 1 ≤ i.val + 1 ∧ i.val ≤ i.val + 2
    omega
  · split
    · change i.val - 1 ≤ i.val + 1 ∧ i.val ≤ i.val - 1 + 1
      omega
    · omega

theorem swap_val_up {k N : ℕ} (i : Fin N) (h : UpSwap k N i.val) :
    (indexSwap k N i).val = i.val+1 := by simp [indexSwap,h]

theorem swap_val_down {k N : ℕ} (hk : 1≤k) (i : Fin N) (h : DownSwap k i.val) :
    (indexSwap k N i).val = i.val-1 := by
  have hu : ¬ UpSwap k N i.val := fun hu => up_not_down hk hu h
  simp [indexSwap,hu,h]

theorem swap_val_fixed {k N : ℕ} (i : Fin N) (hu : ¬UpSwap k N i.val)
    (hd : ¬DownSwap k i.val) : (indexSwap k N i).val = i.val := by
  simp [indexSwap,hu,hd]

def valueRole {k N : ℕ} (hk : 1≤k) : Role N ≃ Role N where
  toFun a := if a.2 then (a.1,false) else (indexSwap k N a.1,true)
  invFun a := if a.2 then (indexSwap k N a.1,false) else (a.1,true)
  left_inv := by rintro ⟨i,b⟩; cases b <;> simp [swap_involutive hk i] <;> rfl
  right_inv := by rintro ⟨i,b⟩; cases b <;> simp [swap_involutive hk i] <;> rfl

noncomputable def familyPerm {k N : ℕ} (hk : 1≤k) (hN : 2≤N) :
    Equiv.Perm (Fin (2*N)) :=
  (posEquiv hN).symm.trans ((valueRole hk).trans (posEquiv hN))

theorem family_valA {k N : ℕ} (hk : 1≤k) (hN : 2≤N) (i : Fin N) :
    (familyPerm hk hN (posEquiv hN (i,false))).val = posB N (indexSwap k N i).val := by
  simp only [familyPerm,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem family_valB {k N : ℕ} (hk : 1≤k) (hN : 2≤N) (i : Fin N) :
    (familyPerm hk hN (posEquiv hN (i,true))).val = posA i.val := by
  simp only [familyPerm,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem role_Apos {N : ℕ} (hN : 2≤N) (i : Fin N) :
    (posEquiv hN (i,false)).val = posA i.val := rfl
theorem role_Bpos {N : ℕ} (hN : 2≤N) (i : Fin N) :
    (posEquiv hN (i,true)).val = posB N i.val := rfl

def roleEdge {k N : ℕ} (hk : 1≤k) (hN : 2≤N) (a b : Role N) : Prop :=
  posAdj (familyPerm hk hN) (posEquiv hN a) (posEquiv hN b)

theorem cross_edge {k N : ℕ} (hk : 1≤k) (hN : 2≤N) (i j : Fin N) :
    roleEdge hk hN (i,false) (j,true) ↔
      i.val ≤ j.val+1 ∧ j.val ≤ (indexSwap k N i).val+1 := by
  unfold roleEdge posAdj
  change (((posEquiv hN (i,false)).val < (posEquiv hN (j,true)).val) ∧
    (familyPerm hk hN (posEquiv hN (j,true))).val < (familyPerm hk hN (posEquiv hN (i,false))).val) ∨
    (((posEquiv hN (j,true)).val < (posEquiv hN (i,false)).val) ∧
    (familyPerm hk hN (posEquiv hN (i,false))).val < (familyPerm hk hN (posEquiv hN (j,true))).val) ↔ _
  rw [role_Apos,role_Bpos,family_valA,family_valB]
  have hi := i.isLt
  have hj := j.isLt
  have hs := (indexSwap k N i).isLt
  have h₁ := posA_posB hN hi hj
  have h₂ := posA_posB hN hj hs
  have hne₁ := posA_ne_posB hN hi hj
  have hne₂ := posA_ne_posB hN hj hs
  have hc := swap_val_close (k:=k) i
  omega

theorem AA_edge {k N : ℕ} (hk : 1≤k) (hN : 2≤N) (i j : Fin N) :
    roleEdge hk hN (i,false) (j,false) ↔
      (i.val < j.val ∧ (indexSwap k N j).val < (indexSwap k N i).val) ∨
      (j.val < i.val ∧ (indexSwap k N i).val < (indexSwap k N j).val) := by
  unfold roleEdge posAdj
  change (_ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _) ↔ _
  simp only [← Fin.val_fin_lt,role_Apos,family_valA,posA_mono,
    posB_mono (indexSwap k N i).isLt (indexSwap k N j).isLt,
    posB_mono (indexSwap k N j).isLt (indexSwap k N i).isLt]

theorem BB_edge {k N : ℕ} (hk : 1≤k) (hN : 2≤N) (i j : Fin N) :
    ¬ roleEdge hk hN (i,true) (j,true) := by
  unfold roleEdge posAdj
  simp only [← Fin.val_fin_lt,role_Bpos,family_valB,posA_mono,
    posB_mono i.isLt j.isLt,posB_mono j.isLt i.isLt]
  omega

end VerkamaSharp
