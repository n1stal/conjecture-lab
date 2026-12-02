module

public import PancakeSingleGap

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n m : ℕ} [NeZero m]

def unsignedLap (u : Perm n→ℂ) (p:Perm n) : ℂ :=
  ∑ k:Fin n, (u p-u (posFlip k p))

theorem sector_zero_unsigned (u:Perm n→ℂ) :
    sectorLap (0:Fin n→ZMod m) u=unsignedLap u := by
  funext p
  unfold sectorLap unsignedLap chargeSum
  simp [posFlip]

def unsignedEdge (u:Perm n→ℂ) (p:Perm n) (k:Fin n) : ℝ :=
  Complex.normSq (u p-u (posFlip k p))/2

def unsignedEnergy (u:Perm n→ℂ) : ℝ :=
  ∑ p,∑ k:Fin n,unsignedEdge u p k

def posFlipEquiv (k:Fin n) : Perm n≃Perm n := (posFlip_involutive k).toPerm _

def unsignedLocal (u:Perm n→ℂ) (p:Perm n) (k:Fin n) : ℝ :=
  (conj (u p)*(u p-u (posFlip k p))).re

theorem unsignedEdge_sym (u:Perm n→ℂ) (p:Perm n) (k:Fin n) :
    unsignedEdge u p k=(unsignedLocal u p k+unsignedLocal u (posFlip k p) k)/2 := by
  unfold unsignedEdge unsignedLocal
  rw [posFlip_involutive k p]
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem unsignedEnergy_eq (u:Perm n→ℂ) :
    unsignedEnergy u=posEnergy (0:Fin n→ZMod m) u := by
  unfold unsignedEnergy posEnergy posInner
  rw [sector_zero_unsigned]
  unfold unsignedLap
  simp only [mul_sum,Complex.re_sum]
  change (∑ p,∑k:Fin n,unsignedEdge u p k)=∑p,∑k:Fin n,unsignedLocal u p k
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  simp_rw [unsignedEdge_sym,add_div,sum_add_distrib,div_eq_mul_inv,←sum_mul]
  have h : (∑ p:Perm n,unsignedLocal u (posFlip k p) k)=∑ p,unsignedLocal u p k :=
    (posFlipEquiv k).sum_comp (fun p => unsignedLocal u p k)
  rw [h]
  ring

abbrev TailPerm (y:Fin (n+1)) := {p:Perm (n+1)//p y=Fin.last n}

theorem delete_insertPos (p:Perm n) (y d:Fin (n+1)) :
    deletePos (insertPos p y d) y=p := by
  let g : Deck 2 n := ⟨p,0⟩
  have h := congrArg Deck.pos (delete_insertDeck g y d (0:ZMod 2))
  exact h

theorem insert_deletePos (p:Perm (n+1)) (y:Fin (n+1)) :
    insertPos (deletePos p y) y (p y)=p := by
  let g : Deck 2 (n+1) := ⟨p,0⟩
  have h := congrArg Deck.pos (insert_deleteDeck g y)
  exact h

def tailPermEquiv (y:Fin (n+1)) : TailPerm y≃Perm n where
  toFun p := deletePos p.1 y
  invFun p := ⟨insertPos p y (Fin.last n),insertPos_center _ _ _⟩
  left_inv p := by
    rcases p with ⟨p,hp⟩
    apply Subtype.ext
    change insertPos (deletePos p y) y (Fin.last n)=p
    rw [←hp]
    exact insert_deletePos _ _
  right_inv p := delete_insertPos _ _ _

def tailPermFlip (y:Fin (n+1)) (p:TailPerm y) (k:Fin n) : TailPerm y :=
  ⟨posFlip k.castSucc p.1,by
    rw [posFlip_apply,p.2]
    apply Fin.ext
    rw [reverseAt_val_gt]
    change k.val<n
    exact k.isLt⟩

theorem tailPermEquiv_flip (y:Fin (n+1)) (p:TailPerm y) (k:Fin n) :
    tailPermEquiv y (tailPermFlip y p k)=posFlip k (tailPermEquiv y p) := by
  let g : Deck 2 (n+1) := ⟨p.1,0⟩
  have h : 0<k.castSucc.val ∨ k.castSucc.val<(g.pos y).val := by
    right
    change k.val < (p.1 y).val
    rw [p.2]
    exact k.isLt
  have hk : compressedCut k.castSucc (g.pos y) h=k := by
    apply Fin.ext
    rw [compressedCut_val]
    have hne : ¬(g.pos y).val≤k.castSucc.val := by
      change ¬(p.1 y).val≤k.val
      rw [p.2]
      change ¬n≤k.val
      omega
    rw [ite_eq_right hne]
    rfl
  have hh := congrArg Deck.pos (deleteDeck_flip g y k.castSucc (0:ZMod 2) h)
  rw [hk] at hh
  exact hh

def tailPermNorm (y:Fin (n+1)) (u:Perm (n+1)→ℂ) : ℝ :=
  ∑ p:TailPerm y,Complex.normSq (u p.1)

def tailPermMean (y:Fin (n+1)) (u:Perm (n+1)→ℂ) : ℂ :=
  ∑ p:TailPerm y,u p.1

def tailPermEnergy (y:Fin (n+1)) (u:Perm (n+1)→ℂ) : ℝ :=
  ∑ p:TailPerm y,∑ k:Fin n,unsignedEdge u p.1 k.castSucc

theorem tailPerm_bound (y:Fin (n+1)) (u:Perm (n+1)→ℂ)
    (hsmall:∀ v:Perm n→ℂ,(∑ p,v p)=0→posNorm v≤unsignedEnergy v)
    (hmean:tailPermMean y u=0) :
    tailPermNorm y u≤tailPermEnergy y u := by
  let e := tailPermEquiv y
  let v : Perm n→ℂ := fun p=>u (e.symm p).1
  have hm : (∑ p,v p)=tailPermMean y u :=
    (Fintype.sum_equiv e _ _ (by intro p; simp [v])).symm
  have hN : posNorm v=tailPermNorm y u := by
    rw [posNorm_eq_normSq]
    exact (Fintype.sum_equiv e _ _ (by intro p; simp [v])).symm
  have hE : unsignedEnergy v=tailPermEnergy y u := by
    unfold unsignedEnergy tailPermEnergy
    exact (Fintype.sum_equiv e _ _ (by
      intro p
      apply sum_congr rfl
      intro k hk
      unfold unsignedEdge v
      rw [e.symm_apply_apply]
      have he : e (tailPermFlip y p k)=posFlip k (e p) := tailPermEquiv_flip y p k
      rw [←he,e.symm_apply_apply]
      rfl)).symm
  have h := hsmall v (hm.trans hmean)
  rwa [hN,hE] at h

theorem tailPerm_filter_norm (y:Fin (n+1)) (u:Perm (n+1)→ℂ) :
    tailPermNorm y u = ∑ p:Perm (n+1),if p y=Fin.last n then Complex.normSq (u p) else 0 := by
  classical
  unfold tailPermNorm
  rw [←sum_filter]
  exact (Finset.sum_subtype (p:=fun p:Perm (n+1)=>p y=Fin.last n)
    (univ.filter (fun p:Perm (n+1)=>p y=Fin.last n)) (by intro p; simp)
    (fun p=>Complex.normSq (u p))).symm

theorem sum_tailPermNorm (u:Perm (n+1)→ℂ) :
    ∑ y:Fin (n+1),tailPermNorm y u=posNorm u := by
  classical
  simp_rw [tailPerm_filter_norm]
  rw [sum_comm,posNorm_eq_normSq]
  apply sum_congr rfl
  intro p hp
  have h : ∀ y:Fin (n+1),p y=Fin.last n ↔ y=p.symm (Fin.last n) := by intro y; exact p.eq_symm_apply.symm
  simp_rw [h,sum_ite_eq',mem_univ,ite_true]

theorem tailPerm_filter_energy (y:Fin (n+1)) (u:Perm (n+1)→ℂ) :
    tailPermEnergy y u = ∑ p:Perm (n+1),if p y=Fin.last n then
      ∑ k:Fin n,unsignedEdge u p k.castSucc else 0 := by
  classical
  unfold tailPermEnergy
  rw [←sum_filter]
  exact (Finset.sum_subtype (p:=fun p:Perm (n+1)=>p y=Fin.last n)
    (univ.filter (fun p:Perm (n+1)=>p y=Fin.last n)) (by intro p; simp)
    (fun p=>∑ k:Fin n,unsignedEdge u p k.castSucc)).symm

theorem sum_tailPermEnergy (u:Perm (n+1)→ℂ) :
    ∑ y:Fin (n+1),tailPermEnergy y u≤unsignedEnergy u := by
  classical
  simp_rw [tailPerm_filter_energy]
  rw [sum_comm]
  unfold unsignedEnergy
  apply sum_le_sum
  intro p hp
  have h : ∀ y:Fin (n+1),p y=Fin.last n ↔ y=p.symm (Fin.last n) := by intro y; exact p.eq_symm_apply.symm
  simp_rw [h,sum_ite_eq',mem_univ,ite_true]
  rw [Fin.sum_univ_castSucc]
  have hn : 0≤unsignedEdge u p (Fin.last n) := by
    unfold unsignedEdge
    exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)
  linarith

theorem unsigned_tail_amplification (u:Perm (n+1)→ℂ)
    (hsmall:∀ v:Perm n→ℂ,(∑p,v p)=0→posNorm v≤unsignedEnergy v)
    (hmean:∀ y:Fin (n+1),tailPermMean y u=0) :
    posNorm u≤unsignedEnergy u := by
  rw [←sum_tailPermNorm]
  exact le_trans (sum_le_sum (fun y _=>tailPerm_bound y u hsmall (hmean y))) (sum_tailPermEnergy u)

end
end Pancake
