module

public import SignedHadamard

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators Matrix ComplexOrder
open Finset Complex Matrix
noncomputable section
set_option maxHeartbeats 5000000

theorem xor4_self (g:Fin 4):xor4 g g=0 := by
  have h:∀g:Fin 4,xor4 g g=0 := by decide +kernel
  exact h g

def orbitIntBlock {N T n:ℕ} (idx:Fin N×Fin 4→Fin T) (fl:Fin T→Fin n→Fin T)
    (a:Fin T→Fin n→ℤ) (b:Fin 4) (i j:Fin N):ℤ :=
  ∑ t:Fin 4,hadSign b t*neighborMat fl a (idx (i,0)) (idx (j,t))

theorem orbit_psd {N T n:ℕ} (t:Fin T→Fin n→Fin n) (ht:∀i,Function.Bijective (t i))
    (hi:Function.Injective t) (hT:T=n.factorial) (q:ℕ)
    (fl:Fin T→Fin n→Fin T) (a:Fin T→Fin n→ℤ)
    (hf:∀i k l,t (fl i k) l=reverseAt k (t i l))
    (ha:∀i k,a i k=if (∑ l:Fin n,if (t i l).val≤k.val then canonCharge q l else 0)=0 then 1 else -1)
    (idx:Fin N×Fin 4→Fin T) (hidx:Function.Bijective idx)
    (e:Fin 4→Perm n) (he:∀g l,canonCharge q (e g l)=canonCharge q l)
    (hrel:∀i g h l,t (idx (i,xor4 g h)) l=t (idx (i,h)) (e g l))
    (hB:∀b:Fin 4,Matrix.PosSemidef (fun i j => (orbitIntBlock idx fl a b i j:ℂ))) :
    (sectorMatrix (canonCharge (n:=n) q)-1).PosSemidef := by
  let en := tableEnum t ht hi hT
  let E : Fin N×Fin 4 ≃ Perm n := (Equiv.ofBijective idx hidx).trans en
  let M : Matrix (Perm n) (Perm n) ℂ := sectorMatrix (canonCharge q)-1
  let C : Fin N→Fin N→Fin 4→ℂ := fun i j g => M (E (i,0)) (E (j,g))
  have hrelp (i:Fin N)(g h:Fin 4) : E (i,xor4 g h)=relabelPerm (e g) (E (i,h)) := by
    apply Equiv.ext
    intro l
    exact hrel i g h l
  have hM (g:Fin 4) : M.submatrix (relabelPerm (e g)) (relabelPerm (e g))=M := by
    have hc : (fun l => canonCharge q (e g l))=canonCharge q := funext (he g)
    have hshift := shifted_relabel (canonCharge (n:=n) q) (e g)
    rw [hc] at hshift
    exact hshift
  have hm : M.submatrix E E=hadMat C := by
    ext p z
    obtain ⟨i,g⟩:=p
    obtain ⟨j,h⟩:=z
    have hh := congrFun (congrFun (hM g) (E (i,g))) (E (j,h))
    rw [Matrix.submatrix_apply,←hrelp,←hrelp,xor4_self] at hh
    exact hh.symm
  have hCb (i j:Fin N)(g:Fin 4): C i j g=(neighborMat fl a (idx (i,0)) (idx (j,g)):ℂ) := by
    change M (en (idx (i,0))) (en (idx (j,g))) = _
    rw [←signedIntMatrix_neighbor t hi q fl a hf ha]
    exact (signedIntMatrix_eq t ht hi hT q (idx (i,0)) (idx (j,g))).symm
  have hblocks (b:Fin 4):(hadBlock C b).PosSemidef := by
    have hEq : hadBlock C b=((fun i j => (orbitIntBlock idx fl a b i j:ℂ)) : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j
      unfold hadBlock orbitIntBlock
      push_cast
      simp only [hCb]
    rw [hEq]
    exact hB b
  apply (Matrix.posSemidef_submatrix_equiv E).mp
  rw [hm]
  exact hadamard_psd C hblocks

end
end Pancake
