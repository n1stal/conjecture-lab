module
public import SubspaceRank
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Module Submodule Finset Matrix
open PureMulti
set_option linter.unusedSectionVars false
def vamosH:Finset (Finset (Fin 8)):=
  {{0,1,2,3},{0,3,4,5},{1,2,4,5},{0,3,6,7},{1,2,6,7}}
variable {K:Type*}[hK:Field K]

theorem vamos_q_not_multilinear (m:ℕ)(hm:0<m)(C:Submodule K (Matrix (Fin 8) (Fin m) K))
    (hC:∀U:Submodule K (Fin 8→K),matrixCodeRank C U=m*qPavingRank 4 vamosH U):False:=by
  let A:=familySpace (codeColumns C) {0,3}
  let B:=familySpace (codeColumns C) {1,2}
  let D:=familySpace (codeColumns C) {4,5}
  let E:=familySpace (codeColumns C) {6,7}
  have hr:=paving_block_space_rank vamosH C hC
  have hA:finrank K A=2*m:=by
    have h:=hr {0,3}
    rw [show pavingRank 4 vamosH {0,3}=2 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hB:finrank K B=2*m:=by
    have h:=hr {1,2}
    rw [show pavingRank 4 vamosH {1,2}=2 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hD:finrank K D=2*m:=by
    have h:=hr {4,5}
    rw [show pavingRank 4 vamosH {4,5}=2 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hE:finrank K E=2*m:=by
    have h:=hr {6,7}
    rw [show pavingRank 4 vamosH {6,7}=2 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hAB:finrank K (A⊔B:Submodule K (Fin (finrank K C)→K))=3*m:=by
    dsimp [A,B]
    rw [←familySpace_union]
    rw [show ({0,3}∪{1,2}:Finset (Fin 8))={0,1,2,3} from by decide]
    have h:=hr {0,1,2,3}
    rw [show pavingRank 4 vamosH {0,1,2,3}=3 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hAD:finrank K (A⊔D:Submodule K (Fin (finrank K C)→K))=3*m:=by
    dsimp [A,D]
    rw [←familySpace_union]
    rw [show ({0,3}∪{4,5}:Finset (Fin 8))={0,3,4,5} from by decide]
    have h:=hr {0,3,4,5}
    rw [show pavingRank 4 vamosH {0,3,4,5}=3 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hAE:finrank K (A⊔E:Submodule K (Fin (finrank K C)→K))=3*m:=by
    dsimp [A,E]
    rw [←familySpace_union]
    rw [show ({0,3}∪{6,7}:Finset (Fin 8))={0,3,6,7} from by decide]
    have h:=hr {0,3,6,7}
    rw [show pavingRank 4 vamosH {0,3,6,7}=3 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hBD:finrank K (B⊔D:Submodule K (Fin (finrank K C)→K))=3*m:=by
    dsimp [B,D]
    rw [←familySpace_union]
    rw [show ({1,2}∪{4,5}:Finset (Fin 8))={1,2,4,5} from by decide]
    have h:=hr {1,2,4,5}
    rw [show pavingRank 4 vamosH {1,2,4,5}=3 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hBE:finrank K (B⊔E:Submodule K (Fin (finrank K C)→K))=3*m:=by
    dsimp [B,E]
    rw [←familySpace_union]
    rw [show ({1,2}∪{6,7}:Finset (Fin 8))={1,2,6,7} from by decide]
    have h:=hr {1,2,6,7}
    rw [show pavingRank 4 vamosH {1,2,6,7}=3 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hDE:finrank K (D⊔E:Submodule K (Fin (finrank K C)→K))=4*m:=by
    dsimp [D,E]
    rw [←familySpace_union]
    rw [show ({4,5}∪{6,7}:Finset (Fin 8))={4,5,6,7} from by decide]
    have h:=hr {4,5,6,7}
    rw [show pavingRank 4 vamosH {4,5,6,7}=4 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hABD:finrank K (A⊔B⊔D:Submodule K (Fin (finrank K C)→K))=4*m:=by
    dsimp [A,B,D]
    rw [←familySpace_union,←familySpace_union]
    rw [show ({0,3}∪{1,2}∪{4,5}:Finset (Fin 8))={0,1,2,3,4,5} from by decide]
    have h:=hr {0,1,2,3,4,5}
    rw [show pavingRank 4 vamosH {0,1,2,3,4,5}=4 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  have hABE:finrank K (A⊔B⊔E:Submodule K (Fin (finrank K C)→K))=4*m:=by
    dsimp [A,B,E]
    rw [←familySpace_union,←familySpace_union]
    rw [show ({0,3}∪{1,2}∪{6,7}:Finset (Fin 8))={0,1,2,3,6,7} from by decide]
    have h:=hr {0,1,2,3,6,7}
    rw [show pavingRank 4 vamosH {0,1,2,3,6,7}=4 from by decide] at h
    exact h.trans (Nat.mul_comm _ _)
  exact vamos_impossible A B D E m hm hA hB hD hE hAB hAD hAE hBD hBE hDE hABD hABE

#print axioms vamos_q_not_multilinear
end
end CoordinateMulti
