module

public import Mask9C2233Check0
public import Mask9C2233Check1
public import Mask9C2233Check12
public import Mask9C2233Check13
public import Mask9C2233Check14
public import Mask9C2233Check15
public import Mask9C2233Check16
public import Mask9C2233Check17
public import Mask9C2233Check18
public import Mask9C2233Check2
public import Mask9C2233Check24
public import Mask9C2233Check25
public import Mask9C2233Check26
public import Mask9C2233Check27
public import Mask9C2233Check28
public import Mask9C2233Check29
public import Mask9C2233Check3
public import Mask9C2233Check30
public import Mask9C2233Check31
public import Mask9C2233Check32
public import Mask9C2233Check33
public import Mask9C2233Check5
public import Mask9C2233Check6
public import Mask9C2233Check7
public import Mask9C2233Check8
public import Mask9C2233Data
public import BalancedSym
public import WordCertificate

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
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask9C2233P00002 : checkPacked 9 91338500 valMask9C2233 4 [0,2,3,3] [2,0,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P000020
  · subst d
    exact checkMask9C2233P000022
  · subst d
    exact checkMask9C2233P000023
theorem checkMask9C2233P00020 : checkPacked 9 91338500 valMask9C2233 4 [0,2,3,3] [0,2,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P000200
  · subst d
    exact checkMask9C2233P000202
  · subst d
    exact checkMask9C2233P000203
theorem checkMask9C2233P00023 : checkPacked 9 91338500 valMask9C2233 4 [0,0,2,3] [3,2,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P000230
  · subst d
    exact checkMask9C2233P000232
  · subst d
    exact checkMask9C2233P000233
theorem checkMask9C2233P0002 : checkPacked 9 91338500 valMask9C2233 5 [0,0,2,3,3] [2,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P00020
  · subst d
    exact checkMask9C2233P00022
  · subst d
    exact checkMask9C2233P00023
theorem checkMask9C2233P00200 : checkPacked 9 91338500 valMask9C2233 4 [0,2,3,3] [0,0,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P002000
  · subst d
    exact checkMask9C2233P002002
  · subst d
    exact checkMask9C2233P002003
theorem checkMask9C2233P00203 : checkPacked 9 91338500 valMask9C2233 4 [0,0,2,3] [3,0,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P002030
  · subst d
    exact checkMask9C2233P002032
  · subst d
    exact checkMask9C2233P002033
theorem checkMask9C2233P0020 : checkPacked 9 91338500 valMask9C2233 5 [0,0,2,3,3] [0,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P00200
  · subst d
    exact checkMask9C2233P00202
  · subst d
    exact checkMask9C2233P00203
theorem checkMask9C2233P0022 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,3,3] [2,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask9C2233P00220
  · subst d
    exact checkMask9C2233P00223
theorem checkMask9C2233P00230 : checkPacked 9 91338500 valMask9C2233 4 [0,0,2,3] [0,3,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P002300
  · subst d
    exact checkMask9C2233P002302
  · subst d
    exact checkMask9C2233P002303
theorem checkMask9C2233P0023 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,2,3] [3,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P00230
  · subst d
    exact checkMask9C2233P00232
  · subst d
    exact checkMask9C2233P00233
theorem checkMask9C2233P002 : checkPacked 9 91338500 valMask9C2233 6 [0,0,0,2,3,3] [2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P0020
  · subst d
    exact checkMask9C2233P0022
  · subst d
    exact checkMask9C2233P0023
theorem checkMask9C2233P02000 : checkPacked 9 91338500 valMask9C2233 4 [0,2,3,3] [0,0,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P020000
  · subst d
    exact checkMask9C2233P020002
  · subst d
    exact checkMask9C2233P020003
theorem checkMask9C2233P02003 : checkPacked 9 91338500 valMask9C2233 4 [0,0,2,3] [3,0,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P020030
  · subst d
    exact checkMask9C2233P020032
  · subst d
    exact checkMask9C2233P020033
theorem checkMask9C2233P0200 : checkPacked 9 91338500 valMask9C2233 5 [0,0,2,3,3] [0,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P02000
  · subst d
    exact checkMask9C2233P02002
  · subst d
    exact checkMask9C2233P02003
theorem checkMask9C2233P0202 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,3,3] [2,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask9C2233P02020
  · subst d
    exact checkMask9C2233P02023
theorem checkMask9C2233P02030 : checkPacked 9 91338500 valMask9C2233 4 [0,0,2,3] [0,3,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P020300
  · subst d
    exact checkMask9C2233P020302
  · subst d
    exact checkMask9C2233P020303
theorem checkMask9C2233P0203 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,2,3] [3,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P02030
  · subst d
    exact checkMask9C2233P02032
  · subst d
    exact checkMask9C2233P02033
theorem checkMask9C2233P020 : checkPacked 9 91338500 valMask9C2233 6 [0,0,0,2,3,3] [0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P0200
  · subst d
    exact checkMask9C2233P0202
  · subst d
    exact checkMask9C2233P0203
theorem checkMask9C2233P0220 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,3,3] [0,2,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask9C2233P02200
  · subst d
    exact checkMask9C2233P02203
theorem checkMask9C2233P022 : checkPacked 9 91338500 valMask9C2233 6 [0,0,0,0,3,3] [2,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask9C2233P0220
  · subst d
    exact checkMask9C2233P0223
theorem checkMask9C2233P02300 : checkPacked 9 91338500 valMask9C2233 4 [0,0,2,3] [0,0,3,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P023000
  · subst d
    exact checkMask9C2233P023002
  · subst d
    exact checkMask9C2233P023003
theorem checkMask9C2233P0230 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,2,3] [0,3,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P02300
  · subst d
    exact checkMask9C2233P02302
  · subst d
    exact checkMask9C2233P02303
theorem checkMask9C2233P023 : checkPacked 9 91338500 valMask9C2233 6 [0,0,0,0,2,3] [3,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P0230
  · subst d
    exact checkMask9C2233P0232
  · subst d
    exact checkMask9C2233P0233
theorem checkMask9C2233P02 : checkPacked 9 91338500 valMask9C2233 7 [0,0,0,0,2,3,3] [2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P020
  · subst d
    exact checkMask9C2233P022
  · subst d
    exact checkMask9C2233P023
theorem checkMask9C2233P20000 : checkPacked 9 91338500 valMask9C2233 4 [0,2,3,3] [0,0,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P200000
  · subst d
    exact checkMask9C2233P200002
  · subst d
    exact checkMask9C2233P200003
theorem checkMask9C2233P20003 : checkPacked 9 91338500 valMask9C2233 4 [0,0,2,3] [3,0,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P200030
  · subst d
    exact checkMask9C2233P200032
  · subst d
    exact checkMask9C2233P200033
theorem checkMask9C2233P2000 : checkPacked 9 91338500 valMask9C2233 5 [0,0,2,3,3] [0,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P20000
  · subst d
    exact checkMask9C2233P20002
  · subst d
    exact checkMask9C2233P20003
theorem checkMask9C2233P2002 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,3,3] [2,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask9C2233P20020
  · subst d
    exact checkMask9C2233P20023
theorem checkMask9C2233P20030 : checkPacked 9 91338500 valMask9C2233 4 [0,0,2,3] [0,3,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P200300
  · subst d
    exact checkMask9C2233P200302
  · subst d
    exact checkMask9C2233P200303
theorem checkMask9C2233P2003 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,2,3] [3,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P20030
  · subst d
    exact checkMask9C2233P20032
  · subst d
    exact checkMask9C2233P20033
theorem checkMask9C2233P200 : checkPacked 9 91338500 valMask9C2233 6 [0,0,0,2,3,3] [0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P2000
  · subst d
    exact checkMask9C2233P2002
  · subst d
    exact checkMask9C2233P2003
theorem checkMask9C2233P2020 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,3,3] [0,2,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask9C2233P20200
  · subst d
    exact checkMask9C2233P20203
theorem checkMask9C2233P202 : checkPacked 9 91338500 valMask9C2233 6 [0,0,0,0,3,3] [2,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask9C2233P2020
  · subst d
    exact checkMask9C2233P2023
theorem checkMask9C2233P20300 : checkPacked 9 91338500 valMask9C2233 4 [0,0,2,3] [0,0,3,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P203000
  · subst d
    exact checkMask9C2233P203002
  · subst d
    exact checkMask9C2233P203003
theorem checkMask9C2233P2030 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,2,3] [0,3,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P20300
  · subst d
    exact checkMask9C2233P20302
  · subst d
    exact checkMask9C2233P20303
theorem checkMask9C2233P203 : checkPacked 9 91338500 valMask9C2233 6 [0,0,0,0,2,3] [3,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P2030
  · subst d
    exact checkMask9C2233P2032
  · subst d
    exact checkMask9C2233P2033
theorem checkMask9C2233P20 : checkPacked 9 91338500 valMask9C2233 7 [0,0,0,0,2,3,3] [0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P200
  · subst d
    exact checkMask9C2233P202
  · subst d
    exact checkMask9C2233P203
theorem checkMask9C2233P2200 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,3,3] [0,0,2,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask9C2233P22000
  · subst d
    exact checkMask9C2233P22003
theorem checkMask9C2233P220 : checkPacked 9 91338500 valMask9C2233 6 [0,0,0,0,3,3] [0,2,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask9C2233P2200
  · subst d
    exact checkMask9C2233P2203
theorem checkMask9C2233P22 : checkPacked 9 91338500 valMask9C2233 7 [0,0,0,0,0,3,3] [2,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask9C2233P220
  · subst d
    exact checkMask9C2233P223
theorem checkMask9C2233P23000 : checkPacked 9 91338500 valMask9C2233 4 [0,0,2,3] [0,0,0,3,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P230000
  · subst d
    exact checkMask9C2233P230002
  · subst d
    exact checkMask9C2233P230003
theorem checkMask9C2233P2300 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,2,3] [0,0,3,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P23000
  · subst d
    exact checkMask9C2233P23002
  · subst d
    exact checkMask9C2233P23003
theorem checkMask9C2233P230 : checkPacked 9 91338500 valMask9C2233 6 [0,0,0,0,2,3] [0,3,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P2300
  · subst d
    exact checkMask9C2233P2302
  · subst d
    exact checkMask9C2233P2303
theorem checkMask9C2233P23 : checkPacked 9 91338500 valMask9C2233 7 [0,0,0,0,0,2,3] [3,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P230
  · subst d
    exact checkMask9C2233P232
  · subst d
    exact checkMask9C2233P233
theorem checkMask9C2233P2 : checkPacked 9 91338500 valMask9C2233 8 [0,0,0,0,0,2,3,3] [2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask9C2233P20
  · subst d
    exact checkMask9C2233P22
  · subst d
    exact checkMask9C2233P23
theorem checkMask9C2233P000002:checkPacked 9 91338500 valMask9C2233 3 [2,3,3] [2,0,0,0,0,0]=true:=rfl
theorem hchecksMask9C2233 (j:ℕ)(hj:j≤5):
    checkPacked 9 91338500 valMask9C2233 (9-j-1)
      (List.replicate (9-4-j) 0++[2,3,3]) (2::List.replicate j 0)=true:=by
  interval_cases j
  · exact checkMask9C2233P2
  · exact checkMask9C2233P02
  · exact checkMask9C2233P002
  · exact checkMask9C2233P0002
  · exact checkMask9C2233P00002
  · exact checkMask9C2233P000002
theorem symMask9C2233 (w:List (Fin 5)) (hp:w.Perm (List.replicate (9-4) 0++[2,2,3,3])):
    valMask9C2233 (conjWord w)=valMask9C2233 w:=by
  apply balanced_mask_sym _ bucketsMask9C2233 (by rfl) (by rfl) (by rfl) w 9 hp

def certMask9C2233:WordCert 9 91338500 (List.replicate (9-4) 0++[2,2,3,3]):=
  ⟨valMask9C2233,fun w hl hp=>balanced_checked 9 91338500 (by decide) valMask9C2233 symMask9C2233 (hchecksMask9C2233) w hl hp⟩
#print axioms certMask9C2233
end Pancake
