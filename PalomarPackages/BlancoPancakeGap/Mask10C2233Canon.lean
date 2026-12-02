module

public import Mask10C2233Check0
public import Mask10C2233Check1
public import Mask10C2233Check12
public import Mask10C2233Check13
public import Mask10C2233Check14
public import Mask10C2233Check15
public import Mask10C2233Check16
public import Mask10C2233Check17
public import Mask10C2233Check18
public import Mask10C2233Check2
public import Mask10C2233Check24
public import Mask10C2233Check25
public import Mask10C2233Check26
public import Mask10C2233Check27
public import Mask10C2233Check28
public import Mask10C2233Check29
public import Mask10C2233Check3
public import Mask10C2233Check30
public import Mask10C2233Check31
public import Mask10C2233Check32
public import Mask10C2233Check33
public import Mask10C2233Check42
public import Mask10C2233Check43
public import Mask10C2233Check44
public import Mask10C2233Check45
public import Mask10C2233Check46
public import Mask10C2233Check47
public import Mask10C2233Check48
public import Mask10C2233Check49
public import Mask10C2233Check5
public import Mask10C2233Check50
public import Mask10C2233Check51
public import Mask10C2233Check52
public import Mask10C2233Check53
public import Mask10C2233Check54
public import Mask10C2233Check55
public import Mask10C2233Check6
public import Mask10C2233Check7
public import Mask10C2233Check8
public import Mask10C2233Data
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
theorem checkMask10C2233P000002 : checkPacked 10 95500000 valMask10C2233 4 [0,2,3,3] [2,0,0,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0000020
  · subst d
    exact checkMask10C2233P0000022
  · subst d
    exact checkMask10C2233P0000023
theorem checkMask10C2233P000020 : checkPacked 10 95500000 valMask10C2233 4 [0,2,3,3] [0,2,0,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0000200
  · subst d
    exact checkMask10C2233P0000202
  · subst d
    exact checkMask10C2233P0000203
theorem checkMask10C2233P000023 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [3,2,0,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0000230
  · subst d
    exact checkMask10C2233P0000232
  · subst d
    exact checkMask10C2233P0000233
theorem checkMask10C2233P00002 : checkPacked 10 95500000 valMask10C2233 5 [0,0,2,3,3] [2,0,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P000020
  · subst d
    exact checkMask10C2233P000022
  · subst d
    exact checkMask10C2233P000023
theorem checkMask10C2233P000200 : checkPacked 10 95500000 valMask10C2233 4 [0,2,3,3] [0,0,2,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0002000
  · subst d
    exact checkMask10C2233P0002002
  · subst d
    exact checkMask10C2233P0002003
theorem checkMask10C2233P000203 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [3,0,2,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0002030
  · subst d
    exact checkMask10C2233P0002032
  · subst d
    exact checkMask10C2233P0002033
theorem checkMask10C2233P00020 : checkPacked 10 95500000 valMask10C2233 5 [0,0,2,3,3] [0,2,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P000200
  · subst d
    exact checkMask10C2233P000202
  · subst d
    exact checkMask10C2233P000203
theorem checkMask10C2233P00022 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,3,3] [2,2,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P000220
  · subst d
    exact checkMask10C2233P000223
theorem checkMask10C2233P000230 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [0,3,2,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0002300
  · subst d
    exact checkMask10C2233P0002302
  · subst d
    exact checkMask10C2233P0002303
theorem checkMask10C2233P00023 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,2,3] [3,2,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P000230
  · subst d
    exact checkMask10C2233P000232
  · subst d
    exact checkMask10C2233P000233
theorem checkMask10C2233P0002 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,2,3,3] [2,0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P00020
  · subst d
    exact checkMask10C2233P00022
  · subst d
    exact checkMask10C2233P00023
theorem checkMask10C2233P002000 : checkPacked 10 95500000 valMask10C2233 4 [0,2,3,3] [0,0,0,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0020000
  · subst d
    exact checkMask10C2233P0020002
  · subst d
    exact checkMask10C2233P0020003
theorem checkMask10C2233P002003 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [3,0,0,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0020030
  · subst d
    exact checkMask10C2233P0020032
  · subst d
    exact checkMask10C2233P0020033
theorem checkMask10C2233P00200 : checkPacked 10 95500000 valMask10C2233 5 [0,0,2,3,3] [0,0,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P002000
  · subst d
    exact checkMask10C2233P002002
  · subst d
    exact checkMask10C2233P002003
theorem checkMask10C2233P00202 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,3,3] [2,0,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P002020
  · subst d
    exact checkMask10C2233P002023
theorem checkMask10C2233P002030 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [0,3,0,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0020300
  · subst d
    exact checkMask10C2233P0020302
  · subst d
    exact checkMask10C2233P0020303
theorem checkMask10C2233P00203 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,2,3] [3,0,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P002030
  · subst d
    exact checkMask10C2233P002032
  · subst d
    exact checkMask10C2233P002033
theorem checkMask10C2233P0020 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,2,3,3] [0,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P00200
  · subst d
    exact checkMask10C2233P00202
  · subst d
    exact checkMask10C2233P00203
theorem checkMask10C2233P00220 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,3,3] [0,2,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P002200
  · subst d
    exact checkMask10C2233P002203
theorem checkMask10C2233P0022 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,3,3] [2,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P00220
  · subst d
    exact checkMask10C2233P00223
theorem checkMask10C2233P002300 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [0,0,3,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0023000
  · subst d
    exact checkMask10C2233P0023002
  · subst d
    exact checkMask10C2233P0023003
theorem checkMask10C2233P00230 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,2,3] [0,3,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P002300
  · subst d
    exact checkMask10C2233P002302
  · subst d
    exact checkMask10C2233P002303
theorem checkMask10C2233P0023 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,2,3] [3,2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P00230
  · subst d
    exact checkMask10C2233P00232
  · subst d
    exact checkMask10C2233P00233
theorem checkMask10C2233P002 : checkPacked 10 95500000 valMask10C2233 7 [0,0,0,0,2,3,3] [2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0020
  · subst d
    exact checkMask10C2233P0022
  · subst d
    exact checkMask10C2233P0023
theorem checkMask10C2233P020000 : checkPacked 10 95500000 valMask10C2233 4 [0,2,3,3] [0,0,0,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0200000
  · subst d
    exact checkMask10C2233P0200002
  · subst d
    exact checkMask10C2233P0200003
theorem checkMask10C2233P020003 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [3,0,0,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0200030
  · subst d
    exact checkMask10C2233P0200032
  · subst d
    exact checkMask10C2233P0200033
theorem checkMask10C2233P02000 : checkPacked 10 95500000 valMask10C2233 5 [0,0,2,3,3] [0,0,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P020000
  · subst d
    exact checkMask10C2233P020002
  · subst d
    exact checkMask10C2233P020003
theorem checkMask10C2233P02002 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,3,3] [2,0,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P020020
  · subst d
    exact checkMask10C2233P020023
theorem checkMask10C2233P020030 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [0,3,0,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0200300
  · subst d
    exact checkMask10C2233P0200302
  · subst d
    exact checkMask10C2233P0200303
theorem checkMask10C2233P02003 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,2,3] [3,0,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P020030
  · subst d
    exact checkMask10C2233P020032
  · subst d
    exact checkMask10C2233P020033
theorem checkMask10C2233P0200 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,2,3,3] [0,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P02000
  · subst d
    exact checkMask10C2233P02002
  · subst d
    exact checkMask10C2233P02003
theorem checkMask10C2233P02020 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,3,3] [0,2,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P020200
  · subst d
    exact checkMask10C2233P020203
theorem checkMask10C2233P0202 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,3,3] [2,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P02020
  · subst d
    exact checkMask10C2233P02023
theorem checkMask10C2233P020300 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [0,0,3,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0203000
  · subst d
    exact checkMask10C2233P0203002
  · subst d
    exact checkMask10C2233P0203003
theorem checkMask10C2233P02030 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,2,3] [0,3,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P020300
  · subst d
    exact checkMask10C2233P020302
  · subst d
    exact checkMask10C2233P020303
theorem checkMask10C2233P0203 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,2,3] [3,0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P02030
  · subst d
    exact checkMask10C2233P02032
  · subst d
    exact checkMask10C2233P02033
theorem checkMask10C2233P020 : checkPacked 10 95500000 valMask10C2233 7 [0,0,0,0,2,3,3] [0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0200
  · subst d
    exact checkMask10C2233P0202
  · subst d
    exact checkMask10C2233P0203
theorem checkMask10C2233P02200 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,3,3] [0,0,2,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P022000
  · subst d
    exact checkMask10C2233P022003
theorem checkMask10C2233P0220 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,3,3] [0,2,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P02200
  · subst d
    exact checkMask10C2233P02203
theorem checkMask10C2233P022 : checkPacked 10 95500000 valMask10C2233 7 [0,0,0,0,0,3,3] [2,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P0220
  · subst d
    exact checkMask10C2233P0223
theorem checkMask10C2233P023000 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [0,0,0,3,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0230000
  · subst d
    exact checkMask10C2233P0230002
  · subst d
    exact checkMask10C2233P0230003
theorem checkMask10C2233P02300 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,2,3] [0,0,3,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P023000
  · subst d
    exact checkMask10C2233P023002
  · subst d
    exact checkMask10C2233P023003
theorem checkMask10C2233P0230 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,2,3] [0,3,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P02300
  · subst d
    exact checkMask10C2233P02302
  · subst d
    exact checkMask10C2233P02303
theorem checkMask10C2233P023 : checkPacked 10 95500000 valMask10C2233 7 [0,0,0,0,0,2,3] [3,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P0230
  · subst d
    exact checkMask10C2233P0232
  · subst d
    exact checkMask10C2233P0233
theorem checkMask10C2233P02 : checkPacked 10 95500000 valMask10C2233 8 [0,0,0,0,0,2,3,3] [2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P020
  · subst d
    exact checkMask10C2233P022
  · subst d
    exact checkMask10C2233P023
theorem checkMask10C2233P200000 : checkPacked 10 95500000 valMask10C2233 4 [0,2,3,3] [0,0,0,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P2000000
  · subst d
    exact checkMask10C2233P2000002
  · subst d
    exact checkMask10C2233P2000003
theorem checkMask10C2233P200003 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [3,0,0,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P2000030
  · subst d
    exact checkMask10C2233P2000032
  · subst d
    exact checkMask10C2233P2000033
theorem checkMask10C2233P20000 : checkPacked 10 95500000 valMask10C2233 5 [0,0,2,3,3] [0,0,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P200000
  · subst d
    exact checkMask10C2233P200002
  · subst d
    exact checkMask10C2233P200003
theorem checkMask10C2233P20002 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,3,3] [2,0,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P200020
  · subst d
    exact checkMask10C2233P200023
theorem checkMask10C2233P200030 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [0,3,0,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P2000300
  · subst d
    exact checkMask10C2233P2000302
  · subst d
    exact checkMask10C2233P2000303
theorem checkMask10C2233P20003 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,2,3] [3,0,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P200030
  · subst d
    exact checkMask10C2233P200032
  · subst d
    exact checkMask10C2233P200033
theorem checkMask10C2233P2000 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,2,3,3] [0,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P20000
  · subst d
    exact checkMask10C2233P20002
  · subst d
    exact checkMask10C2233P20003
theorem checkMask10C2233P20020 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,3,3] [0,2,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P200200
  · subst d
    exact checkMask10C2233P200203
theorem checkMask10C2233P2002 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,3,3] [2,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P20020
  · subst d
    exact checkMask10C2233P20023
theorem checkMask10C2233P200300 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [0,0,3,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P2003000
  · subst d
    exact checkMask10C2233P2003002
  · subst d
    exact checkMask10C2233P2003003
theorem checkMask10C2233P20030 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,2,3] [0,3,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P200300
  · subst d
    exact checkMask10C2233P200302
  · subst d
    exact checkMask10C2233P200303
theorem checkMask10C2233P2003 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,2,3] [3,0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P20030
  · subst d
    exact checkMask10C2233P20032
  · subst d
    exact checkMask10C2233P20033
theorem checkMask10C2233P200 : checkPacked 10 95500000 valMask10C2233 7 [0,0,0,0,2,3,3] [0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P2000
  · subst d
    exact checkMask10C2233P2002
  · subst d
    exact checkMask10C2233P2003
theorem checkMask10C2233P20200 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,3,3] [0,0,2,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P202000
  · subst d
    exact checkMask10C2233P202003
theorem checkMask10C2233P2020 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,3,3] [0,2,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P20200
  · subst d
    exact checkMask10C2233P20203
theorem checkMask10C2233P202 : checkPacked 10 95500000 valMask10C2233 7 [0,0,0,0,0,3,3] [2,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P2020
  · subst d
    exact checkMask10C2233P2023
theorem checkMask10C2233P203000 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [0,0,0,3,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P2030000
  · subst d
    exact checkMask10C2233P2030002
  · subst d
    exact checkMask10C2233P2030003
theorem checkMask10C2233P20300 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,2,3] [0,0,3,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P203000
  · subst d
    exact checkMask10C2233P203002
  · subst d
    exact checkMask10C2233P203003
theorem checkMask10C2233P2030 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,2,3] [0,3,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P20300
  · subst d
    exact checkMask10C2233P20302
  · subst d
    exact checkMask10C2233P20303
theorem checkMask10C2233P203 : checkPacked 10 95500000 valMask10C2233 7 [0,0,0,0,0,2,3] [3,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P2030
  · subst d
    exact checkMask10C2233P2032
  · subst d
    exact checkMask10C2233P2033
theorem checkMask10C2233P20 : checkPacked 10 95500000 valMask10C2233 8 [0,0,0,0,0,2,3,3] [0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P200
  · subst d
    exact checkMask10C2233P202
  · subst d
    exact checkMask10C2233P203
theorem checkMask10C2233P22000 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,3,3] [0,0,0,2,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P220000
  · subst d
    exact checkMask10C2233P220003
theorem checkMask10C2233P2200 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,3,3] [0,0,2,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P22000
  · subst d
    exact checkMask10C2233P22003
theorem checkMask10C2233P220 : checkPacked 10 95500000 valMask10C2233 7 [0,0,0,0,0,3,3] [0,2,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P2200
  · subst d
    exact checkMask10C2233P2203
theorem checkMask10C2233P22 : checkPacked 10 95500000 valMask10C2233 8 [0,0,0,0,0,0,3,3] [2,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1
  · subst d
    exact checkMask10C2233P220
  · subst d
    exact checkMask10C2233P223
theorem checkMask10C2233P230000 : checkPacked 10 95500000 valMask10C2233 4 [0,0,2,3] [0,0,0,0,3,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P2300000
  · subst d
    exact checkMask10C2233P2300002
  · subst d
    exact checkMask10C2233P2300003
theorem checkMask10C2233P23000 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,2,3] [0,0,0,3,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P230000
  · subst d
    exact checkMask10C2233P230002
  · subst d
    exact checkMask10C2233P230003
theorem checkMask10C2233P2300 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,2,3] [0,0,3,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P23000
  · subst d
    exact checkMask10C2233P23002
  · subst d
    exact checkMask10C2233P23003
theorem checkMask10C2233P230 : checkPacked 10 95500000 valMask10C2233 7 [0,0,0,0,0,2,3] [0,3,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P2300
  · subst d
    exact checkMask10C2233P2302
  · subst d
    exact checkMask10C2233P2303
theorem checkMask10C2233P23 : checkPacked 10 95500000 valMask10C2233 8 [0,0,0,0,0,0,2,3] [3,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P230
  · subst d
    exact checkMask10C2233P232
  · subst d
    exact checkMask10C2233P233
theorem checkMask10C2233P2 : checkPacked 10 95500000 valMask10C2233 9 [0,0,0,0,0,0,2,3,3] [2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  change d ∈ ([0,2,3] : List (Fin 5)) at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with he0|he1|he2
  · subst d
    exact checkMask10C2233P20
  · subst d
    exact checkMask10C2233P22
  · subst d
    exact checkMask10C2233P23
theorem checkMask10C2233P0000002:checkPacked 10 95500000 valMask10C2233 3 [2,3,3] [2,0,0,0,0,0,0]=true:=rfl
theorem hchecksMask10C2233 (j:ℕ)(hj:j≤6):
    checkPacked 10 95500000 valMask10C2233 (10-j-1)
      (List.replicate (10-4-j) 0++[2,3,3]) (2::List.replicate j 0)=true:=by
  interval_cases j
  · exact checkMask10C2233P2
  · exact checkMask10C2233P02
  · exact checkMask10C2233P002
  · exact checkMask10C2233P0002
  · exact checkMask10C2233P00002
  · exact checkMask10C2233P000002
  · exact checkMask10C2233P0000002
theorem symMask10C2233 (w:List (Fin 5)) (hp:w.Perm (List.replicate (10-4) 0++[2,2,3,3])):
    valMask10C2233 (conjWord w)=valMask10C2233 w:=by
  apply balanced_mask_sym _ bucketsMask10C2233 (by rfl) (by rfl) (by rfl) w 10 hp

def certMask10C2233:WordCert 10 95500000 (List.replicate (10-4) 0++[2,2,3,3]):=
  ⟨valMask10C2233,fun w hl hp=>balanced_checked 10 95500000 (by decide) valMask10C2233 symMask10C2233 (hchecksMask10C2233) w hl hp⟩
#print axioms certMask10C2233
end Pancake
