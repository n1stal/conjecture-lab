module

public import Mask7C223Check0
public import Mask7C223Check1
public import Mask7C223Check2
public import Mask7C223Check3
public import Mask7C223Check4
public import Mask7C223Check5
public import Mask7C223Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask7C223P000 : checkPacked 7 88745500 valMask7C223 4 [0,2,2,3] [0,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,2,2,3]:List (Fin 5)).eraseDups = [0, 2, 3] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,2,2,3]:List (Fin 5)).erase (0:Fin 5) = [2, 2, 3] from rfl]
    exact checkMask7C223P0000
  · rw [show ([0,2,2,3]:List (Fin 5)).erase (2:Fin 5) = [0, 2, 3] from rfl]
    exact checkMask7C223P0002
  · rw [show ([0,2,2,3]:List (Fin 5)).erase (3:Fin 5) = [0, 2, 2] from rfl]
    exact checkMask7C223P0003
theorem checkMask7C223P002 : checkPacked 7 88745500 valMask7C223 4 [0,0,2,3] [2,0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,2,3]:List (Fin 5)).eraseDups = [0, 2, 3] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,2,3]:List (Fin 5)).erase (0:Fin 5) = [0, 2, 3] from rfl]
    exact checkMask7C223P0020
  · rw [show ([0,0,2,3]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 3] from rfl]
    exact checkMask7C223P0022
  · rw [show ([0,0,2,3]:List (Fin 5)).erase (3:Fin 5) = [0, 0, 2] from rfl]
    exact checkMask7C223P0023
theorem checkMask7C223P00 : checkPacked 7 88745500 valMask7C223 5 [0,0,2,2,3] [0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,2,2,3]:List (Fin 5)).eraseDups = [0, 2, 3] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,2,2,3]:List (Fin 5)).erase (0:Fin 5) = [0, 2, 2, 3] from rfl]
    exact checkMask7C223P000
  · rw [show ([0,0,2,2,3]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 2, 3] from rfl]
    exact checkMask7C223P002
  · rw [show ([0,0,2,2,3]:List (Fin 5)).erase (3:Fin 5) = [0, 0, 2, 2] from rfl]
    exact checkMask7C223P003
theorem checkMask7C223P020 : checkPacked 7 88745500 valMask7C223 4 [0,0,2,3] [0,2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,2,3]:List (Fin 5)).eraseDups = [0, 2, 3] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,2,3]:List (Fin 5)).erase (0:Fin 5) = [0, 2, 3] from rfl]
    exact checkMask7C223P0200
  · rw [show ([0,0,2,3]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 3] from rfl]
    exact checkMask7C223P0202
  · rw [show ([0,0,2,3]:List (Fin 5)).erase (3:Fin 5) = [0, 0, 2] from rfl]
    exact checkMask7C223P0203
theorem checkMask7C223P02 : checkPacked 7 88745500 valMask7C223 5 [0,0,0,2,3] [2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,2,3]:List (Fin 5)).eraseDups = [0, 2, 3] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,0,2,3]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 2, 3] from rfl]
    exact checkMask7C223P020
  · rw [show ([0,0,0,2,3]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 3] from rfl]
    exact checkMask7C223P022
  · rw [show ([0,0,0,2,3]:List (Fin 5)).erase (3:Fin 5) = [0, 0, 0, 2] from rfl]
    exact checkMask7C223P023
theorem checkMask7C223P03 : checkPacked 7 88745500 valMask7C223 5 [0,0,0,2,2] [3,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,2,2]:List (Fin 5)).eraseDups = [0, 2] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · rw [show ([0,0,0,2,2]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 2, 2] from rfl]
    exact checkMask7C223P030
  · rw [show ([0,0,0,2,2]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 2] from rfl]
    exact checkMask7C223P032
theorem checkMask7C223P0 : checkPacked 7 88745500 valMask7C223 6 [0,0,0,2,2,3] [0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,2,2,3]:List (Fin 5)).eraseDups = [0, 2, 3] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,0,2,2,3]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 2, 2, 3] from rfl]
    exact checkMask7C223P00
  · rw [show ([0,0,0,2,2,3]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 2, 3] from rfl]
    exact checkMask7C223P02
  · rw [show ([0,0,0,2,2,3]:List (Fin 5)).erase (3:Fin 5) = [0, 0, 0, 2, 2] from rfl]
    exact checkMask7C223P03
theorem checkMask7C223P200 : checkPacked 7 88745500 valMask7C223 4 [0,0,2,3] [0,0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,2,3]:List (Fin 5)).eraseDups = [0, 2, 3] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,2,3]:List (Fin 5)).erase (0:Fin 5) = [0, 2, 3] from rfl]
    exact checkMask7C223P2000
  · rw [show ([0,0,2,3]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 3] from rfl]
    exact checkMask7C223P2002
  · rw [show ([0,0,2,3]:List (Fin 5)).erase (3:Fin 5) = [0, 0, 2] from rfl]
    exact checkMask7C223P2003
theorem checkMask7C223P20 : checkPacked 7 88745500 valMask7C223 5 [0,0,0,2,3] [0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,2,3]:List (Fin 5)).eraseDups = [0, 2, 3] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,0,2,3]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 2, 3] from rfl]
    exact checkMask7C223P200
  · rw [show ([0,0,0,2,3]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 3] from rfl]
    exact checkMask7C223P202
  · rw [show ([0,0,0,2,3]:List (Fin 5)).erase (3:Fin 5) = [0, 0, 0, 2] from rfl]
    exact checkMask7C223P203
theorem checkMask7C223P2 : checkPacked 7 88745500 valMask7C223 6 [0,0,0,0,2,3] [2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,0,2,3]:List (Fin 5)).eraseDups = [0, 2, 3] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,0,0,2,3]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 0, 2, 3] from rfl]
    exact checkMask7C223P20
  · rw [show ([0,0,0,0,2,3]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 0, 3] from rfl]
    exact checkMask7C223P22
  · rw [show ([0,0,0,0,2,3]:List (Fin 5)).erase (3:Fin 5) = [0, 0, 0, 0, 2] from rfl]
    exact checkMask7C223P23
theorem checkMask7C223P30 : checkPacked 7 88745500 valMask7C223 5 [0,0,0,2,2] [0,3]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,2,2]:List (Fin 5)).eraseDups = [0, 2] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · rw [show ([0,0,0,2,2]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 2, 2] from rfl]
    exact checkMask7C223P300
  · rw [show ([0,0,0,2,2]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 2] from rfl]
    exact checkMask7C223P302
theorem checkMask7C223P3 : checkPacked 7 88745500 valMask7C223 6 [0,0,0,0,2,2] [3]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,0,2,2]:List (Fin 5)).eraseDups = [0, 2] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · rw [show ([0,0,0,0,2,2]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 0, 2, 2] from rfl]
    exact checkMask7C223P30
  · rw [show ([0,0,0,0,2,2]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 0, 2] from rfl]
    exact checkMask7C223P32
theorem checkMask7C223 : checkPacked 7 88745500 valMask7C223 7 [0,0,0,0,2,2,3] []=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,0,2,2,3]:List (Fin 5)).eraseDups = [0, 2, 3] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,0,0,2,2,3]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 0, 2, 2, 3] from rfl]
    exact checkMask7C223P0
  · rw [show ([0,0,0,0,2,2,3]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 0, 2, 3] from rfl]
    exact checkMask7C223P2
  · rw [show ([0,0,0,0,2,2,3]:List (Fin 5)).erase (3:Fin 5) = [0, 0, 0, 0, 2, 2] from rfl]
    exact checkMask7C223P3
theorem verifyMask7C223 : checkPacked 7 88745500 valMask7C223 7 [0,0,0,0,2,2,3] []=true := checkMask7C223
#print axioms verifyMask7C223
end Pancake
