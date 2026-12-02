module

public import Mask6C122Check0
public import Mask6C122Check1
public import Mask6C122Check2
public import Mask6C122Check3
public import Mask6C122Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask6C122P00 : checkPacked 6 95500000 valMask6C122 4 [0,1,2,2] [0,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,1,2,2]:List (Fin 5)).eraseDups = [0, 1, 2] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,1,2,2]:List (Fin 5)).erase (0:Fin 5) = [1, 2, 2] from rfl]
    exact checkMask6C122P000
  · rw [show ([0,1,2,2]:List (Fin 5)).erase (1:Fin 5) = [0, 2, 2] from rfl]
    exact checkMask6C122P001
  · rw [show ([0,1,2,2]:List (Fin 5)).erase (2:Fin 5) = [0, 1, 2] from rfl]
    exact checkMask6C122P002
theorem checkMask6C122P02 : checkPacked 6 95500000 valMask6C122 4 [0,0,1,2] [2,0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,1,2]:List (Fin 5)).eraseDups = [0, 1, 2] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,1,2]:List (Fin 5)).erase (0:Fin 5) = [0, 1, 2] from rfl]
    exact checkMask6C122P020
  · rw [show ([0,0,1,2]:List (Fin 5)).erase (1:Fin 5) = [0, 0, 2] from rfl]
    exact checkMask6C122P021
  · rw [show ([0,0,1,2]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 1] from rfl]
    exact checkMask6C122P022
theorem checkMask6C122P0 : checkPacked 6 95500000 valMask6C122 5 [0,0,1,2,2] [0]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,1,2,2]:List (Fin 5)).eraseDups = [0, 1, 2] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,1,2,2]:List (Fin 5)).erase (0:Fin 5) = [0, 1, 2, 2] from rfl]
    exact checkMask6C122P00
  · rw [show ([0,0,1,2,2]:List (Fin 5)).erase (1:Fin 5) = [0, 0, 2, 2] from rfl]
    exact checkMask6C122P01
  · rw [show ([0,0,1,2,2]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 1, 2] from rfl]
    exact checkMask6C122P02
theorem checkMask6C122P1 : checkPacked 6 95500000 valMask6C122 5 [0,0,0,2,2] [1]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,2,2]:List (Fin 5)).eraseDups = [0, 2] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · rw [show ([0,0,0,2,2]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 2, 2] from rfl]
    exact checkMask6C122P10
  · rw [show ([0,0,0,2,2]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 2] from rfl]
    exact checkMask6C122P12
theorem checkMask6C122P20 : checkPacked 6 95500000 valMask6C122 4 [0,0,1,2] [0,2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,1,2]:List (Fin 5)).eraseDups = [0, 1, 2] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,1,2]:List (Fin 5)).erase (0:Fin 5) = [0, 1, 2] from rfl]
    exact checkMask6C122P200
  · rw [show ([0,0,1,2]:List (Fin 5)).erase (1:Fin 5) = [0, 0, 2] from rfl]
    exact checkMask6C122P201
  · rw [show ([0,0,1,2]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 1] from rfl]
    exact checkMask6C122P202
theorem checkMask6C122P2 : checkPacked 6 95500000 valMask6C122 5 [0,0,0,1,2] [2]=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,1,2]:List (Fin 5)).eraseDups = [0, 1, 2] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,0,1,2]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 1, 2] from rfl]
    exact checkMask6C122P20
  · rw [show ([0,0,0,1,2]:List (Fin 5)).erase (1:Fin 5) = [0, 0, 0, 2] from rfl]
    exact checkMask6C122P21
  · rw [show ([0,0,0,1,2]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 1] from rfl]
    exact checkMask6C122P22
theorem checkMask6C122 : checkPacked 6 95500000 valMask6C122 6 [0,0,0,1,2,2] []=true := by
  rw [checkPacked]
  apply List.all_eq_true.mpr
  intro d hd
  rw [show ([0,0,0,1,2,2]:List (Fin 5)).eraseDups = [0, 1, 2] from rfl] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [show ([0,0,0,1,2,2]:List (Fin 5)).erase (0:Fin 5) = [0, 0, 1, 2, 2] from rfl]
    exact checkMask6C122P0
  · rw [show ([0,0,0,1,2,2]:List (Fin 5)).erase (1:Fin 5) = [0, 0, 0, 2, 2] from rfl]
    exact checkMask6C122P1
  · rw [show ([0,0,0,1,2,2]:List (Fin 5)).erase (2:Fin 5) = [0, 0, 0, 1, 2] from rfl]
    exact checkMask6C122P2
theorem verifyMask6C122 : checkPacked 6 95500000 valMask6C122 6 [0,0,0,1,2,2] []=true := checkMask6C122
#print axioms verifyMask6C122
end Pancake
