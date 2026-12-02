module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def subSmall5C1223412 : WordTrie := (node nil nil (node nil nil nil (node nil nil nil nil (leaf 548)) (node nil nil nil (leaf 292) nil)) (node nil nil (node nil nil nil nil (leaf 388)) nil (node nil nil (leaf 349) nil nil)) (node nil nil (node nil nil nil (leaf 235) nil) (node nil nil (leaf 537) nil nil) nil))
def subSmall5C1223413 : WordTrie := (node nil nil (node nil nil (node nil nil nil nil (leaf 236)) nil (node nil nil (leaf 198) nil nil)) nil (node nil nil (node nil nil (leaf 318) nil nil) nil nil))
def subSmall5C1223414 : WordTrie := (node nil nil (node nil nil (node nil nil nil (leaf 381) nil) (node nil nil (leaf 846) nil nil) nil) (node nil nil (node nil nil (leaf 827) nil nil) nil nil) nil)
def subSmall5C1223421 : WordTrie := (node nil nil (node nil nil nil (node nil nil nil nil (leaf 635)) (node nil nil nil (leaf 375) nil)) (node nil nil (node nil nil nil nil (leaf 312)) nil (node nil nil (leaf 400) nil nil)) (node nil nil (node nil nil nil (leaf 470) nil) (node nil nil (leaf 1000) nil nil) nil))
def subSmall5C1223422 : WordTrie := (node nil (node nil nil nil (node nil nil nil nil (leaf 466)) (node nil nil nil (leaf 455) nil)) nil (node nil (node nil nil nil nil (leaf 577)) nil nil (node nil (leaf 448) nil nil nil)) (node nil (node nil nil nil (leaf 294) nil) nil (node nil (leaf 177) nil nil nil) nil))
def subSmall5C1223423 : WordTrie := (node nil (node nil nil (node nil nil nil nil (leaf 368)) nil (node nil nil (leaf 772) nil nil)) (node nil (node nil nil nil nil (leaf 934)) nil nil (node nil (leaf 603) nil nil nil)) nil (node nil (node nil nil (leaf 909) nil nil) (node nil (leaf 270) nil nil nil) nil nil))
def subSmall5C1223424 : WordTrie := (node nil (node nil nil (node nil nil nil (leaf 407) nil) (node nil nil (leaf 714) nil nil) nil) (node nil (node nil nil nil (leaf 159) nil) nil (node nil (leaf 134) nil nil nil) nil) (node nil (node nil nil (leaf 304) nil nil) (node nil (leaf 171) nil nil nil) nil nil) nil)
def subSmall5C1223431 : WordTrie := (node nil nil (node nil nil (node nil nil nil nil (leaf 243)) nil (node nil nil (leaf 239) nil nil)) nil (node nil nil (node nil nil (leaf 593) nil nil) nil nil))
def subSmall5C1223432 : WordTrie := (node nil (node nil nil (node nil nil nil nil (leaf 423)) nil (node nil nil (leaf 769) nil nil)) (node nil (node nil nil nil nil (leaf 787)) nil nil (node nil (leaf 469) nil nil nil)) nil (node nil (node nil nil (leaf 784) nil nil) (node nil (leaf 198) nil nil nil) nil nil))
def subSmall5C1223434 : WordTrie := (node nil (node nil nil (node nil nil (leaf 874) nil nil) nil nil) (node nil (node nil nil (leaf 463) nil nil) (node nil (leaf 193) nil nil nil) nil nil) nil nil)
def subSmall5C1223441 : WordTrie := (node nil nil (node nil nil (node nil nil nil (leaf 464) nil) (node nil nil (leaf 958) nil nil) nil) (node nil nil (node nil nil (leaf 767) nil nil) nil nil) nil)
def subSmall5C1223442 : WordTrie := (node nil (node nil nil (node nil nil nil (leaf 233) nil) (node nil nil (leaf 359) nil nil) nil) (node nil (node nil nil nil (leaf 173) nil) nil (node nil (leaf 157) nil nil nil) nil) (node nil (node nil nil (leaf 237) nil nil) (node nil (leaf 185) nil nil nil) nil nil) nil)
def subSmall5C1223443 : WordTrie := (node nil (node nil nil (node nil nil (leaf 525) nil nil) nil nil) (node nil (node nil nil (leaf 457) nil nil) (node nil (leaf 247) nil nil nil) nil nil) nil nil)
def treeSmall5C12234 : WordTrie := (node nil (node nil nil subSmall5C1223412 subSmall5C1223413 subSmall5C1223414) (node nil subSmall5C1223421 subSmall5C1223422 subSmall5C1223423 subSmall5C1223424) (node nil subSmall5C1223431 subSmall5C1223432 nil subSmall5C1223434) (node nil subSmall5C1223441 subSmall5C1223442 subSmall5C1223443 nil))
theorem checkSmall5C12234P1 : checkRest 5 93000000 treeSmall5C12234 4 [2,2,3,4] [1]=true := by decide +kernel
theorem checkSmall5C12234P21 : checkRest 5 93000000 treeSmall5C12234 3 [2,3,4] [1,2]=true := by decide +kernel
theorem checkSmall5C12234P22 : checkRest 5 93000000 treeSmall5C12234 3 [1,3,4] [2,2]=true := by decide +kernel
theorem checkSmall5C12234P23 : checkRest 5 93000000 treeSmall5C12234 3 [1,2,4] [3,2]=true := by decide +kernel
theorem checkSmall5C12234P24 : checkRest 5 93000000 treeSmall5C12234 3 [1,2,3] [4,2]=true := by decide +kernel
theorem checkSmall5C12234P2 : checkRest 5 93000000 treeSmall5C12234 4 [1,2,3,4] [2]=true := by
  change (checkRest 5 93000000 treeSmall5C12234 3 [2,3,4] [1,2] && checkRest 5 93000000 treeSmall5C12234 3 [1,3,4] [2,2] && checkRest 5 93000000 treeSmall5C12234 3 [1,2,4] [3,2] && checkRest 5 93000000 treeSmall5C12234 3 [1,2,3] [4,2] && true) = true
  rw [checkSmall5C12234P21,checkSmall5C12234P22,checkSmall5C12234P23,checkSmall5C12234P24]
  rfl
theorem checkSmall5C12234P3 : checkRest 5 93000000 treeSmall5C12234 4 [1,2,2,4] [3]=true := by decide +kernel
theorem checkSmall5C12234P4 : checkRest 5 93000000 treeSmall5C12234 4 [1,2,2,3] [4]=true := by decide +kernel
theorem checkSmall5C12234 : checkRest 5 93000000 treeSmall5C12234 5 [1,2,2,3,4] []=true := by
  change (checkRest 5 93000000 treeSmall5C12234 4 [2,2,3,4] [1] && checkRest 5 93000000 treeSmall5C12234 4 [1,2,3,4] [2] && checkRest 5 93000000 treeSmall5C12234 4 [1,2,2,4] [3] && checkRest 5 93000000 treeSmall5C12234 4 [1,2,2,3] [4] && true) = true
  rw [checkSmall5C12234P1,checkSmall5C12234P2,checkSmall5C12234P3,checkSmall5C12234P4]
  rfl
theorem verifySmall5C12234 : verifyTrie 5 93000000 [1,2,2,3,4] treeSmall5C12234=true := checkSmall5C12234
#print axioms verifySmall5C12234
end Pancake
