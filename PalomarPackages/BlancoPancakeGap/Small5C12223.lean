module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def subSmall5C1222312 : WordTrie := (node nil nil (node nil nil (node nil nil nil (leaf 610) nil) (node nil nil (leaf 727) nil nil) nil) (node nil nil (node nil nil (leaf 478) nil nil) nil nil) nil)
def subSmall5C1222321 : WordTrie := (node nil nil (node nil nil (node nil nil nil (leaf 935) nil) (node nil nil (leaf 1000) nil nil) nil) (node nil nil (node nil nil (leaf 440) nil nil) nil nil) nil)
def subSmall5C1222322 : WordTrie := (node nil (node nil nil (node nil nil nil (leaf 730) nil) (node nil nil (leaf 527) nil nil) nil) (node nil (node nil nil nil (leaf 314) nil) nil (node nil (leaf 145) nil nil nil) nil) (node nil (node nil nil (leaf 480) nil nil) (node nil (leaf 368) nil nil nil) nil nil) nil)
def subSmall5C1222323 : WordTrie := (node nil (node nil nil (node nil nil (leaf 526) nil nil) nil nil) (node nil (node nil nil (leaf 988) nil nil) (node nil (leaf 566) nil nil nil) nil nil) nil nil)
def subSmall5C1222332 : WordTrie := (node nil (node nil nil (node nil nil (leaf 703) nil nil) nil nil) (node nil (node nil nil (leaf 922) nil nil) (node nil (leaf 483) nil nil nil) nil nil) nil nil)
def treeSmall5C12223 : WordTrie := (node nil (node nil nil subSmall5C1222312 (node nil nil (node nil nil (node nil nil (leaf 216) nil nil) nil nil) nil nil) nil) (node nil subSmall5C1222321 subSmall5C1222322 subSmall5C1222323 nil) (node nil (node nil nil (node nil nil (node nil nil (leaf 300) nil nil) nil nil) nil nil) subSmall5C1222332 nil nil) nil)
theorem checkSmall5C12223P1 : checkRest 5 93000000 treeSmall5C12223 4 [2,2,2,3] [1]=true := by decide +kernel
theorem checkSmall5C12223P2 : checkRest 5 93000000 treeSmall5C12223 4 [1,2,2,3] [2]=true := by decide +kernel
theorem checkSmall5C12223P3 : checkRest 5 93000000 treeSmall5C12223 4 [1,2,2,2] [3]=true := by decide +kernel
theorem checkSmall5C12223 : checkRest 5 93000000 treeSmall5C12223 5 [1,2,2,2,3] []=true := by
  change (checkRest 5 93000000 treeSmall5C12223 4 [2,2,2,3] [1] && checkRest 5 93000000 treeSmall5C12223 4 [1,2,2,3] [2] && checkRest 5 93000000 treeSmall5C12223 4 [1,2,2,2] [3] && true) = true
  rw [checkSmall5C12223P1,checkSmall5C12223P2,checkSmall5C12223P3]
  rfl
theorem verifySmall5C12223 : verifyTrie 5 93000000 [1,2,2,2,3] treeSmall5C12223=true := checkSmall5C12223
#print axioms verifySmall5C12223
end Pancake
