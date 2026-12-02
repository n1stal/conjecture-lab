module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def subSmall5C33400 : WordTrie := (node nil nil nil (node nil nil nil (node nil nil nil nil (leaf 462)) (node nil nil nil (leaf 888) nil)) (node nil nil nil (node nil nil nil (leaf 487) nil) nil))
def subSmall5C33403 : WordTrie := (node (node nil nil nil (node nil nil nil nil (leaf 413)) (node nil nil nil (leaf 574) nil)) nil nil (node (node nil nil nil nil (leaf 168)) nil nil nil (node (leaf 509) nil nil nil nil)) (node (node nil nil nil (leaf 564) nil) nil nil (node (leaf 938) nil nil nil nil) nil))
def subSmall5C33404 : WordTrie := (node (node nil nil nil (node nil nil nil (leaf 205) nil) nil) nil nil (node (node nil nil nil (leaf 466) nil) nil nil (node (leaf 529) nil nil nil nil) nil) nil)
def subSmall5C33430 : WordTrie := (node (node nil nil nil (node nil nil nil nil (leaf 411)) (node nil nil nil (leaf 569) nil)) nil nil (node (node nil nil nil nil (leaf 182)) nil nil nil (node (leaf 481) nil nil nil nil)) (node (node nil nil nil (leaf 368) nil) nil nil (node (leaf 661) nil nil nil nil) nil))
def subSmall5C33433 : WordTrie := (node (node (node nil nil nil nil (leaf 135)) nil nil nil (node (leaf 215) nil nil nil nil)) nil nil nil (node (node (leaf 540) nil nil nil nil) nil nil nil nil))
def subSmall5C33434 : WordTrie := (node (node (node nil nil nil (leaf 533) nil) nil nil (node (leaf 640) nil nil nil nil) nil) nil nil (node (node (leaf 1000) nil nil nil nil) nil nil nil nil) nil)
def subSmall5C33440 : WordTrie := (node (node nil nil nil (node nil nil nil (leaf 212) nil) nil) nil nil (node (node nil nil nil (leaf 285) nil) nil nil (node (leaf 283) nil nil nil nil) nil) nil)
def subSmall5C33443 : WordTrie := (node (node (node nil nil nil (leaf 528) nil) nil nil (node (leaf 569) nil nil nil nil) nil) nil nil (node (node (leaf 608) nil nil nil nil) nil nil nil nil) nil)
def treeSmall5C334 : WordTrie := (node (node subSmall5C33400 nil nil subSmall5C33403 subSmall5C33404) nil nil (node subSmall5C33430 nil nil subSmall5C33433 subSmall5C33434) (node subSmall5C33440 nil nil subSmall5C33443 nil))
theorem checkSmall5C334P0 : checkRest 5 84338000 treeSmall5C334 4 [0,3,3,4] [0]=true := by decide +kernel
theorem checkSmall5C334P3 : checkRest 5 84338000 treeSmall5C334 4 [0,0,3,4] [3]=true := by decide +kernel
theorem checkSmall5C334P4 : checkRest 5 84338000 treeSmall5C334 4 [0,0,3,3] [4]=true := by decide +kernel
theorem checkSmall5C334 : checkRest 5 84338000 treeSmall5C334 5 [0,0,3,3,4] []=true := by
  change (checkRest 5 84338000 treeSmall5C334 4 [0,3,3,4] [0] && checkRest 5 84338000 treeSmall5C334 4 [0,0,3,4] [3] && checkRest 5 84338000 treeSmall5C334 4 [0,0,3,3] [4] && true) = true
  rw [checkSmall5C334P0,checkSmall5C334P3,checkSmall5C334P4]
  rfl
theorem verifySmall5C334 : verifyTrie 5 84338000 [0,0,3,3,4] treeSmall5C334=true := checkSmall5C334
#print axioms verifySmall5C334
end Pancake
