module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def subSmall5C12200 : WordTrie := (node nil (node nil nil (node nil nil (leaf 487) nil nil) nil nil) (node nil (node nil nil (leaf 888) nil nil) (node nil (leaf 462) nil nil nil) nil nil) nil nil)
def subSmall5C12201 : WordTrie := (node (node nil nil (node nil nil (leaf 205) nil nil) nil nil) nil (node (node nil nil (leaf 466) nil nil) nil (node (leaf 529) nil nil nil nil) nil nil) nil nil)
def subSmall5C12202 : WordTrie := (node (node nil (node nil nil (leaf 574) nil nil) (node nil (leaf 413) nil nil nil) nil nil) (node (node nil nil (leaf 564) nil nil) nil (node (leaf 938) nil nil nil nil) nil nil) (node (node nil (leaf 168) nil nil nil) (node (leaf 509) nil nil nil nil) nil nil nil) nil nil)
def subSmall5C12210 : WordTrie := (node (node nil nil (node nil nil (leaf 212) nil nil) nil nil) nil (node (node nil nil (leaf 285) nil nil) nil (node (leaf 283) nil nil nil nil) nil nil) nil nil)
def subSmall5C12212 : WordTrie := (node (node (node nil nil (leaf 528) nil nil) nil (node (leaf 569) nil nil nil nil) nil nil) nil (node (node (leaf 608) nil nil nil nil) nil nil nil nil) nil nil)
def subSmall5C12220 : WordTrie := (node (node nil (node nil nil (leaf 569) nil nil) (node nil (leaf 411) nil nil nil) nil nil) (node (node nil nil (leaf 368) nil nil) nil (node (leaf 661) nil nil nil nil) nil nil) (node (node nil (leaf 182) nil nil nil) (node (leaf 481) nil nil nil nil) nil nil nil) nil nil)
def subSmall5C12221 : WordTrie := (node (node (node nil nil (leaf 533) nil nil) nil (node (leaf 640) nil nil nil nil) nil nil) nil (node (node (leaf 1000) nil nil nil nil) nil nil nil nil) nil nil)
def subSmall5C12222 : WordTrie := (node (node (node nil (leaf 135) nil nil nil) (node (leaf 215) nil nil nil nil) nil nil nil) (node (node (leaf 540) nil nil nil nil) nil nil nil nil) nil nil nil)
def treeSmall5C122 : WordTrie := (node (node subSmall5C12200 subSmall5C12201 subSmall5C12202 nil nil) (node subSmall5C12210 nil subSmall5C12212 nil nil) (node subSmall5C12220 subSmall5C12221 subSmall5C12222 nil nil) nil nil)
theorem checkSmall5C122P0 : checkRest 5 84338000 treeSmall5C122 4 [0,1,2,2] [0]=true := by decide +kernel
theorem checkSmall5C122P1 : checkRest 5 84338000 treeSmall5C122 4 [0,0,2,2] [1]=true := by decide +kernel
theorem checkSmall5C122P2 : checkRest 5 84338000 treeSmall5C122 4 [0,0,1,2] [2]=true := by decide +kernel
theorem checkSmall5C122 : checkRest 5 84338000 treeSmall5C122 5 [0,0,1,2,2] []=true := by
  change (checkRest 5 84338000 treeSmall5C122 4 [0,1,2,2] [0] && checkRest 5 84338000 treeSmall5C122 4 [0,0,2,2] [1] && checkRest 5 84338000 treeSmall5C122 4 [0,0,1,2] [2] && true) = true
  rw [checkSmall5C122P0,checkSmall5C122P1,checkSmall5C122P2]
  rfl
theorem verifySmall5C122 : verifyTrie 5 84338000 [0,0,1,2,2] treeSmall5C122=true := checkSmall5C122
#print axioms verifySmall5C122
end Pancake
