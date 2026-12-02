module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def subSmall5C1200 : WordTrie := (node (node nil (node nil nil (leaf 499) nil nil) (node nil (leaf 1000) nil nil nil) nil nil) (node (node nil nil (leaf 186) nil nil) nil (node (leaf 456) nil nil nil nil) nil nil) (node (node nil (leaf 617) nil nil nil) (node (leaf 566) nil nil nil nil) nil nil nil) nil nil)
def subSmall5C1201 : WordTrie := (node (node (node nil nil (leaf 148) nil nil) nil (node (leaf 228) nil nil nil nil) nil nil) nil (node (node (leaf 463) nil nil nil nil) nil nil nil nil) nil nil)
def subSmall5C1202 : WordTrie := (node (node (node nil (leaf 560) nil nil nil) (node (leaf 332) nil nil nil nil) nil nil nil) (node (node (leaf 494) nil nil nil nil) nil nil nil nil) nil nil nil)
def subSmall5C1210 : WordTrie := (node (node (node nil nil (leaf 206) nil nil) nil (node (leaf 256) nil nil nil nil) nil nil) nil (node (node (leaf 320) nil nil nil nil) nil nil nil nil) nil nil)
def subSmall5C1220 : WordTrie := (node (node (node nil (leaf 612) nil nil nil) (node (leaf 335) nil nil nil nil) nil nil nil) (node (node (leaf 316) nil nil nil nil) nil nil nil nil) nil nil nil)
def treeSmall5C12 : WordTrie := (node (node subSmall5C1200 subSmall5C1201 subSmall5C1202 nil nil) (node subSmall5C1210 nil (node (node (node (leaf 570) nil nil nil nil) nil nil nil nil) nil nil nil nil) nil nil) (node subSmall5C1220 (node (node (node (leaf 511) nil nil nil nil) nil nil nil nil) nil nil nil nil) nil nil nil) nil nil)
theorem checkSmall5C12P0 : checkRest 5 95500000 treeSmall5C12 4 [0,0,1,2] [0]=true := by decide +kernel
theorem checkSmall5C12P1 : checkRest 5 95500000 treeSmall5C12 4 [0,0,0,2] [1]=true := by decide +kernel
theorem checkSmall5C12P2 : checkRest 5 95500000 treeSmall5C12 4 [0,0,0,1] [2]=true := by decide +kernel
theorem checkSmall5C12 : checkRest 5 95500000 treeSmall5C12 5 [0,0,0,1,2] []=true := by
  change (checkRest 5 95500000 treeSmall5C12 4 [0,0,1,2] [0] && checkRest 5 95500000 treeSmall5C12 4 [0,0,0,2] [1] && checkRest 5 95500000 treeSmall5C12 4 [0,0,0,1] [2] && true) = true
  rw [checkSmall5C12P0,checkSmall5C12P1,checkSmall5C12P2]
  rfl
theorem verifySmall5C12 : verifyTrie 5 95500000 [0,0,0,1,2] treeSmall5C12=true := checkSmall5C12
#print axioms verifySmall5C12
end Pancake
