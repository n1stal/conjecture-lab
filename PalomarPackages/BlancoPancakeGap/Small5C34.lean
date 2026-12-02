module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def subSmall5C3400 : WordTrie := (node (node nil nil nil (node nil nil nil nil (leaf 1000)) (node nil nil nil (leaf 499) nil)) nil nil (node (node nil nil nil nil (leaf 617)) nil nil nil (node (leaf 566) nil nil nil nil)) (node (node nil nil nil (leaf 186) nil) nil nil (node (leaf 456) nil nil nil nil) nil))
def subSmall5C3403 : WordTrie := (node (node (node nil nil nil nil (leaf 560)) nil nil nil (node (leaf 332) nil nil nil nil)) nil nil nil (node (node (leaf 494) nil nil nil nil) nil nil nil nil))
def subSmall5C3404 : WordTrie := (node (node (node nil nil nil (leaf 148) nil) nil nil (node (leaf 228) nil nil nil nil) nil) nil nil (node (node (leaf 463) nil nil nil nil) nil nil nil nil) nil)
def subSmall5C3430 : WordTrie := (node (node (node nil nil nil nil (leaf 612)) nil nil nil (node (leaf 335) nil nil nil nil)) nil nil nil (node (node (leaf 316) nil nil nil nil) nil nil nil nil))
def subSmall5C3440 : WordTrie := (node (node (node nil nil nil (leaf 206) nil) nil nil (node (leaf 256) nil nil nil nil) nil) nil nil (node (node (leaf 320) nil nil nil nil) nil nil nil nil) nil)
def treeSmall5C34 : WordTrie := (node (node subSmall5C3400 nil nil subSmall5C3403 subSmall5C3404) nil nil (node subSmall5C3430 nil nil nil (node (node (node (leaf 511) nil nil nil nil) nil nil nil nil) nil nil nil nil)) (node subSmall5C3440 nil nil (node (node (node (leaf 570) nil nil nil nil) nil nil nil nil) nil nil nil nil) nil))
theorem checkSmall5C34P0 : checkRest 5 95500000 treeSmall5C34 4 [0,0,3,4] [0]=true := by decide +kernel
theorem checkSmall5C34P3 : checkRest 5 95500000 treeSmall5C34 4 [0,0,0,4] [3]=true := by decide +kernel
theorem checkSmall5C34P4 : checkRest 5 95500000 treeSmall5C34 4 [0,0,0,3] [4]=true := by decide +kernel
theorem checkSmall5C34 : checkRest 5 95500000 treeSmall5C34 5 [0,0,0,3,4] []=true := by
  change (checkRest 5 95500000 treeSmall5C34 4 [0,0,3,4] [0] && checkRest 5 95500000 treeSmall5C34 4 [0,0,0,4] [3] && checkRest 5 95500000 treeSmall5C34 4 [0,0,0,3] [4] && true) = true
  rw [checkSmall5C34P0,checkSmall5C34P3,checkSmall5C34P4]
  rfl
theorem verifySmall5C34 : verifyTrie 5 95500000 [0,0,0,3,4] treeSmall5C34=true := checkSmall5C34
#print axioms verifySmall5C34
end Pancake
