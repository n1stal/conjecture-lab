module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1234 : WordTrie := (node nil (node nil nil (node nil nil nil (node nil nil nil nil (leaf 350)) (node nil nil nil (leaf 555) nil)) (node nil nil (node nil nil nil nil (leaf 186)) nil (node nil nil (leaf 329) nil nil)) (node nil nil (node nil nil nil (leaf 825) nil) (node nil nil (leaf 914) nil nil) nil)) (node nil (node nil nil nil (node nil nil nil nil (leaf 416)) (node nil nil nil (leaf 1000) nil)) nil (node nil (node nil nil nil nil (leaf 779)) nil nil (node nil (leaf 823) nil nil nil)) (node nil (node nil nil nil (leaf 647) nil) nil (node nil (leaf 235) nil nil nil) nil)) (node nil (node nil nil (node nil nil nil nil (leaf 235)) nil (node nil nil (leaf 647) nil nil)) (node nil (node nil nil nil nil (leaf 823)) nil nil (node nil (leaf 779) nil nil nil)) nil (node nil (node nil nil (leaf 1000) nil nil) (node nil (leaf 416) nil nil nil) nil nil)) (node nil (node nil nil (node nil nil nil (leaf 914) nil) (node nil nil (leaf 825) nil nil) nil) (node nil (node nil nil nil (leaf 329) nil) nil (node nil (leaf 186) nil nil nil) nil) (node nil (node nil nil (leaf 555) nil nil) (node nil (leaf 350) nil nil nil) nil nil) nil))
theorem checkSmall4C1234P1 : checkRest 4 95500000 treeSmall4C1234 3 [2,3,4] [1]=true := by decide +kernel
theorem checkSmall4C1234P2 : checkRest 4 95500000 treeSmall4C1234 3 [1,3,4] [2]=true := by decide +kernel
theorem checkSmall4C1234P3 : checkRest 4 95500000 treeSmall4C1234 3 [1,2,4] [3]=true := by decide +kernel
theorem checkSmall4C1234P4 : checkRest 4 95500000 treeSmall4C1234 3 [1,2,3] [4]=true := by decide +kernel
theorem checkSmall4C1234 : checkRest 4 95500000 treeSmall4C1234 4 [1,2,3,4] []=true := by
  change (checkRest 4 95500000 treeSmall4C1234 3 [2,3,4] [1] && checkRest 4 95500000 treeSmall4C1234 3 [1,3,4] [2] && checkRest 4 95500000 treeSmall4C1234 3 [1,2,4] [3] && checkRest 4 95500000 treeSmall4C1234 3 [1,2,3] [4] && true) = true
  rw [checkSmall4C1234P1,checkSmall4C1234P2,checkSmall4C1234P3,checkSmall4C1234P4]
  rfl
theorem verifySmall4C1234 : verifyTrie 4 95500000 [1,2,3,4] treeSmall4C1234=true := checkSmall4C1234
#print axioms verifySmall4C1234
end Pancake
