module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1224 : WordTrie := (node nil (node nil nil (node nil nil (node nil nil nil nil (leaf 685)) nil (node nil nil (leaf 268) nil nil)) nil (node nil nil (node nil nil (leaf 296) nil nil) nil nil)) (node nil (node nil nil (node nil nil nil nil (leaf 1000)) nil (node nil nil (leaf 360) nil nil)) (node nil (node nil nil nil nil (leaf 597)) nil nil (node nil (leaf 186) nil nil nil)) nil (node nil (node nil nil (leaf 267) nil nil) (node nil (leaf 171) nil nil nil) nil nil)) nil (node nil (node nil nil (node nil nil (leaf 360) nil nil) nil nil) (node nil (node nil nil (leaf 284) nil nil) (node nil (leaf 194) nil nil nil) nil nil) nil nil))
theorem checkSmall4C1224 : checkRest 4 95500000 treeSmall4C1224 4 [1,2,2,4] []=true := by decide +kernel
theorem verifySmall4C1224 : verifyTrie 4 95500000 [1,2,2,4] treeSmall4C1224=true := checkSmall4C1224
#print axioms verifySmall4C1224
end Pancake
