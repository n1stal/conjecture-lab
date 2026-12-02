module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C2334 : WordTrie := (node nil nil (node nil nil nil (node nil nil nil (node nil nil nil nil (leaf 925)) (node nil nil nil (leaf 668) nil)) (node nil nil nil (node nil nil nil (leaf 297) nil) nil)) (node nil nil (node nil nil nil (node nil nil nil nil (leaf 967)) (node nil nil nil (leaf 493) nil)) (node nil nil (node nil nil nil nil (leaf 506)) nil (node nil nil (leaf 550) nil nil)) (node nil nil (node nil nil nil (leaf 409) nil) (node nil nil (leaf 1000) nil nil) nil)) (node nil nil (node nil nil nil (node nil nil nil (leaf 244) nil) nil) (node nil nil (node nil nil nil (leaf 493) nil) (node nil nil (leaf 787) nil nil) nil) nil))
theorem checkSmall4C2334 : checkRest 4 95500000 treeSmall4C2334 4 [2,3,3,4] []=true := by decide +kernel
theorem verifySmall4C2334 : verifyTrie 4 95500000 [2,3,3,4] treeSmall4C2334=true := checkSmall4C2334
#print axioms verifySmall4C2334
end Pancake
