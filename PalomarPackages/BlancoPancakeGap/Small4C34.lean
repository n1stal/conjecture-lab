module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C34 : WordTrie := (node (node (node nil nil nil (node nil nil nil nil (leaf 1000)) (node nil nil nil (leaf 534) nil)) nil nil (node (node nil nil nil nil (leaf 687)) nil nil nil (node (leaf 636) nil nil nil nil)) (node (node nil nil nil (leaf 256) nil) nil nil (node (leaf 539) nil nil nil nil) nil)) nil nil (node (node (node nil nil nil nil (leaf 700)) nil nil nil (node (leaf 454) nil nil nil nil)) nil nil nil (node (node (leaf 611) nil nil nil nil) nil nil nil nil)) (node (node (node nil nil nil (leaf 291) nil) nil nil (node (leaf 391) nil nil nil nil) nil) nil nil (node (node (leaf 653) nil nil nil nil) nil nil nil nil) nil))
theorem checkSmall4C34 : checkRest 4 80880800 treeSmall4C34 4 [0,0,3,4] []=true := by decide +kernel
theorem verifySmall4C34 : verifyTrie 4 80880800 [0,0,3,4] treeSmall4C34=true := checkSmall4C34
#print axioms verifySmall4C34
end Pancake
