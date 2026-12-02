module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C12 : WordTrie := (node (node (node nil (node nil nil (leaf 534) nil nil) (node nil (leaf 1000) nil nil nil) nil nil) (node (node nil nil (leaf 256) nil nil) nil (node (leaf 539) nil nil nil nil) nil nil) (node (node nil (leaf 687) nil nil nil) (node (leaf 636) nil nil nil nil) nil nil nil) nil nil) (node (node (node nil nil (leaf 291) nil nil) nil (node (leaf 391) nil nil nil nil) nil nil) nil (node (node (leaf 653) nil nil nil nil) nil nil nil nil) nil nil) (node (node (node nil (leaf 700) nil nil nil) (node (leaf 454) nil nil nil nil) nil nil nil) (node (node (leaf 611) nil nil nil nil) nil nil nil nil) nil nil nil) nil nil)
theorem checkSmall4C12 : checkRest 4 80880800 treeSmall4C12 4 [0,0,1,2] []=true := by decide +kernel
theorem verifySmall4C12 : verifyTrie 4 80880800 [0,0,1,2] treeSmall4C12=true := checkSmall4C12
#print axioms verifySmall4C12
end Pancake
