module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C224 : WordTrie := (node nil nil (node nil nil (node nil nil nil nil (leaf 695)) nil (node nil nil (leaf 1000) nil nil)) nil (node nil nil (node nil nil (leaf 585) nil nil) nil nil))
theorem checkSmall3C224 : checkRest 3 95500000 treeSmall3C224 3 [2,2,4] []=true := by decide +kernel
theorem verifySmall3C224 : verifyTrie 3 95500000 [2,2,4] treeSmall3C224=true := checkSmall3C224
#print axioms verifySmall3C224
end Pancake
