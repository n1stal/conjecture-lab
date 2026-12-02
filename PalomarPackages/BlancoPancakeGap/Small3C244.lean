module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C244 : WordTrie := (node nil nil (node nil nil nil nil (node nil nil nil nil (leaf 915))) nil (node nil nil (node nil nil nil nil (leaf 390)) nil (node nil nil (leaf 1000) nil nil)))
theorem checkSmall3C244 : checkRest 3 95500000 treeSmall3C244 3 [2,4,4] []=true := by decide +kernel
theorem verifySmall3C244 : verifyTrie 3 95500000 [2,4,4] treeSmall3C244=true := checkSmall3C244
#print axioms verifySmall3C244
end Pancake
