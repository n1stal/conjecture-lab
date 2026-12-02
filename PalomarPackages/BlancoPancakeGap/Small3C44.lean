module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C44 : WordTrie := (node (node nil nil nil nil (node nil nil nil nil (leaf 1000))) nil nil nil (node (node nil nil nil nil (leaf 382)) nil nil nil (node (leaf 1000) nil nil nil nil)))
theorem checkSmall3C44 : checkRest 3 95500000 treeSmall3C44 3 [0,4,4] []=true := by decide +kernel
theorem verifySmall3C44 : verifyTrie 3 95500000 [0,4,4] treeSmall3C44=true := checkSmall3C44
#print axioms verifySmall3C44
end Pancake
