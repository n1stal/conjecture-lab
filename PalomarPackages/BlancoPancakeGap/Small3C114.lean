module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C114 : WordTrie := (node nil (node nil (node nil nil nil nil (leaf 651)) nil nil (node nil (leaf 1000) nil nil nil)) nil nil (node nil (node nil (leaf 952) nil nil nil) nil nil nil))
theorem checkSmall3C114 : checkRest 3 95500000 treeSmall3C114 3 [1,1,4] []=true := by decide +kernel
theorem verifySmall3C114 : verifyTrie 3 95500000 [1,1,4] treeSmall3C114=true := checkSmall3C114
#print axioms verifySmall3C114
end Pancake
