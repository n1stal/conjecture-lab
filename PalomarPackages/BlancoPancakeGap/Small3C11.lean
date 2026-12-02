module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C11 : WordTrie := (node (node nil (node nil (leaf 1000) nil nil nil) nil nil nil) (node (node nil (leaf 382) nil nil nil) (node (leaf 1000) nil nil nil nil) nil nil nil) nil nil nil)
theorem checkSmall3C11 : checkRest 3 95500000 treeSmall3C11 3 [0,1,1] []=true := by decide +kernel
theorem verifySmall3C11 : verifyTrie 3 95500000 [0,1,1] treeSmall3C11=true := checkSmall3C11
#print axioms verifySmall3C11
end Pancake
