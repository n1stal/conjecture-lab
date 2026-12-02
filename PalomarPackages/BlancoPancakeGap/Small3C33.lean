module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C33 : WordTrie := (node (node nil nil nil (node nil nil nil (leaf 1000) nil) nil) nil nil (node (node nil nil nil (leaf 1000) nil) nil nil (node (leaf 382) nil nil nil nil) nil) nil)
theorem checkSmall3C33 : checkRest 3 95500000 treeSmall3C33 3 [0,3,3] []=true := by decide +kernel
theorem verifySmall3C33 : verifyTrie 3 95500000 [0,3,3] treeSmall3C33=true := checkSmall3C33
#print axioms verifySmall3C33
end Pancake
