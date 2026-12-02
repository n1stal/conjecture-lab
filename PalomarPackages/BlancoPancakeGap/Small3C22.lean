module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C22 : WordTrie := (node (node nil nil (node nil nil (leaf 1000) nil nil) nil nil) nil (node (node nil nil (leaf 1000) nil nil) nil (node (leaf 382) nil nil nil nil) nil nil) nil nil)
theorem checkSmall3C22 : checkRest 3 95500000 treeSmall3C22 3 [0,2,2] []=true := by decide +kernel
theorem verifySmall3C22 : verifyTrie 3 95500000 [0,2,2] treeSmall3C22=true := checkSmall3C22
#print axioms verifySmall3C22
end Pancake
