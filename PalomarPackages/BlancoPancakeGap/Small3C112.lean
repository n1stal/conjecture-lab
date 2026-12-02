module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C112 : WordTrie := (node nil (node nil (node nil nil (leaf 596) nil nil) (node nil (leaf 795) nil nil nil) nil nil) (node nil (node nil (leaf 1000) nil nil nil) nil nil nil) nil nil)
theorem checkSmall3C112 : checkRest 3 95500000 treeSmall3C112 3 [1,1,2] []=true := by decide +kernel
theorem verifySmall3C112 : verifyTrie 3 95500000 [1,1,2] treeSmall3C112=true := checkSmall3C112
#print axioms verifySmall3C112
end Pancake
