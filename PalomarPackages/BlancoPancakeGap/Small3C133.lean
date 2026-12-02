module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C133 : WordTrie := (node nil (node nil nil nil (node nil nil nil (leaf 585) nil) nil) nil (node nil (node nil nil nil (leaf 1000) nil) nil (node nil (leaf 695) nil nil nil) nil) nil)
theorem checkSmall3C133 : checkRest 3 95500000 treeSmall3C133 3 [1,3,3] []=true := by decide +kernel
theorem verifySmall3C133 : verifyTrie 3 95500000 [1,3,3] treeSmall3C133=true := checkSmall3C133
#print axioms verifySmall3C133
end Pancake
