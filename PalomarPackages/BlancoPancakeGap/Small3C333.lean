module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C333 : WordTrie := (node nil nil nil (node nil nil nil (node nil nil nil (leaf 1000) nil) nil) nil)
theorem checkSmall3C333 : checkRest 3 95500000 treeSmall3C333 3 [3,3,3] []=true := by decide +kernel
theorem verifySmall3C333 : verifyTrie 3 95500000 [3,3,3] treeSmall3C333=true := checkSmall3C333
#print axioms verifySmall3C333
end Pancake
