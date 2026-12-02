module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C111 : WordTrie := (node nil (node nil (node nil (leaf 1000) nil nil nil) nil nil nil) nil nil nil)
theorem checkSmall3C111 : checkRest 3 95500000 treeSmall3C111 3 [1,1,1] []=true := by decide +kernel
theorem verifySmall3C111 : verifyTrie 3 95500000 [1,1,1] treeSmall3C111=true := checkSmall3C111
#print axioms verifySmall3C111
end Pancake
