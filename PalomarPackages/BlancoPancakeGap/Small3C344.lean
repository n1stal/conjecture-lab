module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C344 : WordTrie := (node nil nil nil (node nil nil nil nil (node nil nil nil nil (leaf 1000))) (node nil nil nil (node nil nil nil nil (leaf 795)) (node nil nil nil (leaf 596) nil)))
theorem checkSmall3C344 : checkRest 3 95500000 treeSmall3C344 3 [3,4,4] []=true := by decide +kernel
theorem verifySmall3C344 : verifyTrie 3 95500000 [3,4,4] treeSmall3C344=true := checkSmall3C344
#print axioms verifySmall3C344
end Pancake
