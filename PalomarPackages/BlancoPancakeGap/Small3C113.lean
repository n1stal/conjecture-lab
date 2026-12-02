module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C113 : WordTrie := (node nil (node nil (node nil nil nil (leaf 1000) nil) nil (node nil (leaf 390) nil nil nil) nil) nil (node nil (node nil (leaf 915) nil nil nil) nil nil nil) nil)
theorem checkSmall3C113 : checkRest 3 95500000 treeSmall3C113 3 [1,1,3] []=true := by decide +kernel
theorem verifySmall3C113 : verifyTrie 3 95500000 [1,1,3] treeSmall3C113=true := checkSmall3C113
#print axioms verifySmall3C113
end Pancake
