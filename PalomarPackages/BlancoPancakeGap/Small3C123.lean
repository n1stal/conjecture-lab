module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C123 : WordTrie := (node nil (node nil nil (node nil nil nil (leaf 347) nil) (node nil nil (leaf 220) nil nil) nil) (node nil (node nil nil nil (leaf 300) nil) nil (node nil (leaf 981) nil nil nil) nil) (node nil (node nil nil (leaf 148) nil nil) (node nil (leaf 1000) nil nil nil) nil nil) nil)
theorem checkSmall3C123 : checkRest 3 95500000 treeSmall3C123 3 [1,2,3] []=true := by decide +kernel
theorem verifySmall3C123 : verifyTrie 3 95500000 [1,2,3] treeSmall3C123=true := checkSmall3C123
#print axioms verifySmall3C123
end Pancake
