module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C234 : WordTrie := (node nil nil (node nil nil nil (node nil nil nil nil (leaf 1000)) (node nil nil nil (leaf 148) nil)) (node nil nil (node nil nil nil nil (leaf 981)) nil (node nil nil (leaf 300) nil nil)) (node nil nil (node nil nil nil (leaf 220) nil) (node nil nil (leaf 347) nil nil) nil))
theorem checkSmall3C234 : checkRest 3 95500000 treeSmall3C234 3 [2,3,4] []=true := by decide +kernel
theorem verifySmall3C234 : verifyTrie 3 95500000 [2,3,4] treeSmall3C234=true := checkSmall3C234
#print axioms verifySmall3C234
end Pancake
