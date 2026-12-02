module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C124 : WordTrie := (node nil (node nil nil (node nil nil nil nil (leaf 645)) nil (node nil nil (leaf 800) nil nil)) (node nil (node nil nil nil nil (leaf 1000)) nil nil (node nil (leaf 612) nil nil nil)) nil (node nil (node nil nil (leaf 914) nil nil) (node nil (leaf 404) nil nil nil) nil nil))
theorem checkSmall3C124 : checkRest 3 76020000 treeSmall3C124 3 [1,2,4] []=true := by decide +kernel
theorem verifySmall3C124 : verifyTrie 3 76020000 [1,2,4] treeSmall3C124=true := checkSmall3C124
#print axioms verifySmall3C124
end Pancake
