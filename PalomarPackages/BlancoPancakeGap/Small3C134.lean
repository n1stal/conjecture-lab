module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C134 : WordTrie := (node nil (node nil nil nil (node nil nil nil nil (leaf 404)) (node nil nil nil (leaf 914) nil)) nil (node nil (node nil nil nil nil (leaf 612)) nil nil (node nil (leaf 1000) nil nil nil)) (node nil (node nil nil nil (leaf 800) nil) nil (node nil (leaf 645) nil nil nil) nil))
theorem checkSmall3C134 : checkRest 3 76020000 treeSmall3C134 3 [1,3,4] []=true := by decide +kernel
theorem verifySmall3C134 : verifyTrie 3 76020000 [1,3,4] treeSmall3C134=true := checkSmall3C134
#print axioms verifySmall3C134
end Pancake
