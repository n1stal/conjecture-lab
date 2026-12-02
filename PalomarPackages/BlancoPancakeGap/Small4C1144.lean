module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1144 : WordTrie := (node nil (node nil (node nil nil nil nil (node nil nil nil nil (leaf 651))) nil nil (node nil (node nil nil nil nil (leaf 1000)) nil nil (node nil (leaf 952) nil nil nil))) nil nil (node nil (node nil (node nil nil nil nil (leaf 952)) nil nil (node nil (leaf 1000) nil nil nil)) nil nil (node nil (node nil (leaf 651) nil nil nil) nil nil nil)))
theorem checkSmall4C1144 : checkRest 4 95500000 treeSmall4C1144 4 [1,1,4,4] []=true := by decide +kernel
theorem verifySmall4C1144 : verifyTrie 4 95500000 [1,1,4,4] treeSmall4C1144=true := checkSmall4C1144
#print axioms verifySmall4C1144
end Pancake
