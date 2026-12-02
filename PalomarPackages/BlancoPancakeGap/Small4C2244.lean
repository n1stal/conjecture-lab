module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C2244 : WordTrie := (node nil nil (node nil nil (node nil nil nil nil (node nil nil nil nil (leaf 706))) nil (node nil nil (node nil nil nil nil (leaf 471)) nil (node nil nil (leaf 1000) nil nil))) nil (node nil nil (node nil nil (node nil nil nil nil (leaf 443)) nil (node nil nil (leaf 483) nil nil)) nil (node nil nil (node nil nil (leaf 970) nil nil) nil nil)))
theorem checkSmall4C2244 : checkRest 4 95500000 treeSmall4C2244 4 [2,2,4,4] []=true := by decide +kernel
theorem verifySmall4C2244 : verifyTrie 4 95500000 [2,2,4,4] treeSmall4C2244=true := checkSmall4C2244
#print axioms verifySmall4C2244
end Pancake
