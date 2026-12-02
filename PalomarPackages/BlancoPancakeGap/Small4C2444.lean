module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C2444 : WordTrie := (node nil nil (node nil nil nil nil (node nil nil nil nil (node nil nil nil nil (leaf 979)))) nil (node nil nil (node nil nil nil nil (node nil nil nil nil (leaf 623))) nil (node nil nil (node nil nil nil nil (leaf 1000)) nil (node nil nil (leaf 834) nil nil))))
theorem checkSmall4C2444 : checkRest 4 95500000 treeSmall4C2444 4 [2,4,4,4] []=true := by decide +kernel
theorem verifySmall4C2444 : verifyTrie 4 95500000 [2,4,4,4] treeSmall4C2444=true := checkSmall4C2444
#print axioms verifySmall4C2444
end Pancake
