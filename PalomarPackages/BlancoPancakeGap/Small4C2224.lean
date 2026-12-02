module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C2224 : WordTrie := (node nil nil (node nil nil (node nil nil (node nil nil nil nil (leaf 481)) nil (node nil nil (leaf 930) nil nil)) nil (node nil nil (node nil nil (leaf 1000) nil nil) nil nil)) nil (node nil nil (node nil nil (node nil nil (leaf 634) nil nil) nil nil) nil nil))
theorem checkSmall4C2224 : checkRest 4 95500000 treeSmall4C2224 4 [2,2,2,4] []=true := by decide +kernel
theorem verifySmall4C2224 : verifyTrie 4 95500000 [2,2,2,4] treeSmall4C2224=true := checkSmall4C2224
#print axioms verifySmall4C2224
end Pancake
