module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C3334 : WordTrie := (node nil nil nil (node nil nil nil (node nil nil nil (node nil nil nil nil (leaf 355)) (node nil nil nil (leaf 794) nil)) (node nil nil nil (node nil nil nil (leaf 1000) nil) nil)) (node nil nil nil (node nil nil nil (node nil nil nil (leaf 698) nil) nil) nil))
theorem checkSmall4C3334 : checkRest 4 95500000 treeSmall4C3334 4 [3,3,3,4] []=true := by decide +kernel
theorem verifySmall4C3334 : verifyTrie 4 95500000 [3,3,3,4] treeSmall4C3334=true := checkSmall4C3334
#print axioms verifySmall4C3334
end Pancake
