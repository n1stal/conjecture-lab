module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C3344 : WordTrie := (node nil nil nil (node nil nil nil (node nil nil nil nil (node nil nil nil nil (leaf 583))) (node nil nil nil (node nil nil nil nil (leaf 1000)) (node nil nil nil (leaf 184) nil))) (node nil nil nil (node nil nil nil (node nil nil nil nil (leaf 745)) (node nil nil nil (leaf 245) nil)) (node nil nil nil (node nil nil nil (leaf 173) nil) nil)))
theorem checkSmall4C3344 : checkRest 4 95500000 treeSmall4C3344 4 [3,3,4,4] []=true := by decide +kernel
theorem verifySmall4C3344 : verifyTrie 4 95500000 [3,3,4,4] treeSmall4C3344=true := checkSmall4C3344
#print axioms verifySmall4C3344
end Pancake
