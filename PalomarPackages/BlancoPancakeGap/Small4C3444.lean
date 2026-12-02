module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C3444 : WordTrie := (node nil nil nil (node nil nil nil nil (node nil nil nil nil (node nil nil nil nil (leaf 820)))) (node nil nil nil (node nil nil nil nil (node nil nil nil nil (leaf 540))) (node nil nil nil (node nil nil nil nil (leaf 487)) (node nil nil nil (leaf 1000) nil))))
theorem checkSmall4C3444 : checkRest 4 95500000 treeSmall4C3444 4 [3,4,4,4] []=true := by decide +kernel
theorem verifySmall4C3444 : verifyTrie 4 95500000 [3,4,4,4] treeSmall4C3444=true := checkSmall4C3444
#print axioms verifySmall4C3444
end Pancake
