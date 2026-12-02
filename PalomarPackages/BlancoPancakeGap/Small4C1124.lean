module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1124 : WordTrie := (node nil (node nil (node nil nil (node nil nil nil nil (leaf 343)) nil (node nil nil (leaf 425) nil nil)) (node nil (node nil nil nil nil (leaf 547)) nil nil (node nil (leaf 795) nil nil nil)) nil (node nil (node nil nil (leaf 631) nil nil) (node nil (leaf 862) nil nil nil) nil nil)) (node nil (node nil (node nil nil nil nil (leaf 506)) nil nil (node nil (leaf 1000) nil nil nil)) nil nil (node nil (node nil (leaf 633) nil nil nil) nil nil nil)) nil (node nil (node nil (node nil nil (leaf 493) nil nil) (node nil (leaf 890) nil nil nil) nil nil) (node nil (node nil (leaf 470) nil nil nil) nil nil nil) nil nil))
theorem checkSmall4C1124 : checkRest 4 95500000 treeSmall4C1124 4 [1,1,2,4] []=true := by decide +kernel
theorem verifySmall4C1124 : verifyTrie 4 95500000 [1,1,2,4] treeSmall4C1124=true := checkSmall4C1124
#print axioms verifySmall4C1124
end Pancake
