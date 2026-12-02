module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1344 : WordTrie := (node nil (node nil nil nil (node nil nil nil nil (node nil nil nil nil (leaf 470))) (node nil nil nil (node nil nil nil nil (leaf 890)) (node nil nil nil (leaf 493) nil))) nil (node nil (node nil nil nil nil (node nil nil nil nil (leaf 633))) nil nil (node nil (node nil nil nil nil (leaf 1000)) nil nil (node nil (leaf 506) nil nil nil))) (node nil (node nil nil nil (node nil nil nil nil (leaf 862)) (node nil nil nil (leaf 631) nil)) nil (node nil (node nil nil nil nil (leaf 795)) nil nil (node nil (leaf 547) nil nil nil)) (node nil (node nil nil nil (leaf 425) nil) nil (node nil (leaf 343) nil nil nil) nil)))
theorem checkSmall4C1344 : checkRest 4 95500000 treeSmall4C1344 4 [1,3,4,4] []=true := by decide +kernel
theorem verifySmall4C1344 : verifyTrie 4 95500000 [1,3,4,4] treeSmall4C1344=true := checkSmall4C1344
#print axioms verifySmall4C1344
end Pancake
