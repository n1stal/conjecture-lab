module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1334 : WordTrie := (node nil (node nil nil nil (node nil nil nil (node nil nil nil nil (leaf 194)) (node nil nil nil (leaf 284) nil)) (node nil nil nil (node nil nil nil (leaf 360) nil) nil)) nil (node nil (node nil nil nil (node nil nil nil nil (leaf 171)) (node nil nil nil (leaf 267) nil)) nil (node nil (node nil nil nil nil (leaf 186)) nil nil (node nil (leaf 597) nil nil nil)) (node nil (node nil nil nil (leaf 360) nil) nil (node nil (leaf 1000) nil nil nil) nil)) (node nil (node nil nil nil (node nil nil nil (leaf 296) nil) nil) nil (node nil (node nil nil nil (leaf 268) nil) nil (node nil (leaf 685) nil nil nil) nil) nil))
theorem checkSmall4C1334 : checkRest 4 95500000 treeSmall4C1334 4 [1,3,3,4] []=true := by decide +kernel
theorem verifySmall4C1334 : verifyTrie 4 95500000 [1,3,3,4] treeSmall4C1334=true := checkSmall4C1334
#print axioms verifySmall4C1334
end Pancake
