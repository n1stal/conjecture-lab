module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1134 : WordTrie := (node nil (node nil (node nil nil nil (node nil nil nil nil (leaf 872)) (node nil nil nil (leaf 357) nil)) nil (node nil (node nil nil nil nil (leaf 498)) nil nil (node nil (leaf 559) nil nil nil)) (node nil (node nil nil nil (leaf 321) nil) nil (node nil (leaf 901) nil nil nil) nil)) nil (node nil (node nil (node nil nil nil nil (leaf 770)) nil nil (node nil (leaf 621) nil nil nil)) nil nil (node nil (node nil (leaf 1000) nil nil nil) nil nil nil)) (node nil (node nil (node nil nil nil (leaf 340) nil) nil (node nil (leaf 791) nil nil nil) nil) nil (node nil (node nil (leaf 778) nil nil nil) nil nil nil) nil))
theorem checkSmall4C1134 : checkRest 4 95500000 treeSmall4C1134 4 [1,1,3,4] []=true := by decide +kernel
theorem verifySmall4C1134 : verifyTrie 4 95500000 [1,1,3,4] treeSmall4C1134=true := checkSmall4C1134
#print axioms verifySmall4C1134
end Pancake
