module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1112 : WordTrie := (node nil (node nil (node nil (node nil nil (leaf 1000) nil nil) (node nil (leaf 487) nil nil nil) nil nil) (node nil (node nil (leaf 540) nil nil nil) nil nil nil) nil nil) (node nil (node nil (node nil (leaf 820) nil nil nil) nil nil nil) nil nil nil) nil nil)
theorem checkSmall4C1112 : checkRest 4 95500000 treeSmall4C1112 4 [1,1,1,2] []=true := by decide +kernel
theorem verifySmall4C1112 : verifyTrie 4 95500000 [1,1,1,2] treeSmall4C1112=true := checkSmall4C1112
#print axioms verifySmall4C1112
end Pancake
