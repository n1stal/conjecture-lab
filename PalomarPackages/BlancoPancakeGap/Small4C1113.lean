module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1113 : WordTrie := (node nil (node nil (node nil (node nil nil nil (leaf 834) nil) nil (node nil (leaf 1000) nil nil nil) nil) nil (node nil (node nil (leaf 623) nil nil nil) nil nil nil) nil) nil (node nil (node nil (node nil (leaf 979) nil nil nil) nil nil nil) nil nil nil) nil)
theorem checkSmall4C1113 : checkRest 4 95500000 treeSmall4C1113 4 [1,1,1,3] []=true := by decide +kernel
theorem verifySmall4C1113 : verifyTrie 4 95500000 [1,1,1,3] treeSmall4C1113=true := checkSmall4C1113
#print axioms verifySmall4C1113
end Pancake
