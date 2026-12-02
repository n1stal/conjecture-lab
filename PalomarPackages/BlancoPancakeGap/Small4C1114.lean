module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1114 : WordTrie := (node nil (node nil (node nil (node nil nil nil nil (leaf 1000)) nil nil (node nil (leaf 506) nil nil nil)) nil nil (node nil (node nil (leaf 595) nil nil nil) nil nil nil)) nil nil (node nil (node nil (node nil (leaf 711) nil nil nil) nil nil nil) nil nil nil))
theorem checkSmall4C1114 : checkRest 4 95500000 treeSmall4C1114 4 [1,1,1,4] []=true := by decide +kernel
theorem verifySmall4C1114 : verifyTrie 4 95500000 [1,1,1,4] treeSmall4C1114=true := checkSmall4C1114
#print axioms verifySmall4C1114
end Pancake
