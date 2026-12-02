module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1222 : WordTrie := (node nil (node nil nil (node nil nil (node nil nil (leaf 698) nil nil) nil nil) nil nil) (node nil (node nil nil (node nil nil (leaf 1000) nil nil) nil nil) (node nil (node nil nil (leaf 794) nil nil) (node nil (leaf 355) nil nil nil) nil nil) nil nil) nil nil)
theorem checkSmall4C1222 : checkRest 4 95500000 treeSmall4C1222 4 [1,2,2,2] []=true := by decide +kernel
theorem verifySmall4C1222 : verifyTrie 4 95500000 [1,2,2,2] treeSmall4C1222=true := checkSmall4C1222
#print axioms verifySmall4C1222
end Pancake
