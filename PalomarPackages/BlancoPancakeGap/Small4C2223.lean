module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C2223 : WordTrie := (node nil nil (node nil nil (node nil nil (node nil nil nil (leaf 212) nil) (node nil nil (leaf 644) nil nil) nil) (node nil nil (node nil nil (leaf 1000) nil nil) nil nil) nil) (node nil nil (node nil nil (node nil nil (leaf 853) nil nil) nil nil) nil nil) nil)
theorem checkSmall4C2223 : checkRest 4 95500000 treeSmall4C2223 4 [2,2,2,3] []=true := by decide +kernel
theorem verifySmall4C2223 : verifyTrie 4 95500000 [2,2,2,3] treeSmall4C2223=true := checkSmall4C2223
#print axioms verifySmall4C2223
end Pancake
