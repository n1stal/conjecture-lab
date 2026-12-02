module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C2333 : WordTrie := (node nil nil (node nil nil nil (node nil nil nil (node nil nil nil (leaf 853) nil) nil) nil) (node nil nil (node nil nil nil (node nil nil nil (leaf 1000) nil) nil) (node nil nil (node nil nil nil (leaf 644) nil) (node nil nil (leaf 212) nil nil) nil) nil) nil)
theorem checkSmall4C2333 : checkRest 4 95500000 treeSmall4C2333 4 [2,3,3,3] []=true := by decide +kernel
theorem verifySmall4C2333 : verifyTrie 4 95500000 [2,3,3,3] treeSmall4C2333=true := checkSmall4C2333
#print axioms verifySmall4C2333
end Pancake
