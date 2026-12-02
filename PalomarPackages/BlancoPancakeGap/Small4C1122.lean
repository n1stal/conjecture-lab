module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1122 : WordTrie := (node nil (node nil (node nil nil (node nil nil (leaf 173) nil nil) nil nil) (node nil (node nil nil (leaf 245) nil nil) (node nil (leaf 745) nil nil nil) nil nil) nil nil) (node nil (node nil (node nil nil (leaf 184) nil nil) (node nil (leaf 1000) nil nil nil) nil nil) (node nil (node nil (leaf 583) nil nil nil) nil nil nil) nil nil) nil nil)
theorem checkSmall4C1122 : checkRest 4 95500000 treeSmall4C1122 4 [1,1,2,2] []=true := by decide +kernel
theorem verifySmall4C1122 : verifyTrie 4 95500000 [1,1,2,2] treeSmall4C1122=true := checkSmall4C1122
#print axioms verifySmall4C1122
end Pancake
