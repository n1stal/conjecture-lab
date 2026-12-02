module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1333 : WordTrie := (node nil (node nil nil nil (node nil nil nil (node nil nil nil (leaf 634) nil) nil) nil) nil (node nil (node nil nil nil (node nil nil nil (leaf 1000) nil) nil) nil (node nil (node nil nil nil (leaf 930) nil) nil (node nil (leaf 481) nil nil nil) nil) nil) nil)
theorem checkSmall4C1333 : checkRest 4 95500000 treeSmall4C1333 4 [1,3,3,3] []=true := by decide +kernel
theorem verifySmall4C1333 : verifyTrie 4 95500000 [1,3,3,3] treeSmall4C1333=true := checkSmall4C1333
#print axioms verifySmall4C1333
end Pancake
