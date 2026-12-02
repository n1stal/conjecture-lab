module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1111 : WordTrie := (node nil (node nil (node nil (node nil (leaf 1000) nil nil nil) nil nil nil) nil nil nil) nil nil nil)
theorem checkSmall4C1111 : checkRest 4 95500000 treeSmall4C1111 4 [1,1,1,1] []=true := by decide +kernel
theorem verifySmall4C1111 : verifyTrie 4 95500000 [1,1,1,1] treeSmall4C1111=true := checkSmall4C1111
#print axioms verifySmall4C1111
end Pancake
