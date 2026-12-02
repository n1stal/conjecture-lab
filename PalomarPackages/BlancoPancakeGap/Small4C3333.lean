module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C3333 : WordTrie := (node nil nil nil (node nil nil nil (node nil nil nil (node nil nil nil (leaf 1000) nil) nil) nil) nil)
theorem checkSmall4C3333 : checkRest 4 95500000 treeSmall4C3333 4 [3,3,3,3] []=true := by decide +kernel
theorem verifySmall4C3333 : verifyTrie 4 95500000 [3,3,3,3] treeSmall4C3333=true := checkSmall4C3333
#print axioms verifySmall4C3333
end Pancake
