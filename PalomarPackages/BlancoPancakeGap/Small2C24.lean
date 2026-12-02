module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall2C24 : WordTrie := (node nil nil (node nil nil nil nil (leaf 1000)) nil (node nil nil (leaf 477) nil nil))
theorem checkSmall2C24 : checkRest 2 95500000 treeSmall2C24 2 [2,4] []=true := by decide +kernel
theorem verifySmall2C24 : verifyTrie 2 95500000 [2,4] treeSmall2C24=true := checkSmall2C24
#print axioms verifySmall2C24
end Pancake
