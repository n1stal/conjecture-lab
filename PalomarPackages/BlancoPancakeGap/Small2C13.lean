module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall2C13 : WordTrie := (node nil (node nil nil nil (leaf 477) nil) nil (node nil (leaf 1000) nil nil nil) nil)
theorem checkSmall2C13 : checkRest 2 95500000 treeSmall2C13 2 [1,3] []=true := by decide +kernel
theorem verifySmall2C13 : verifyTrie 2 95500000 [1,3] treeSmall2C13=true := checkSmall2C13
#print axioms verifySmall2C13
end Pancake
