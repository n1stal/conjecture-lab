module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall2C11 : WordTrie := (node nil (node nil (leaf 1000) nil nil nil) nil nil nil)
theorem checkSmall2C11 : checkRest 2 69098600 treeSmall2C11 2 [1,1] []=true := by decide +kernel
theorem verifySmall2C11 : verifyTrie 2 69098600 [1,1] treeSmall2C11=true := checkSmall2C11
#print axioms verifySmall2C11
end Pancake
