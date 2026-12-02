module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall2C22 : WordTrie := (node nil nil (node nil nil (leaf 1000) nil nil) nil nil)
theorem checkSmall2C22 : checkRest 2 69098600 treeSmall2C22 2 [2,2] []=true := by decide +kernel
theorem verifySmall2C22 : verifyTrie 2 69098600 [2,2] treeSmall2C22=true := checkSmall2C22
#print axioms verifySmall2C22
end Pancake
