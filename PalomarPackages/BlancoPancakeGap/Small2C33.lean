module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall2C33 : WordTrie := (node nil nil nil (node nil nil nil (leaf 1000) nil) nil)
theorem checkSmall2C33 : checkRest 2 69098600 treeSmall2C33 2 [3,3] []=true := by decide +kernel
theorem verifySmall2C33 : verifyTrie 2 69098600 [3,3] treeSmall2C33=true := checkSmall2C33
#print axioms verifySmall2C33
end Pancake
