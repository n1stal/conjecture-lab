module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall2C44 : WordTrie := (node nil nil nil nil (node nil nil nil nil (leaf 1000)))
theorem checkSmall2C44 : checkRest 2 69098600 treeSmall2C44 2 [4,4] []=true := by decide +kernel
theorem verifySmall2C44 : verifyTrie 2 69098600 [4,4] treeSmall2C44=true := checkSmall2C44
#print axioms verifySmall2C44
end Pancake
