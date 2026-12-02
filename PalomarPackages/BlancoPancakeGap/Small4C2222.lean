module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C2222 : WordTrie := (node nil nil (node nil nil (node nil nil (node nil nil (leaf 1000) nil nil) nil nil) nil nil) nil nil)
theorem checkSmall4C2222 : checkRest 4 95500000 treeSmall4C2222 4 [2,2,2,2] []=true := by decide +kernel
theorem verifySmall4C2222 : verifyTrie 4 95500000 [2,2,2,2] treeSmall4C2222=true := checkSmall4C2222
#print axioms verifySmall4C2222
end Pancake
