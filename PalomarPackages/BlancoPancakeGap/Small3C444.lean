module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C444 : WordTrie := (node nil nil nil nil (node nil nil nil nil (node nil nil nil nil (leaf 1000))))
theorem checkSmall3C444 : checkRest 3 95500000 treeSmall3C444 3 [4,4,4] []=true := by decide +kernel
theorem verifySmall3C444 : verifyTrie 3 95500000 [4,4,4] treeSmall3C444=true := checkSmall3C444
#print axioms verifySmall3C444
end Pancake
