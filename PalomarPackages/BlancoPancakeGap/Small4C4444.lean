module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C4444 : WordTrie := (node nil nil nil nil (node nil nil nil nil (node nil nil nil nil (node nil nil nil nil (leaf 1000)))))
theorem checkSmall4C4444 : checkRest 4 95500000 treeSmall4C4444 4 [4,4,4,4] []=true := by decide +kernel
theorem verifySmall4C4444 : verifyTrie 4 95500000 [4,4,4,4] treeSmall4C4444=true := checkSmall4C4444
#print axioms verifySmall4C4444
end Pancake
