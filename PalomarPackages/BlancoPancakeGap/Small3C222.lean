module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C222 : WordTrie := (node nil nil (node nil nil (node nil nil (leaf 1000) nil nil) nil nil) nil nil)
theorem checkSmall3C222 : checkRest 3 95500000 treeSmall3C222 3 [2,2,2] []=true := by decide +kernel
theorem verifySmall3C222 : verifyTrie 3 95500000 [2,2,2] treeSmall3C222=true := checkSmall3C222
#print axioms verifySmall3C222
end Pancake
