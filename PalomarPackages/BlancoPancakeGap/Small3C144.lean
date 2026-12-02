module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall3C144 : WordTrie := (node nil (node nil nil nil nil (node nil nil nil nil (leaf 952))) nil nil (node nil (node nil nil nil nil (leaf 1000)) nil nil (node nil (leaf 651) nil nil nil)))
theorem checkSmall3C144 : checkRest 3 95500000 treeSmall3C144 3 [1,4,4] []=true := by decide +kernel
theorem verifySmall3C144 : verifyTrie 3 95500000 [1,4,4] treeSmall3C144=true := checkSmall3C144
#print axioms verifySmall3C144
end Pancake
