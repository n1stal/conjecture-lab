module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1444 : WordTrie := (node nil (node nil nil nil nil (node nil nil nil nil (node nil nil nil nil (leaf 711)))) nil nil (node nil (node nil nil nil nil (node nil nil nil nil (leaf 595))) nil nil (node nil (node nil nil nil nil (leaf 506)) nil nil (node nil (leaf 1000) nil nil nil))))
theorem checkSmall4C1444 : checkRest 4 95500000 treeSmall4C1444 4 [1,4,4,4] []=true := by decide +kernel
theorem verifySmall4C1444 : verifyTrie 4 95500000 [1,4,4,4] treeSmall4C1444=true := checkSmall4C1444
#print axioms verifySmall4C1444
end Pancake
