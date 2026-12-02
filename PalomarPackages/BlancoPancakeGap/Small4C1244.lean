module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1244 : WordTrie := (node nil (node nil nil (node nil nil nil nil (node nil nil nil nil (leaf 778))) nil (node nil nil (node nil nil nil nil (leaf 791)) nil (node nil nil (leaf 340) nil nil))) (node nil (node nil nil nil nil (node nil nil nil nil (leaf 1000))) nil nil (node nil (node nil nil nil nil (leaf 621)) nil nil (node nil (leaf 770) nil nil nil))) nil (node nil (node nil nil (node nil nil nil nil (leaf 901)) nil (node nil nil (leaf 321) nil nil)) (node nil (node nil nil nil nil (leaf 559)) nil nil (node nil (leaf 498) nil nil nil)) nil (node nil (node nil nil (leaf 357) nil nil) (node nil (leaf 872) nil nil nil) nil nil)))
theorem checkSmall4C1244 : checkRest 4 95500000 treeSmall4C1244 4 [1,2,4,4] []=true := by decide +kernel
theorem verifySmall4C1244 : verifyTrie 4 95500000 [1,2,4,4] treeSmall4C1244=true := checkSmall4C1244
#print axioms verifySmall4C1244
end Pancake
