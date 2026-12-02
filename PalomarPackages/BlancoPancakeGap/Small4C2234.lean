module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C2234 : WordTrie := (node nil nil (node nil nil (node nil nil nil (node nil nil nil nil (leaf 519)) (node nil nil nil (leaf 121) nil)) (node nil nil (node nil nil nil nil (leaf 1000)) nil (node nil nil (leaf 89) nil nil)) (node nil nil (node nil nil nil (leaf 93) nil) (node nil nil (leaf 61) nil nil) nil)) (node nil nil (node nil nil (node nil nil nil nil (leaf 858)) nil (node nil nil (leaf 97) nil nil)) nil (node nil nil (node nil nil (leaf 88) nil nil) nil nil)) (node nil nil (node nil nil (node nil nil nil (leaf 177) nil) (node nil nil (leaf 161) nil nil) nil) (node nil nil (node nil nil (leaf 117) nil nil) nil nil) nil))
theorem checkSmall4C2234 : checkRest 4 95500000 treeSmall4C2234 4 [2,2,3,4] []=true := by decide +kernel
theorem verifySmall4C2234 : verifyTrie 4 95500000 [2,2,3,4] treeSmall4C2234=true := checkSmall4C2234
#print axioms verifySmall4C2234
end Pancake
