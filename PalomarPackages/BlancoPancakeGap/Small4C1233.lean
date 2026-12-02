module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1233 : WordTrie := (node nil (node nil nil (node nil nil nil (node nil nil nil (leaf 117) nil) nil) (node nil nil (node nil nil nil (leaf 161) nil) (node nil nil (leaf 177) nil nil) nil) nil) (node nil (node nil nil nil (node nil nil nil (leaf 88) nil) nil) nil (node nil (node nil nil nil (leaf 97) nil) nil (node nil (leaf 858) nil nil nil) nil) nil) (node nil (node nil nil (node nil nil nil (leaf 61) nil) (node nil nil (leaf 93) nil nil) nil) (node nil (node nil nil nil (leaf 89) nil) nil (node nil (leaf 1000) nil nil nil) nil) (node nil (node nil nil (leaf 121) nil nil) (node nil (leaf 519) nil nil nil) nil nil) nil) nil)
theorem checkSmall4C1233 : checkRest 4 95500000 treeSmall4C1233 4 [1,2,3,3] []=true := by decide +kernel
theorem verifySmall4C1233 : verifyTrie 4 95500000 [1,2,3,3] treeSmall4C1233=true := checkSmall4C1233
#print axioms verifySmall4C1233
end Pancake
