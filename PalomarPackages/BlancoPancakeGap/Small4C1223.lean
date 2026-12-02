module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1223 : WordTrie := (node nil (node nil nil (node nil nil (node nil nil nil (leaf 787) nil) (node nil nil (leaf 493) nil nil) nil) (node nil nil (node nil nil (leaf 244) nil nil) nil nil) nil) (node nil (node nil nil (node nil nil nil (leaf 1000) nil) (node nil nil (leaf 409) nil nil) nil) (node nil (node nil nil nil (leaf 550) nil) nil (node nil (leaf 506) nil nil nil) nil) (node nil (node nil nil (leaf 493) nil nil) (node nil (leaf 967) nil nil nil) nil nil) nil) (node nil (node nil nil (node nil nil (leaf 297) nil nil) nil nil) (node nil (node nil nil (leaf 668) nil nil) (node nil (leaf 925) nil nil nil) nil nil) nil nil) nil)
theorem checkSmall4C1223 : checkRest 4 95500000 treeSmall4C1223 4 [1,2,2,3] []=true := by decide +kernel
theorem verifySmall4C1223 : verifyTrie 4 95500000 [1,2,2,3] treeSmall4C1223=true := checkSmall4C1223
#print axioms verifySmall4C1223
end Pancake
