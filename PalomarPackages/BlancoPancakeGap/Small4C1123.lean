module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1123 : WordTrie := (node nil (node nil (node nil nil (node nil nil nil (leaf 495) nil) (node nil nil (leaf 1000) nil nil) nil) (node nil (node nil nil nil (leaf 329) nil) nil (node nil (leaf 294) nil nil nil) nil) (node nil (node nil nil (leaf 394) nil nil) (node nil (leaf 244) nil nil nil) nil nil) nil) (node nil (node nil (node nil nil nil (leaf 597) nil) nil (node nil (leaf 338) nil nil nil) nil) nil (node nil (node nil (leaf 862) nil nil nil) nil nil nil) nil) (node nil (node nil (node nil nil (leaf 860) nil nil) (node nil (leaf 239) nil nil nil) nil nil) (node nil (node nil (leaf 725) nil nil nil) nil nil nil) nil nil) nil)
theorem checkSmall4C1123 : checkRest 4 95500000 treeSmall4C1123 4 [1,1,2,3] []=true := by decide +kernel
theorem verifySmall4C1123 : verifyTrie 4 95500000 [1,1,2,3] treeSmall4C1123=true := checkSmall4C1123
#print axioms verifySmall4C1123
end Pancake
