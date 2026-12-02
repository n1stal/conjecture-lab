module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C2344 : WordTrie := (node nil nil (node nil nil nil (node nil nil nil nil (node nil nil nil nil (leaf 725))) (node nil nil nil (node nil nil nil nil (leaf 239)) (node nil nil nil (leaf 860) nil))) (node nil nil (node nil nil nil nil (node nil nil nil nil (leaf 862))) nil (node nil nil (node nil nil nil nil (leaf 338)) nil (node nil nil (leaf 597) nil nil))) (node nil nil (node nil nil nil (node nil nil nil nil (leaf 244)) (node nil nil nil (leaf 394) nil)) (node nil nil (node nil nil nil nil (leaf 294)) nil (node nil nil (leaf 329) nil nil)) (node nil nil (node nil nil nil (leaf 1000) nil) (node nil nil (leaf 495) nil nil) nil)))
theorem checkSmall4C2344 : checkRest 4 95500000 treeSmall4C2344 4 [2,3,4,4] []=true := by decide +kernel
theorem verifySmall4C2344 : verifyTrie 4 95500000 [2,3,4,4] treeSmall4C2344=true := checkSmall4C2344
#print axioms verifySmall4C2344
end Pancake
