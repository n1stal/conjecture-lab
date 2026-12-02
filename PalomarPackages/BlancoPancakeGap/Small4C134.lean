module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C134 : WordTrie := (node (node nil (node nil nil nil (node nil nil nil nil (leaf 280)) (node nil nil nil (leaf 921) nil)) nil (node nil (node nil nil nil nil (leaf 618)) nil nil (node nil (leaf 1000) nil nil nil)) (node nil (node nil nil nil (leaf 837) nil) nil (node nil (leaf 459) nil nil nil) nil)) (node (node nil nil nil (node nil nil nil nil (leaf 288)) (node nil nil nil (leaf 404) nil)) nil nil (node (node nil nil nil nil (leaf 225)) nil nil nil (node (leaf 369) nil nil nil nil)) (node (node nil nil nil (leaf 964) nil) nil nil (node (leaf 865) nil nil nil nil) nil)) nil (node (node nil (node nil nil nil nil (leaf 638)) nil nil (node nil (leaf 916) nil nil nil)) (node (node nil nil nil nil (leaf 197)) nil nil nil (node (leaf 660) nil nil nil nil)) nil nil (node (node nil (leaf 555) nil nil nil) (node (leaf 872) nil nil nil nil) nil nil nil)) (node (node nil (node nil nil nil (leaf 317) nil) nil (node nil (leaf 410) nil nil nil) nil) (node (node nil nil nil (leaf 925) nil) nil nil (node (leaf 731) nil nil nil nil) nil) nil (node (node nil (leaf 574) nil nil nil) (node (leaf 474) nil nil nil nil) nil nil nil) nil))
theorem checkSmall4C134P0 : checkRest 4 95500000 treeSmall4C134 3 [1,3,4] [0]=true := by decide +kernel
theorem checkSmall4C134P1 : checkRest 4 95500000 treeSmall4C134 3 [0,3,4] [1]=true := by decide +kernel
theorem checkSmall4C134P3 : checkRest 4 95500000 treeSmall4C134 3 [0,1,4] [3]=true := by decide +kernel
theorem checkSmall4C134P4 : checkRest 4 95500000 treeSmall4C134 3 [0,1,3] [4]=true := by decide +kernel
theorem checkSmall4C134 : checkRest 4 95500000 treeSmall4C134 4 [0,1,3,4] []=true := by
  change (checkRest 4 95500000 treeSmall4C134 3 [1,3,4] [0] && checkRest 4 95500000 treeSmall4C134 3 [0,3,4] [1] && checkRest 4 95500000 treeSmall4C134 3 [0,1,4] [3] && checkRest 4 95500000 treeSmall4C134 3 [0,1,3] [4] && true) = true
  rw [checkSmall4C134P0,checkSmall4C134P1,checkSmall4C134P3,checkSmall4C134P4]
  rfl
theorem verifySmall4C134 : verifyTrie 4 95500000 [0,1,3,4] treeSmall4C134=true := checkSmall4C134
#print axioms verifySmall4C134
end Pancake
