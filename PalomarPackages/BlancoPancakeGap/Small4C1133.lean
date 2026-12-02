module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def treeSmall4C1133 : WordTrie := (node nil (node nil (node nil nil nil (node nil nil nil (leaf 970) nil) nil) nil (node nil (node nil nil nil (leaf 483) nil) nil (node nil (leaf 443) nil nil nil) nil) nil) nil (node nil (node nil (node nil nil nil (leaf 1000) nil) nil (node nil (leaf 471) nil nil nil) nil) nil (node nil (node nil (leaf 706) nil nil nil) nil nil nil) nil) nil)
theorem checkSmall4C1133 : checkRest 4 95500000 treeSmall4C1133 4 [1,1,3,3] []=true := by decide +kernel
theorem verifySmall4C1133 : verifyTrie 4 95500000 [1,1,3,3] treeSmall4C1133=true := checkSmall4C1133
#print axioms verifySmall4C1133
end Pancake
