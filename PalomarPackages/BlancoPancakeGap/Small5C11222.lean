module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def subSmall5C1122212 : WordTrie := (node nil (node nil nil (node nil nil (leaf 355) nil nil) nil nil) (node nil (node nil nil (leaf 570) nil nil) (node nil (leaf 784) nil nil nil) nil nil) nil nil)
def subSmall5C1122221 : WordTrie := (node nil (node nil nil (node nil nil (leaf 262) nil nil) nil nil) (node nil (node nil nil (leaf 623) nil nil) (node nil (leaf 1000) nil nil nil) nil nil) nil nil)
def subSmall5C1122222 : WordTrie := (node nil (node nil (node nil nil (leaf 350) nil nil) (node nil (leaf 778) nil nil nil) nil nil) (node nil (node nil (leaf 380) nil nil nil) nil nil nil) nil nil)
def treeSmall5C11222 : WordTrie := (node nil (node nil (node nil nil (node nil nil (node nil nil (leaf 206) nil nil) nil nil) nil nil) subSmall5C1122212 nil nil) (node nil subSmall5C1122221 subSmall5C1122222 nil nil) nil nil)
theorem checkSmall5C11222 : checkRest 5 93000000 treeSmall5C11222 5 [1,1,2,2,2] []=true := by decide +kernel
theorem verifySmall5C11222 : verifyTrie 5 93000000 [1,1,2,2,2] treeSmall5C11222=true := checkSmall5C11222
#print axioms verifySmall5C11222
end Pancake
