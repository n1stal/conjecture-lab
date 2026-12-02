module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def subSmall5C2223322 : WordTrie := (node nil nil (node nil nil nil (node nil nil nil (leaf 174) nil) nil) (node nil nil (node nil nil nil (leaf 363) nil) (node nil nil (leaf 574) nil nil) nil) nil)
def subSmall5C2223323 : WordTrie := (node nil nil (node nil nil (node nil nil nil (leaf 446) nil) (node nil nil (leaf 1000) nil nil) nil) (node nil nil (node nil nil (leaf 732) nil nil) nil nil) nil)
def subSmall5C2223332 : WordTrie := (node nil nil (node nil nil (node nil nil nil (leaf 324) nil) (node nil nil (leaf 809) nil nil) nil) (node nil nil (node nil nil (leaf 828) nil nil) nil nil) nil)
def treeSmall5C22233 : WordTrie := (node nil nil (node nil nil subSmall5C2223322 subSmall5C2223323 nil) (node nil nil subSmall5C2223332 (node nil nil (node nil nil (node nil nil (leaf 444) nil nil) nil nil) nil nil) nil) nil)
theorem checkSmall5C22233 : checkRest 5 93000000 treeSmall5C22233 5 [2,2,2,3,3] []=true := by decide +kernel
theorem verifySmall5C22233 : verifyTrie 5 93000000 [2,2,2,3,3] treeSmall5C22233=true := checkSmall5C22233
#print axioms verifySmall5C22233
end Pancake
