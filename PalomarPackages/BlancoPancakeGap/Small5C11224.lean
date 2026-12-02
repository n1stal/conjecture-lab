module

public import WordTrie

@[expose] public section
namespace Pancake
open WordTrie
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def subSmall5C1122411 : WordTrie := (node nil nil (node nil nil (node nil nil nil nil (leaf 159)) nil (node nil nil (leaf 284) nil nil)) nil (node nil nil (node nil nil (leaf 357) nil nil) nil nil))
def subSmall5C1122412 : WordTrie := (node nil (node nil nil (node nil nil nil nil (leaf 236)) nil (node nil nil (leaf 517) nil nil)) (node nil (node nil nil nil nil (leaf 512)) nil nil (node nil (leaf 477) nil nil nil)) nil (node nil (node nil nil (leaf 703) nil nil) (node nil (leaf 311) nil nil nil) nil nil))
def subSmall5C1122414 : WordTrie := (node nil (node nil nil (node nil nil (leaf 609) nil nil) nil nil) (node nil (node nil nil (leaf 803) nil nil) (node nil (leaf 411) nil nil nil) nil nil) nil nil)
def subSmall5C1122421 : WordTrie := (node nil (node nil nil (node nil nil nil nil (leaf 252)) nil (node nil nil (leaf 535) nil nil)) (node nil (node nil nil nil nil (leaf 766)) nil nil (node nil (leaf 722) nil nil nil)) nil (node nil (node nil nil (leaf 1000) nil nil) (node nil (leaf 526) nil nil nil) nil nil))
def subSmall5C1122422 : WordTrie := (node nil (node nil (node nil nil nil nil (leaf 427)) nil nil (node nil (leaf 502) nil nil nil)) nil nil (node nil (node nil (leaf 257) nil nil nil) nil nil nil))
def subSmall5C1122424 : WordTrie := (node nil (node nil (node nil nil (leaf 577) nil nil) (node nil (leaf 396) nil nil nil) nil nil) (node nil (node nil (leaf 223) nil nil nil) nil nil nil) nil nil)
def subSmall5C1122441 : WordTrie := (node nil (node nil nil (node nil nil (leaf 485) nil nil) nil nil) (node nil (node nil nil (leaf 859) nil nil) (node nil (leaf 462) nil nil nil) nil nil) nil nil)
def subSmall5C1122442 : WordTrie := (node nil (node nil (node nil nil (leaf 377) nil nil) (node nil (leaf 256) nil nil nil) nil nil) (node nil (node nil (leaf 179) nil nil nil) nil nil nil) nil nil)
def treeSmall5C11224 : WordTrie := (node nil (node nil subSmall5C1122411 subSmall5C1122412 nil subSmall5C1122414) (node nil subSmall5C1122421 subSmall5C1122422 nil subSmall5C1122424) nil (node nil subSmall5C1122441 subSmall5C1122442 nil nil))
theorem checkSmall5C11224P1 : checkRest 5 93000000 treeSmall5C11224 4 [1,2,2,4] [1]=true := by decide +kernel
theorem checkSmall5C11224P2 : checkRest 5 93000000 treeSmall5C11224 4 [1,1,2,4] [2]=true := by decide +kernel
theorem checkSmall5C11224P4 : checkRest 5 93000000 treeSmall5C11224 4 [1,1,2,2] [4]=true := by decide +kernel
theorem checkSmall5C11224 : checkRest 5 93000000 treeSmall5C11224 5 [1,1,2,2,4] []=true := by
  change (checkRest 5 93000000 treeSmall5C11224 4 [1,2,2,4] [1] && checkRest 5 93000000 treeSmall5C11224 4 [1,1,2,4] [2] && checkRest 5 93000000 treeSmall5C11224 4 [1,1,2,2] [4] && true) = true
  rw [checkSmall5C11224P1,checkSmall5C11224P2,checkSmall5C11224P4]
  rfl
theorem verifySmall5C11224 : verifyTrie 5 93000000 [1,1,2,2,4] treeSmall5C11224=true := checkSmall5C11224
#print axioms verifySmall5C11224
end Pancake
