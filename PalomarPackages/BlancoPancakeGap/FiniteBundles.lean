module

public import FiniteDispatch
public import FiveConcrete
public import Q3MaskCert
public import Mask9C2233Canon
public import Mask10C2233Canon
public import Small2C11
public import Small3C11
public import Small4C12
public import Small5C12
public import Small2C13
public import Small2C22
public import Small3C22
public import Small2C24
public import Small2C33
public import Small3C33
public import Small4C34
public import Small5C34
public import Small2C44
public import Small3C44
public import Small3C111
public import Small3C112
public import Small3C113
public import Small3C114
public import Small5C122
public import Small3C123
public import Small3C124
public import Small4C124
public import Small3C133
public import Small3C134
public import Small4C134
public import Small3C144
public import Small3C222
public import Small3C224
public import Small3C234
public import Small3C244
public import Small3C333
public import Small5C334
public import Small3C344
public import Small3C444
public import Small4C1111
public import Small4C1112
public import Small4C1113
public import Small4C1114
public import Small4C1122
public import Small4C1123
public import Small4C1124
public import Small4C1133
public import Small4C1134
public import Small4C1144
public import Small4C1222
public import Small4C1223
public import Small4C1224
public import Small4C1233
public import Small4C1234
public import Small4C1244
public import Small4C1333
public import Small4C1334
public import Small4C1344
public import Small4C1444
public import Small4C2222
public import Small4C2223
public import Small4C2224
public import Small4C2234
public import Small4C2244
public import Small4C2333
public import Small4C2334
public import Small4C2344
public import Small4C2444
public import Small4C3333
public import Small4C3334
public import Small4C3344
public import Small4C3444
public import Small4C4444

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
noncomputable section

def reducedBundle : ReducedCertBundle where
  Small2C11 := WordCert.ofTrie 2 69098600 [1,1] treeSmall2C11 verifySmall2C11
  Small3C11 := WordCert.ofTrie 3 95500000 [0,1,1] treeSmall3C11 verifySmall3C11
  Small4C12 := WordCert.ofTrie 4 80880800 [0,0,1,2] treeSmall4C12 verifySmall4C12
  Small5C12 := WordCert.ofTrie 5 95500000 [0,0,0,1,2] treeSmall5C12 verifySmall5C12
  Small2C13 := WordCert.ofTrie 2 95500000 [1,3] treeSmall2C13 verifySmall2C13
  Small2C22 := WordCert.ofTrie 2 69098600 [2,2] treeSmall2C22 verifySmall2C22
  Small3C22 := WordCert.ofTrie 3 95500000 [0,2,2] treeSmall3C22 verifySmall3C22
  Small2C24 := WordCert.ofTrie 2 95500000 [2,4] treeSmall2C24 verifySmall2C24
  Small2C33 := WordCert.ofTrie 2 69098600 [3,3] treeSmall2C33 verifySmall2C33
  Small3C33 := WordCert.ofTrie 3 95500000 [0,3,3] treeSmall3C33 verifySmall3C33
  Small4C34 := WordCert.ofTrie 4 80880800 [0,0,3,4] treeSmall4C34 verifySmall4C34
  Small5C34 := WordCert.ofTrie 5 95500000 [0,0,0,3,4] treeSmall5C34 verifySmall5C34
  Small2C44 := WordCert.ofTrie 2 69098600 [4,4] treeSmall2C44 verifySmall2C44
  Small3C44 := WordCert.ofTrie 3 95500000 [0,4,4] treeSmall3C44 verifySmall3C44
  Small3C111 := WordCert.ofTrie 3 95500000 [1,1,1] treeSmall3C111 verifySmall3C111
  Small3C112 := WordCert.ofTrie 3 95500000 [1,1,2] treeSmall3C112 verifySmall3C112
  Small3C113 := WordCert.ofTrie 3 95500000 [1,1,3] treeSmall3C113 verifySmall3C113
  Small3C114 := WordCert.ofTrie 3 95500000 [1,1,4] treeSmall3C114 verifySmall3C114
  Small5C122 := WordCert.ofTrie 5 84338000 [0,0,1,2,2] treeSmall5C122 verifySmall5C122
  Small6C122 := mask6C122Cert
  Small3C123 := WordCert.ofTrie 3 95500000 [1,2,3] treeSmall3C123 verifySmall3C123
  Small3C124 := WordCert.ofTrie 3 76020000 [1,2,4] treeSmall3C124 verifySmall3C124
  Small4C124 := WordCert.ofTrie 4 95500000 [0,1,2,4] treeSmall4C124 verifySmall4C124
  Small3C133 := WordCert.ofTrie 3 95500000 [1,3,3] treeSmall3C133 verifySmall3C133
  Small3C134 := WordCert.ofTrie 3 76020000 [1,3,4] treeSmall3C134 verifySmall3C134
  Small4C134 := WordCert.ofTrie 4 95500000 [0,1,3,4] treeSmall4C134 verifySmall4C134
  Small3C144 := WordCert.ofTrie 3 95500000 [1,4,4] treeSmall3C144 verifySmall3C144
  Small3C222 := WordCert.ofTrie 3 95500000 [2,2,2] treeSmall3C222 verifySmall3C222
  Small7C223 := mask7C223Cert
  Small8C223 := mask8C223Cert
  Small3C224 := WordCert.ofTrie 3 95500000 [2,2,4] treeSmall3C224 verifySmall3C224
  Small7C233 := mask7C233Cert
  Small8C233 := mask8C233Cert
  Small3C234 := WordCert.ofTrie 3 95500000 [2,3,4] treeSmall3C234 verifySmall3C234
  Small3C244 := WordCert.ofTrie 3 95500000 [2,4,4] treeSmall3C244 verifySmall3C244
  Small3C333 := WordCert.ofTrie 3 95500000 [3,3,3] treeSmall3C333 verifySmall3C333
  Small5C334 := WordCert.ofTrie 5 84338000 [0,0,3,3,4] treeSmall5C334 verifySmall5C334
  Small6C334 := mask6C334Cert
  Small3C344 := WordCert.ofTrie 3 95500000 [3,4,4] treeSmall3C344 verifySmall3C344
  Small3C444 := WordCert.ofTrie 3 95500000 [4,4,4] treeSmall3C444 verifySmall3C444
  Small4C1111 := WordCert.ofTrie 4 95500000 [1,1,1,1] treeSmall4C1111 verifySmall4C1111
  Small4C1112 := WordCert.ofTrie 4 95500000 [1,1,1,2] treeSmall4C1112 verifySmall4C1112
  Small4C1113 := WordCert.ofTrie 4 95500000 [1,1,1,3] treeSmall4C1113 verifySmall4C1113
  Small4C1114 := WordCert.ofTrie 4 95500000 [1,1,1,4] treeSmall4C1114 verifySmall4C1114
  Small4C1122 := WordCert.ofTrie 4 95500000 [1,1,2,2] treeSmall4C1122 verifySmall4C1122
  Small4C1123 := WordCert.ofTrie 4 95500000 [1,1,2,3] treeSmall4C1123 verifySmall4C1123
  Small4C1124 := WordCert.ofTrie 4 95500000 [1,1,2,4] treeSmall4C1124 verifySmall4C1124
  Small4C1133 := WordCert.ofTrie 4 95500000 [1,1,3,3] treeSmall4C1133 verifySmall4C1133
  Small4C1134 := WordCert.ofTrie 4 95500000 [1,1,3,4] treeSmall4C1134 verifySmall4C1134
  Small4C1144 := WordCert.ofTrie 4 95500000 [1,1,4,4] treeSmall4C1144 verifySmall4C1144
  Small4C1222 := WordCert.ofTrie 4 95500000 [1,2,2,2] treeSmall4C1222 verifySmall4C1222
  Small4C1223 := WordCert.ofTrie 4 95500000 [1,2,2,3] treeSmall4C1223 verifySmall4C1223
  Small4C1224 := WordCert.ofTrie 4 95500000 [1,2,2,4] treeSmall4C1224 verifySmall4C1224
  Small4C1233 := WordCert.ofTrie 4 95500000 [1,2,3,3] treeSmall4C1233 verifySmall4C1233
  Small4C1234 := WordCert.ofTrie 4 95500000 [1,2,3,4] treeSmall4C1234 verifySmall4C1234
  Small4C1244 := WordCert.ofTrie 4 95500000 [1,2,4,4] treeSmall4C1244 verifySmall4C1244
  Small4C1333 := WordCert.ofTrie 4 95500000 [1,3,3,3] treeSmall4C1333 verifySmall4C1333
  Small4C1334 := WordCert.ofTrie 4 95500000 [1,3,3,4] treeSmall4C1334 verifySmall4C1334
  Small4C1344 := WordCert.ofTrie 4 95500000 [1,3,4,4] treeSmall4C1344 verifySmall4C1344
  Small4C1444 := WordCert.ofTrie 4 95500000 [1,4,4,4] treeSmall4C1444 verifySmall4C1444
  Small4C2222 := WordCert.ofTrie 4 95500000 [2,2,2,2] treeSmall4C2222 verifySmall4C2222
  Small4C2223 := WordCert.ofTrie 4 95500000 [2,2,2,3] treeSmall4C2223 verifySmall4C2223
  Small4C2224 := WordCert.ofTrie 4 95500000 [2,2,2,4] treeSmall4C2224 verifySmall4C2224
  Small9C2233 := certMask9C2233
  Small10C2233 := certMask10C2233
  Small4C2234 := WordCert.ofTrie 4 95500000 [2,2,3,4] treeSmall4C2234 verifySmall4C2234
  Small4C2244 := WordCert.ofTrie 4 95500000 [2,2,4,4] treeSmall4C2244 verifySmall4C2244
  Small4C2333 := WordCert.ofTrie 4 95500000 [2,3,3,3] treeSmall4C2333 verifySmall4C2333
  Small4C2334 := WordCert.ofTrie 4 95500000 [2,3,3,4] treeSmall4C2334 verifySmall4C2334
  Small4C2344 := WordCert.ofTrie 4 95500000 [2,3,4,4] treeSmall4C2344 verifySmall4C2344
  Small4C2444 := WordCert.ofTrie 4 95500000 [2,4,4,4] treeSmall4C2444 verifySmall4C2444
  Small4C3333 := WordCert.ofTrie 4 95500000 [3,3,3,3] treeSmall4C3333 verifySmall4C3333
  Small4C3334 := WordCert.ofTrie 4 95500000 [3,3,3,4] treeSmall4C3334 verifySmall4C3334
  Small4C3344 := WordCert.ofTrie 4 95500000 [3,3,4,4] treeSmall4C3344 verifySmall4C3344
  Small4C3444 := WordCert.ofTrie 4 95500000 [3,4,4,4] treeSmall4C3444 verifySmall4C3444
  Small4C4444 := WordCert.ofTrie 4 95500000 [4,4,4,4] treeSmall4C4444 verifySmall4C4444


theorem five_small_abs {n:ℕ}(r:Fin n→ZMod 5)
    (hn:2≤n)(hN:n≤16)(hq1:2≤nzCount5 r)(hq2:nzCount5 r≤4)
    (allowed:fiveFiniteAllowed r)(u:Perm n→ℝ):
    beta5 n*absPosNorm u≤absPosEnergy r u:=
  five_small_abs_from_bundle reducedBundle r hn hN hq1 hq2 allowed u

#print axioms five_small_abs
#print axioms five_many_small_abs
end
end Pancake
