module

public import FiveRows
public import ConjWordCert
public import Small5C11222
public import Small5C11224
public import Small5C12223
public import Small5C12234
public import Small5C22233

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

def mirrorFiveWordCert {m t:ℕ}(pool pool':List (Fin 5))
    (hp:(conjWord pool').Perm pool)(cert:WordCert m t pool):WordCert m t pool':=
  ⟨fun w=>cert.val (conjWord w),fun w hl hw=>conj_cert_correct pool pool' hp cert.val cert.correct w hl hw⟩
def certSmall5C11222:WordCert 5 93000000 [1,1,2,2,2]:=WordCert.ofTrie 5 93000000 [1,1,2,2,2] treeSmall5C11222 verifySmall5C11222
def certSmall5C11224:WordCert 5 93000000 [1,1,2,2,4]:=WordCert.ofTrie 5 93000000 [1,1,2,2,4] treeSmall5C11224 verifySmall5C11224
def certSmall5C12223:WordCert 5 93000000 [1,2,2,2,3]:=WordCert.ofTrie 5 93000000 [1,2,2,2,3] treeSmall5C12223 verifySmall5C12223
def certSmall5C12234:WordCert 5 93000000 [1,2,2,3,4]:=WordCert.ofTrie 5 93000000 [1,2,2,3,4] treeSmall5C12234 verifySmall5C12234
def certSmall5C22233:WordCert 5 93000000 [2,2,2,3,3]:=WordCert.ofTrie 5 93000000 [2,2,2,3,3] treeSmall5C22233 verifySmall5C22233
def certSmall5C12334:WordCert 5 93000000 [1,2,3,3,4]:=mirrorFiveWordCert _ _ (by decide) certSmall5C12234
def certSmall5C13344:WordCert 5 93000000 [1,3,3,4,4]:=mirrorFiveWordCert _ _ (by decide) certSmall5C11224
def certSmall5C22333:WordCert 5 93000000 [2,2,3,3,3]:=mirrorFiveWordCert _ _ (by decide) certSmall5C22233
def certSmall5C23334:WordCert 5 93000000 [2,3,3,3,4]:=mirrorFiveWordCert _ _ (by decide) certSmall5C12223
def certSmall5C33344:WordCert 5 93000000 [3,3,3,4,4]:=mirrorFiveWordCert _ _ (by decide) certSmall5C11222

def fiveBundle:FiveCertBundle where
  Small5C11222:=certSmall5C11222
  Small5C11224:=certSmall5C11224
  Small5C12223:=certSmall5C12223
  Small5C12234:=certSmall5C12234
  Small5C12334:=certSmall5C12334
  Small5C13344:=certSmall5C13344
  Small5C22233:=certSmall5C22233
  Small5C22333:=certSmall5C22333
  Small5C23334:=certSmall5C23334
  Small5C33344:=certSmall5C33344


theorem five_many_small_abs {n:ℕ}(r:Fin n→ZMod 5)
    (hn:2≤n)(hN:n≤9)(hq:5≤nzCount5 r)(u:Perm n→ℝ):
    beta5 n*absPosNorm u≤absPosEnergy r u:=
  five_many_small_abs_from_bundle fiveBundle r hn hN hq u
#print axioms five_many_small_abs
end
end Pancake
