module

public import WordCertificate
public import ConjWordCert
public import Mask6C122
public import Mask7C223
public import Mask8C223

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

def mask6C122Cert : WordCert 6 95500000 [0,0,0,1,2,2]:=
  WordCert.ofPacked 6 95500000 [0,0,0,1,2,2] valMask6C122 verifyMask6C122

def mask7C223Cert : WordCert 7 88745500 [0,0,0,0,2,2,3]:=
  WordCert.ofPacked 7 88745500 [0,0,0,0,2,2,3] valMask7C223 verifyMask7C223

def mask8C223Cert : WordCert 8 95500000 [0,0,0,0,0,2,2,3]:=
  WordCert.ofPacked 8 95500000 [0,0,0,0,0,2,2,3] valMask8C223 verifyMask8C223

def q3MirrorWordCert {m t:ℕ}(pool pool':List (Fin 5))
    (hp:(conjWord pool').Perm pool)(cert:WordCert m t pool):WordCert m t pool':=
  ⟨fun w=>cert.val (conjWord w),fun w hl hw=>conj_cert_correct pool pool' hp cert.val cert.correct w hl hw⟩

def mask6C334Cert : WordCert 6 95500000 [0,0,0,3,3,4]:=
  q3MirrorWordCert _ _ (by decide) mask6C122Cert

def mask7C233Cert : WordCert 7 88745500 [0,0,0,0,2,3,3]:=
  q3MirrorWordCert _ _ (by decide) mask7C223Cert

def mask8C233Cert : WordCert 8 95500000 [0,0,0,0,0,2,3,3]:=
  q3MirrorWordCert _ _ (by decide) mask8C223Cert

#print axioms mask6C334Cert
#print axioms mask7C233Cert
#print axioms mask8C233Cert
end
end Pancake
