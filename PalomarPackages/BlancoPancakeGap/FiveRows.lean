module

public import WordCertificate
public import WordPair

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
open scoped BigOperators
open Finset
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def fiveCode (w:List (Fin 5)):ℕ:=w.count 1+6*w.count 2+36*w.count 3+216*w.count 4

theorem fiveCode_flip (k:ℕ) (w:List (Fin 5)):fiveCode (flipA k w)=fiveCode w:=by
  have hp:(flipA k w).Perm w:=flipL_perm w k
  unfold fiveCode
  rw[hp.count_eq 1,hp.count_eq 2,hp.count_eq 3,hp.count_eq 4]

def nonspecial5 (w:List (Fin 5)):Prop := fiveCode w ∉ [20,230,55,265,295,505,90,120,330,540]

instance (w:List (Fin 5)):Decidable (nonspecial5 w):=by unfold nonspecial5;infer_instance

def fivePotential (w:List (Fin 5)):ℕ:=((List.range 5).map fun k=>weightA (prefixA (k+1) w)).sum

theorem potential11: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [1,1,c,d,e]→fivePotential [1,1,c,d,e]≤407000000:=by
  decide +kernel
theorem potential12: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [1,2,c,d,e]→fivePotential [1,2,c,d,e]≤407000000:=by
  decide +kernel
theorem potential13: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [1,3,c,d,e]→fivePotential [1,3,c,d,e]≤407000000:=by
  decide +kernel
theorem potential14: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [1,4,c,d,e]→fivePotential [1,4,c,d,e]≤407000000:=by
  decide +kernel
theorem potential21: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [2,1,c,d,e]→fivePotential [2,1,c,d,e]≤407000000:=by
  decide +kernel
theorem potential22: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [2,2,c,d,e]→fivePotential [2,2,c,d,e]≤407000000:=by
  decide +kernel
theorem potential23: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [2,3,c,d,e]→fivePotential [2,3,c,d,e]≤407000000:=by
  decide +kernel
theorem potential24: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [2,4,c,d,e]→fivePotential [2,4,c,d,e]≤407000000:=by
  decide +kernel
theorem potential31: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [3,1,c,d,e]→fivePotential [3,1,c,d,e]≤407000000:=by
  decide +kernel
theorem potential32: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [3,2,c,d,e]→fivePotential [3,2,c,d,e]≤407000000:=by
  decide +kernel
theorem potential33: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [3,3,c,d,e]→fivePotential [3,3,c,d,e]≤407000000:=by
  decide +kernel
theorem potential34: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [3,4,c,d,e]→fivePotential [3,4,c,d,e]≤407000000:=by
  decide +kernel
theorem potential41: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [4,1,c,d,e]→fivePotential [4,1,c,d,e]≤407000000:=by
  decide +kernel
theorem potential42: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [4,2,c,d,e]→fivePotential [4,2,c,d,e]≤407000000:=by
  decide +kernel
theorem potential43: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [4,3,c,d,e]→fivePotential [4,3,c,d,e]≤407000000:=by
  decide +kernel
theorem potential44: ∀ c d e:Fin 5,c≠0→d≠0→e≠0→nonspecial5 [4,4,c,d,e]→fivePotential [4,4,c,d,e]≤407000000:=by
  decide +kernel
theorem potential_nonspecial (w:List (Fin 5)) (hw:w.length=5)(hNZ:∀d∈w,d≠0)(hNS:nonspecial5 w):
    fivePotential w≤407000000:=by
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e:Fin 5,w=[a,b,c,d,e] := by
    cases w with
    | nil=>simp at hw
    | cons a w=>
      cases w with
      | nil=>simp at hw
      | cons b w=>
        cases w with
        | nil=>simp at hw
        | cons c w=>
          cases w with
          | nil=>simp at hw
          | cons d w=>
            cases w with
            | nil=>simp at hw
            | cons e w=>
              have he:w=[]:=by
                apply List.length_eq_zero_iff.mp
                simp only [List.length_cons] at hw
                omega
              subst w
              exact ⟨a,b,c,d,e,rfl⟩
  have ha:a≠0:=hNZ _ (by simp)
  have hb:b≠0:=hNZ _ (by simp)
  have hc:c≠0:=hNZ _ (by simp)
  have hd:d≠0:=hNZ _ (by simp)
  have he:e≠0:=hNZ _ (by simp)
  have hs:∀z:Fin 5,z≠0→z=1∨z=2∨z=3∨z=4:=by decide
  rcases hs a ha with ha|ha|ha|ha <;> subst a <;>
    rcases hs b hb with hb|hb|hb|hb <;> subst b
  · exact potential11 c d e hc hd he hNS
  · exact potential12 c d e hc hd he hNS
  · exact potential13 c d e hc hd he hNS
  · exact potential14 c d e hc hd he hNS
  · exact potential21 c d e hc hd he hNS
  · exact potential22 c d e hc hd he hNS
  · exact potential23 c d e hc hd he hNS
  · exact potential24 c d e hc hd he hNS
  · exact potential31 c d e hc hd he hNS
  · exact potential32 c d e hc hd he hNS
  · exact potential33 c d e hc hd he hNS
  · exact potential34 c d e hc hd he hNS
  · exact potential41 c d e hc hd he hNS
  · exact potential42 c d e hc hd he hNS
  · exact potential43 c d e hc hd he hNS
  · exact potential44 c d e hc hd he hNS

structure FiveCertBundle where
  Small5C11222 : WordCert 5 93000000 [1,1,2,2,2]
  Small5C11224 : WordCert 5 93000000 [1,1,2,2,4]
  Small5C12223 : WordCert 5 93000000 [1,2,2,2,3]
  Small5C12234 : WordCert 5 93000000 [1,2,2,3,4]
  Small5C12334 : WordCert 5 93000000 [1,2,3,3,4]
  Small5C13344 : WordCert 5 93000000 [1,3,3,4,4]
  Small5C22233 : WordCert 5 93000000 [2,2,2,3,3]
  Small5C22333 : WordCert 5 93000000 [2,2,3,3,3]
  Small5C23334 : WordCert 5 93000000 [2,3,3,3,4]
  Small5C33344 : WordCert 5 93000000 [3,3,3,4,4]

def allFiveVal (cert:FiveCertBundle) (w:List (Fin 5)):ℕ:=
  if fiveCode w=20 then cert.Small5C11222.val w else
  if fiveCode w=230 then cert.Small5C11224.val w else
  if fiveCode w=55 then cert.Small5C12223.val w else
  if fiveCode w=265 then cert.Small5C12234.val w else
  if fiveCode w=295 then cert.Small5C12334.val w else
  if fiveCode w=505 then cert.Small5C13344.val w else
  if fiveCode w=90 then cert.Small5C22233.val w else
  if fiveCode w=120 then cert.Small5C22333.val w else
  if fiveCode w=330 then cert.Small5C23334.val w else
  if fiveCode w=540 then cert.Small5C33344.val w else
  1

theorem allFive_rows (cert:FiveCertBundle) (w:List (Fin 5)) (hw:w.length=5)(hNZ:∀d∈w,d≠0):
    0<allFiveVal cert w ∧
    ((List.range 5).map fun k=>weightA (prefixA (k+1) w)*allFiveVal cert (flipA (k+1) w)).sum ≤
      (500000000-93000000)*allFiveVal cert w:=by
  have hA:w.count 1≤5:=by have hh:=List.count_le_length (a:=(1:Fin 5)) (l:=w); omega
  have hB:w.count 2≤5:=by have hh:=List.count_le_length (a:=(2:Fin 5)) (l:=w); omega
  have hC:w.count 3≤5:=by have hh:=List.count_le_length (a:=(3:Fin 5)) (l:=w); omega
  have hD:w.count 4≤5:=by have hh:=List.count_le_length (a:=(4:Fin 5)) (l:=w); omega
  have hzeroCount:w.count (0:Fin 5)=0:=List.count_eq_zero.mpr (fun h=>hNZ 0 h rfl)
  by_cases h0:fiveCode w=20
  · have hh:=h0
    unfold fiveCode at hh
    have h1cnt:w.count (1:Fin 5)=2:=by omega
    have h2cnt:w.count (2:Fin 5)=3:=by omega
    have h3cnt:w.count (3:Fin 5)=0:=by omega
    have h4cnt:w.count (4:Fin 5)=0:=by omega
    have hp:w.Perm [1,1,2,2,2]:=by
      apply List.perm_iff_count.mpr
      intro z
      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hz z with h|h|h|h|h <;> subst z <;> simp [hzeroCount,h1cnt,h2cnt,h3cnt,h4cnt]
    have hv:allFiveVal cert w=cert.Small5C11222.val w:=by simp [allFiveVal,h0]
    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.Small5C11222.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,h0]
    rw[hv]
    simp_rw[hf]
    exact cert.Small5C11222.correct w hw hp
  by_cases h1:fiveCode w=230
  · have hh:=h1
    unfold fiveCode at hh
    have h1cnt:w.count (1:Fin 5)=2:=by omega
    have h2cnt:w.count (2:Fin 5)=2:=by omega
    have h3cnt:w.count (3:Fin 5)=0:=by omega
    have h4cnt:w.count (4:Fin 5)=1:=by omega
    have hp:w.Perm [1,1,2,2,4]:=by
      apply List.perm_iff_count.mpr
      intro z
      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hz z with h|h|h|h|h <;> subst z <;> simp [hzeroCount,h1cnt,h2cnt,h3cnt,h4cnt]
    have hv:allFiveVal cert w=cert.Small5C11224.val w:=by simp [allFiveVal,h1]
    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.Small5C11224.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,h1]
    rw[hv]
    simp_rw[hf]
    exact cert.Small5C11224.correct w hw hp
  by_cases h2:fiveCode w=55
  · have hh:=h2
    unfold fiveCode at hh
    have h1cnt:w.count (1:Fin 5)=1:=by omega
    have h2cnt:w.count (2:Fin 5)=3:=by omega
    have h3cnt:w.count (3:Fin 5)=1:=by omega
    have h4cnt:w.count (4:Fin 5)=0:=by omega
    have hp:w.Perm [1,2,2,2,3]:=by
      apply List.perm_iff_count.mpr
      intro z
      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hz z with h|h|h|h|h <;> subst z <;> simp [hzeroCount,h1cnt,h2cnt,h3cnt,h4cnt]
    have hv:allFiveVal cert w=cert.Small5C12223.val w:=by simp [allFiveVal,h2]
    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.Small5C12223.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,h2]
    rw[hv]
    simp_rw[hf]
    exact cert.Small5C12223.correct w hw hp
  by_cases h3:fiveCode w=265
  · have hh:=h3
    unfold fiveCode at hh
    have h1cnt:w.count (1:Fin 5)=1:=by omega
    have h2cnt:w.count (2:Fin 5)=2:=by omega
    have h3cnt:w.count (3:Fin 5)=1:=by omega
    have h4cnt:w.count (4:Fin 5)=1:=by omega
    have hp:w.Perm [1,2,2,3,4]:=by
      apply List.perm_iff_count.mpr
      intro z
      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hz z with h|h|h|h|h <;> subst z <;> simp [hzeroCount,h1cnt,h2cnt,h3cnt,h4cnt]
    have hv:allFiveVal cert w=cert.Small5C12234.val w:=by simp [allFiveVal,h3]
    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.Small5C12234.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,h3]
    rw[hv]
    simp_rw[hf]
    exact cert.Small5C12234.correct w hw hp
  by_cases h4:fiveCode w=295
  · have hh:=h4
    unfold fiveCode at hh
    have h1cnt:w.count (1:Fin 5)=1:=by omega
    have h2cnt:w.count (2:Fin 5)=1:=by omega
    have h3cnt:w.count (3:Fin 5)=2:=by omega
    have h4cnt:w.count (4:Fin 5)=1:=by omega
    have hp:w.Perm [1,2,3,3,4]:=by
      apply List.perm_iff_count.mpr
      intro z
      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hz z with h|h|h|h|h <;> subst z <;> simp [hzeroCount,h1cnt,h2cnt,h3cnt,h4cnt]
    have hv:allFiveVal cert w=cert.Small5C12334.val w:=by simp [allFiveVal,h4]
    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.Small5C12334.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,h4]
    rw[hv]
    simp_rw[hf]
    exact cert.Small5C12334.correct w hw hp
  by_cases h5:fiveCode w=505
  · have hh:=h5
    unfold fiveCode at hh
    have h1cnt:w.count (1:Fin 5)=1:=by omega
    have h2cnt:w.count (2:Fin 5)=0:=by omega
    have h3cnt:w.count (3:Fin 5)=2:=by omega
    have h4cnt:w.count (4:Fin 5)=2:=by omega
    have hp:w.Perm [1,3,3,4,4]:=by
      apply List.perm_iff_count.mpr
      intro z
      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hz z with h|h|h|h|h <;> subst z <;> simp [hzeroCount,h1cnt,h2cnt,h3cnt,h4cnt]
    have hv:allFiveVal cert w=cert.Small5C13344.val w:=by simp [allFiveVal,h5]
    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.Small5C13344.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,h5]
    rw[hv]
    simp_rw[hf]
    exact cert.Small5C13344.correct w hw hp
  by_cases h6:fiveCode w=90
  · have hh:=h6
    unfold fiveCode at hh
    have h1cnt:w.count (1:Fin 5)=0:=by omega
    have h2cnt:w.count (2:Fin 5)=3:=by omega
    have h3cnt:w.count (3:Fin 5)=2:=by omega
    have h4cnt:w.count (4:Fin 5)=0:=by omega
    have hp:w.Perm [2,2,2,3,3]:=by
      apply List.perm_iff_count.mpr
      intro z
      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hz z with h|h|h|h|h <;> subst z <;> simp [hzeroCount,h1cnt,h2cnt,h3cnt,h4cnt]
    have hv:allFiveVal cert w=cert.Small5C22233.val w:=by simp [allFiveVal,h6]
    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.Small5C22233.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,h6]
    rw[hv]
    simp_rw[hf]
    exact cert.Small5C22233.correct w hw hp
  by_cases h7:fiveCode w=120
  · have hh:=h7
    unfold fiveCode at hh
    have h1cnt:w.count (1:Fin 5)=0:=by omega
    have h2cnt:w.count (2:Fin 5)=2:=by omega
    have h3cnt:w.count (3:Fin 5)=3:=by omega
    have h4cnt:w.count (4:Fin 5)=0:=by omega
    have hp:w.Perm [2,2,3,3,3]:=by
      apply List.perm_iff_count.mpr
      intro z
      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hz z with h|h|h|h|h <;> subst z <;> simp [hzeroCount,h1cnt,h2cnt,h3cnt,h4cnt]
    have hv:allFiveVal cert w=cert.Small5C22333.val w:=by simp [allFiveVal,h7]
    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.Small5C22333.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,h7]
    rw[hv]
    simp_rw[hf]
    exact cert.Small5C22333.correct w hw hp
  by_cases h8:fiveCode w=330
  · have hh:=h8
    unfold fiveCode at hh
    have h1cnt:w.count (1:Fin 5)=0:=by omega
    have h2cnt:w.count (2:Fin 5)=1:=by omega
    have h3cnt:w.count (3:Fin 5)=3:=by omega
    have h4cnt:w.count (4:Fin 5)=1:=by omega
    have hp:w.Perm [2,3,3,3,4]:=by
      apply List.perm_iff_count.mpr
      intro z
      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hz z with h|h|h|h|h <;> subst z <;> simp [hzeroCount,h1cnt,h2cnt,h3cnt,h4cnt]
    have hv:allFiveVal cert w=cert.Small5C23334.val w:=by simp [allFiveVal,h8]
    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.Small5C23334.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,h8]
    rw[hv]
    simp_rw[hf]
    exact cert.Small5C23334.correct w hw hp
  by_cases h9:fiveCode w=540
  · have hh:=h9
    unfold fiveCode at hh
    have h1cnt:w.count (1:Fin 5)=0:=by omega
    have h2cnt:w.count (2:Fin 5)=0:=by omega
    have h3cnt:w.count (3:Fin 5)=3:=by omega
    have h4cnt:w.count (4:Fin 5)=2:=by omega
    have hp:w.Perm [3,3,3,4,4]:=by
      apply List.perm_iff_count.mpr
      intro z
      have hz:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hz z with h|h|h|h|h <;> subst z <;> simp [hzeroCount,h1cnt,h2cnt,h3cnt,h4cnt]
    have hv:allFiveVal cert w=cert.Small5C33344.val w:=by simp [allFiveVal,h9]
    have hf (k:ℕ):allFiveVal cert (flipA k w)=cert.Small5C33344.val (flipA k w):=by simp [allFiveVal,fiveCode_flip,h9]
    rw[hv]
    simp_rw[hf]
    exact cert.Small5C33344.correct w hw hp
  have hNS:nonspecial5 w:=by simp [nonspecial5,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  have hv:allFiveVal cert w=1:=by simp [allFiveVal,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  have hf (k:ℕ):allFiveVal cert (flipA k w)=1:=by simp [allFiveVal,fiveCode_flip,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  rw[hv]
  simp_rw[hf,mul_one]
  exact ⟨by decide,potential_nonspecial w hw hNZ hNS⟩

theorem betaUpperN_le_93_local {n:ℕ}(hn:2≤n)(hN:n≤9):betaUpperN n≤93000000:=by
  interval_cases n <;> decide

theorem five_many_small_abs_from_bundle {n:ℕ}(cert:FiveCertBundle)(r:Fin n→ZMod 5)
    (hn:2≤n)(hN:n≤9)(hq:5≤nzCount5 r)(u:Perm n→ℝ):
    beta5 n*absPosNorm u≤absPosEnergy r u:=by
  have hh:=many_thin_bound r hq 93000000 (by decide) (allFiveVal cert) (allFive_rows cert) u
  have hb:=beta5_upper_table n hn (by omega)
  have hcast: (betaUpperN n:ℝ)≤(93000000:ℝ):=by exact_mod_cast betaUpperN_le_93_local hn hN
  have hlt:beta5 n≤(93000000:ℝ)/100000000:=by linarith
  have hnorm:0≤absPosNorm u:=sum_nonneg (fun _ _=>sq_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right hlt hnorm) hh

#print axioms five_many_small_abs_from_bundle
end
end Pancake
