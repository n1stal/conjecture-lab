module

public import ConjWordCert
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

@[simp] theorem negDigit_zero (d:Fin 5):negDigit d=0↔d=0:=by
  have h:∀d:Fin 5,negDigit d=0↔d=0:=by decide
  exact h d

theorem mask_conj (w:List (Fin 5)):wordMask (conjWord w)=wordMask w:=by
  induction w with
  | nil=>rfl
  | cons a l ih=>
    unfold conjWord at ih
    simp[conjWord,wordMask,negDigit_zero,ih]

def markedWord (w:List (Fin 5)):List (Fin 5):=w.filter (·!=0)

theorem code_marked (w:List (Fin 5)):chargeCode w=chargeCode (markedWord w):=by
  induction w with
  | nil=>rfl
  | cons a l ih=>
    by_cases h:a=0
    · simp[markedWord,chargeCode,h] at ih ⊢
      exact ih
    · simp[markedWord,chargeCode,h] at ih ⊢
      rw[ih]

theorem marked_conj (w:List (Fin 5)):markedWord (conjWord w)=conjWord (markedWord w):=by
  induction w with
  | nil=>rfl
  | cons a l ih=>
    by_cases h:a=0 <;> simp[markedWord,conjWord,h,negDigit_zero] at ih ⊢ <;> rw[ih]

theorem marked_balanced (w:List (Fin 5)) (n:ℕ)
    (hp:w.Perm (List.replicate (n-4) 0++[2,2,3,3])):
    markedWord w=[2,2,3,3]∨markedWord w=[2,3,2,3]∨markedWord w=[2,3,3,2]∨
      markedWord w=[3,2,2,3]∨markedWord w=[3,2,3,2]∨markedWord w=[3,3,2,2]:=by
  have hf:(markedWord w).Perm ([2,2,3,3]:List (Fin 5)):=by
    have h:=hp.filter (·!=0)
    simpa[markedWord,List.filter_append] using h
  have hl:(markedWord w).length=4:=by simpa using hf.length_eq
  have listFour (l:List (Fin 5)) (h:l.length=4) : ∃a b c d:Fin 5,l=[a,b,c,d]:=by
    cases l with
    | nil=>simp at h
    | cons a l=>
      cases l with
      | nil=>simp at h
      | cons b l=>
        cases l with
        | nil=>simp at h
        | cons c l=>
          cases l with
          | nil=>simp at h
          | cons d l=>
            have he:l=[]:=by apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at h; omega
            subst l
            exact ⟨a,b,c,d,rfl⟩
  obtain ⟨a,b,c,d,he⟩:=listFour _ hl
  have hC:∀ a b c d:Fin 5, ([a,b,c,d]:List (Fin 5)).Perm [2,2,3,3]→
      [a,b,c,d]=[2,2,3,3]∨[a,b,c,d]=[2,3,2,3]∨[a,b,c,d]=[2,3,3,2]∨
      [a,b,c,d]=[3,2,2,3]∨[a,b,c,d]=[3,2,3,2]∨[a,b,c,d]=[3,3,2,2]:=by decide +kernel
  rw[he] at hf ⊢
  exact hC a b c d hf

theorem balanced_mask_sym (bits:ℕ)(B:ℕ→ℕ)(h1:B 318=B 462)(h2:B 338=B 442)(h3:B 342=B 438)
    (w:List (Fin 5))(n:ℕ)(hp:w.Perm (List.replicate (n-4) 0++[2,2,3,3])):
    maskVal bits B (conjWord w)=maskVal bits B w:=by
  unfold maskVal
  rw[mask_conj]
  have he:chargeCode (conjWord w)=chargeCode (conjWord (markedWord w)):=by rw[code_marked (conjWord w),marked_conj]
  rw[he,code_marked w]
  rcases marked_balanced w n hp with h|h|h|h|h|h <;> rw[h]
  · rw[show chargeCode (conjWord [2,2,3,3])=318 by decide,show chargeCode [2,2,3,3]=462 by decide,h1]
  · rw[show chargeCode (conjWord [2,3,2,3])=338 by decide,show chargeCode [2,3,2,3]=442 by decide,h2]
  · rw[show chargeCode (conjWord [2,3,3,2])=438 by decide,show chargeCode [2,3,3,2]=342 by decide,←h3]
  · rw[show chargeCode (conjWord [3,2,2,3])=342 by decide,show chargeCode [3,2,2,3]=438 by decide,h3]
  · rw[show chargeCode (conjWord [3,2,3,2])=442 by decide,show chargeCode [3,2,3,2]=338 by decide,←h2]
  · rw[show chargeCode (conjWord [3,3,2,2])=462 by decide,show chargeCode [3,3,2,2]=318 by decide,←h1]

theorem idx_conj (w:List (Fin 5))(d:Fin 5):(conjWord w).idxOf (negDigit d)=w.idxOf d:=by
  induction w with
  |nil=>rfl
  |cons a l ih=>
    have he:negDigit a=negDigit d↔a=d:=negDigit_involutive.injective.eq_iff
    unfold conjWord at ih
    simp[conjWord,List.idxOf_cons,he,ih]

theorem leading_two (w:List (Fin 5)) (hall:∀d∈w,d=0∨d=2∨d=3)
    (h2:(2:Fin 5)∈w)(h3:(3:Fin 5)∈w)(hc:w.idxOf 2<w.idxOf 3):
    ∃ j tail,w=List.replicate j 0++2::tail:=by
  induction w with
  | nil=>simp at h2
  | cons a l ih=>
    have h:=hall a (by simp)
    rcases h with h0|h2'|h3'
    · subst a
      have hh: (2:Fin 5)∈l:=by simpa using h2
      have hh':(3:Fin 5)∈l:=by simpa using h3
      have hc':l.idxOf 2<l.idxOf 3:=by simpa using hc
      obtain ⟨j,tail,hj⟩:=ih (fun d hd=>hall d (by simp[hd])) hh hh' hc'
      exact ⟨j+1,tail,by simp[hj,List.replicate_succ]⟩
    · subst a
      exact ⟨0,l,by simp⟩
    · subst a
      simp at hc

theorem balanced_checked (n t:ℕ)(hn:4≤n)(val:List (Fin 5)→ℕ)
    (hsym:∀w:List (Fin 5),w.Perm (List.replicate (n-4) 0++[2,2,3,3])→val (conjWord w)=val w)
    (hc:∀ j:ℕ,j≤n-4→checkPacked n t val (n-j-1) (List.replicate (n-4-j) 0++[2,3,3]) (2::List.replicate j 0)=true)
    (w:List (Fin 5))(hw:w.length=n)(hp:w.Perm (List.replicate (n-4) 0++[2,2,3,3])):
    0<val w∧((List.range n).map fun k=>weightA (prefixA (k+1) w)*val (flipA (k+1) w)).sum≤(n*100000000-t)*val w:=by
  have hcanon : ∀ w:List (Fin 5),w.length=n→w.Perm (List.replicate (n-4) 0++[2,2,3,3])→
      w.idxOf 2<w.idxOf 3→packedResidual n t val w=true:=by
    intro w hl hp horder
    have hall:∀d∈w,d=0∨d=2∨d=3:=by
      intro d hd
      have h:=hp.mem_iff.mp hd
      simp at h
      tauto
    have h2:(2:Fin 5)∈w:=hp.mem_iff.mpr (by simp)
    have h3:(3:Fin 5)∈w:=hp.mem_iff.mpr (by simp)
    obtain ⟨j,u,he⟩:=leading_two w hall h2 h3 horder
    have hzero:w.count (0:Fin 5)=n-4:=by rw[hp.count_eq 0];simp
    rw[he] at hzero hl
    simp[List.count_append] at hzero
    have hj:j≤n-4:=by omega
    have hu:u.length=n-j-1:=by simp at hl;omega
    have hp':u.Perm (List.replicate (n-4-j) 0++[2,3,3]):=by
      apply List.perm_iff_count.mpr
      intro z
      have hh:=hp.count_eq z
      rw[he] at hh
      have hcases:∀z:Fin 5,z=0∨z=1∨z=2∨z=3∨z=4:=by decide
      rcases hcases z with h|h|h|h|h <;> subst z <;>
        simp[List.count_append,List.count_replicate] at hh ⊢ <;> omega
    have hcheck:=checkPacked_correct n t val _ _ _ u hu hp' (hc j hj)
    simpa[he,List.reverse_cons,List.reverse_replicate,List.append_assoc] using hcheck
  have hres:packedResidual n t val w=true:=by
    by_cases h:w.idxOf 2<w.idxOf 3
    · exact hcanon w hw hp h
    · have h2:(2:Fin 5)∈w:=hp.mem_iff.mpr (by simp)
      have h3:(3:Fin 5)∈w:=hp.mem_iff.mpr (by simp)
      have hne:w.idxOf 2≠w.idxOf 3:=by
        intro he
        have h2':w[w.idxOf (2:Fin 5)]?=some (2:Fin 5):=by
          rw[List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h2),List.getElem_idxOf]
        have h3':w[w.idxOf (3:Fin 5)]?=some (3:Fin 5):=by
          rw[List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h3),List.getElem_idxOf]
        rw[he] at h2'
        exact (by decide:(2:Fin 5)≠3) (Option.some.inj (h2'.symm.trans h3'))
      have hw':(conjWord w).length=n:=by simp[conjWord,hw]
      have hp':(conjWord w).Perm (List.replicate (n-4) 0++[2,2,3,3]):=by
        apply (hp.map negDigit).trans
        simp[negDigit,List.map_append]
        apply List.perm_iff_count.mpr
        intro d
        have hh:∀d:Fin 5,d=0∨d=1∨d=2∨d=3∨d=4:=by decide
        rcases hh d with h|h|h|h|h <;> subst d <;> simp
      have horder:(conjWord w).idxOf 2<(conjWord w).idxOf 3:=by
        have hD:=idx_conj w (3:Fin 5)
        have hE:=idx_conj w (2:Fin 5)
        rw[show negDigit (3:Fin 5)=2 by decide] at hD
        rw[show negDigit (2:Fin 5)=3 by decide] at hE
        omega
      have hh:=hcanon _ hw' hp' horder
      have hs(k:ℕ):val (conjWord (flipA k w))=val (flipA k w):=hsym _ ((flipL_perm w k).trans hp)
      unfold packedResidual at hh ⊢
      simp_rw[←conjWord_flip,weight_conj,hs,hsym w hp] at hh
      exact hh
  simp[packedResidual] at hres
  exact hres
end
end Pancake
