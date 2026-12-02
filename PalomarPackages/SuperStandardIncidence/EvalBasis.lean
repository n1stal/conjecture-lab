module
public import EvalBasisLast
@[expose] public section
namespace SuperStandardIncidence
open scoped BigOperators
noncomputable section

theorem eval_interpolation_zero (K:Type*)[CommRing K](F:Word 0→Prop)(f:Word 0→K):
    ∃!c:Word 0→K,evalSupport 0 F c ∧ ∀b,F b→evalSumK c b=f b:=by
  classical
  let a0:Word 0:=Fin.elim0
  have hword (a:Word 0):a=a0:=by funext i;exact Fin.elim0 i
  have hsum(c:Word 0→K)(b:Word 0):evalSumK c b=c a0:=by
    unfold evalSumK
    have H:(Finset.univ:Finset (Word 0))={a0}:=by
      ext a
      exact ⟨fun _=>Finset.mem_singleton.mpr (hword a),fun _=>Finset.mem_univ _⟩
    rw [H,Finset.sum_singleton]
    have he:evalEntryK K a0 b=1:=by simp [evalEntryK]
    rw [he,mul_one]
  by_cases h:F a0
  · refine ⟨fun _=>f a0,⟨?_,?_⟩,?_⟩
    · intro a ha
      exfalso
      apply ha
      change F a
      rwa [hword a]
    · intro b _
      rw [hsum,hword b]
    · intro c hc
      funext a
      rw [hword a]
      have H:=hc.2 a0 h
      rwa [hsum] at H
  · refine ⟨fun _=>0,⟨?_,?_⟩,?_⟩
    · intro a _
      rfl
    · intro b hb
      exact False.elim (h (hword b ▸ hb))
    · intro c hc
      funext a
      apply hc.1
      change ¬F a
      rwa [hword a]

theorem eval_interpolation (K:Type*)[CommRing K](n:ℕ)(F:Word n→Prop)(f:Word n→K):
    ∃!c:Word n→K,evalSupport n F c ∧ ∀b,F b→evalSumK c b=f b:=by
  classical
  induction n with
  | zero => exact eval_interpolation_zero K F f
  | succ n ih =>
    let fd:Word n→K:=fun x=>f (Fin.snoc x true)-f (Fin.snoc x false)
    obtain ⟨ch,⟨hsh,hch⟩,uh⟩:=ih (lastFamily F true) fd
    let fr:Word n→K:=fun x=>if F (Fin.snoc x false) then f (Fin.snoc x false)
      else f (Fin.snoc x true)-evalSumK ch x
    obtain ⟨cl,⟨hsl,hcl⟩,ul⟩:=ih (lastFamily F false) fr
    let c:Word (n+1)→K:=fun a=>if a (Fin.last n) then ch (Fin.init a) else cl (Fin.init a)
    have cl_eq (x:Word n):c (Fin.snoc x false)=cl x:=by simp [c]
    have ch_eq (x:Word n):c (Fin.snoc x true)=ch x:=by simp [c]
    have cfalse(x:Word n):evalSumK c (Fin.snoc x false)=evalSumK cl x:=by
      rw [evalSumK_snoc_false]
      congr 1
      funext a
      exact cl_eq a
    have ctrue(x:Word n):evalSumK c (Fin.snoc x true)=evalSumK cl x+evalSumK ch x:=by
      rw [evalSumK_snoc_true,show (fun a:Word n=>c (Fin.snoc a false)+c (Fin.snoc a true))=
        (fun a=>cl a+ch a) by funext a;rw [cl_eq,ch_eq],evalSumK_add]
    refine ⟨c,⟨?_,?_⟩,?_⟩
    · intro a ha
      obtain ⟨⟨x,b⟩,rfl⟩:=(snocWordEquiv n).surjective a
      change ¬GameWin (n+1) F (Fin.snoc x b) at ha
      change c (Fin.snoc x b)=0
      rw [game_last] at ha
      cases b
      · rw [cl_eq]
        exact hsl x ha
      · rw [ch_eq]
        exact hsh x ha
    · intro a ha
      obtain ⟨⟨x,b⟩,rfl⟩:=(snocWordEquiv n).surjective a
      change F (Fin.snoc x b) at ha
      change evalSumK c (Fin.snoc x b)=f (Fin.snoc x b)
      cases b
      · rw [cfalse]
        have hu:lastFamily F false x:=by simp [lastFamily,ha]
        rw [hcl x hu]
        simp [fr,ha]
      · rw [ctrue]
        have hu:lastFamily F false x:=by simp [lastFamily,ha]
        rw [hcl x hu]
        by_cases hf0:F (Fin.snoc x false)
        · have hi:lastFamily F true x:=by simp [lastFamily,hf0,ha]
          rw [hch x hi]
          simp [fr,fd,hf0]
        · simp [fr,hf0]
    · intro c' hc'
      let ch':Word n→K:=fun x=>c' (Fin.snoc x true)
      let cl':Word n→K:=fun x=>c' (Fin.snoc x false)
      have hh':evalSupport n (lastFamily F true) ch':=by
        intro x hx
        apply hc'.1
        rwa [game_last]
      have hl':evalSupport n (lastFamily F false) cl':=by
        intro x hx
        apply hc'.1
        rwa [game_last]
      have cf'(x:Word n):evalSumK c' (Fin.snoc x false)=evalSumK cl' x:=
        evalSumK_snoc_false c' x
      have ct'(x:Word n):evalSumK c' (Fin.snoc x true)=evalSumK cl' x+evalSumK ch' x:=by
        rw [evalSumK_snoc_true,evalSumK_add]
      have hch':∀x,lastFamily F true x→evalSumK ch' x=fd x:=by
        intro x hx
        have hh:F (Fin.snoc x false)∧F (Fin.snoc x true):=by simpa [lastFamily] using hx
        have H0:=hc'.2 (Fin.snoc x false) hh.1
        have H1:=hc'.2 (Fin.snoc x true) hh.2
        rw [cf'] at H0
        rw [ct',H0] at H1
        change _=f (Fin.snoc x true)-f (Fin.snoc x false)
        rw [←H1]
        ring
      have heh:ch'=ch:=uh ch' ⟨hh',hch'⟩
      have hcl':∀x,lastFamily F false x→evalSumK cl' x=fr x:=by
        intro x hx
        have hh:F (Fin.snoc x false)∨F (Fin.snoc x true):=by simpa [lastFamily] using hx
        by_cases hf0:F (Fin.snoc x false)
        · have H:=hc'.2 (Fin.snoc x false) hf0
          rw [cf'] at H
          simpa [fr,hf0] using H
        · have hf1:=hh.resolve_left hf0
          have H:=hc'.2 (Fin.snoc x true) hf1
          rw [ct',heh] at H
          simp only [fr,hf0,ite_false]
          rw [←H]
          ring
      have hel:cl'=cl:=ul cl' ⟨hl',hcl'⟩
      funext a
      obtain ⟨⟨x,b⟩,rfl⟩:=(snocWordEquiv n).surjective a
      change c' (Fin.snoc x b)=c (Fin.snoc x b)
      cases b
      · rw [cl_eq]
        exact congrFun hel x
      · rw [ch_eq]
        exact congrFun heh x

#print axioms eval_interpolation
end
end SuperStandardIncidence
