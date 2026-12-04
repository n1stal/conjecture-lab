module
public import BaxterWordRep
public import BaxterSignedHom

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- The budget R is fixed for a whole homogeneous expansion. Its
degree-r subexpressions have support of order at most r, but their
coefficient phase identity is valid for every represented word of
order up to R. -/
structure Twisted {m:ℕ}(a:Fin m→ℕ)(ε:Fin m→ℝ)(R r:ℕ)(p q:Laurent):Prop where
  leftSupport : HasSupport p (WordRep a r)
  rightSupport : HasSupport q (WordRep a r)
  coeff : ∀ c:IntWord m,wordOrder c≤R →
    coef p (wordFreq a c)=wordChar ε c*coef q (wordFreq a c)

lemma twist_weaken {m R r s:ℕ}{a:Fin m→ℕ}{ε:Fin m→ℝ}{p q:Laurent}
    (h:Twisted a ε R r p q)(hrs:r≤s):Twisted a ε R s p q :=
  ⟨support_weaken h.leftSupport (fun _ h=>wordRep_weaken h hrs),
    support_weaken h.rightSupport (fun _ h=>wordRep_weaken h hrs),h.coeff⟩

lemma twist_support_eq {m R r:ℕ}{a:Fin m→ℕ}{ε:Fin m→ℝ}{p q:Laurent}
    (hε:∀i,ε i=1∨ε i= -1)(hr:r≤R)(h:Twisted a ε R r p q):supp p=supp q := by
  ext j
  constructor
  · intro hj
    obtain ⟨c,hc,hj'⟩:=h.leftSupport j hj
    have he:=h.coeff c (hc.trans hr)
    rw [hj'] at he
    apply (mem_supp_iff _ _).mpr
    intro hz
    exact (mem_supp_iff _ _).mp hj (by rw [he,hz,mul_zero])
  · intro hj
    obtain ⟨c,hc,hj'⟩:=h.rightSupport j hj
    have he:=h.coeff c (hc.trans hr)
    rw [hj'] at he
    apply (mem_supp_iff _ _).mpr
    rw [he]
    exact mul_ne_zero (wordChar_nonzero hε c) ((mem_supp_iff _ _).mp hj)

lemma twist_zero {m R r:ℕ}(a:Fin m→ℕ)(ε:Fin m→ℝ):Twisted a ε R r 0 0 :=
  ⟨support_zero _,support_zero _,by intro c hc;simp⟩

lemma twist_one {m R:ℕ}{a:Fin m→ℕ}(ε:Fin m→ℝ)
    (hD:Dissociated (2*R) a):Twisted a ε R 0 1 1 := by
  refine ⟨support_one _ (wordRep_zero a 0),support_one _ (wordRep_zero a 0),?_⟩
  intro c hc
  by_cases he:wordFreq a c=0
  · have h:=word_unique hD c 0 (by simp;omega) (by simpa using he)
    simp [h]
  · have hn:(0:ℤ)≠wordFreq a c:=Ne.symm he
    simp [coef_one,hn]

lemma twist_add {m R r:ℕ}{a:Fin m→ℕ}{ε:Fin m→ℝ}{p q u v:Laurent}
    (hp:Twisted a ε R r p q)(hu:Twisted a ε R r u v):
    Twisted a ε R r (p+u) (q+v) := by
  refine ⟨support_add hp.leftSupport hu.leftSupport,
    support_add hp.rightSupport hu.rightSupport,?_⟩
  intro c hc
  simp [coef_add,hp.coeff c hc,hu.coeff c hc,mul_add]

lemma twist_sum {ι:Type*}{m R r:ℕ}{a:Fin m→ℕ}{ε:Fin m→ℝ}
    (S:Finset ι)(p q:ι→Laurent)(h:∀i∈S,Twisted a ε R r (p i) (q i)):
    Twisted a ε R r (∑ i∈S,p i) (∑ i∈S,q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (twist_zero (R:=R) (r:=r) a ε)
  | @insert b S hb ih =>
    rw [Finset.sum_insert hb,Finset.sum_insert hb]
    exact twist_add (h b (Finset.mem_insert_self _ _))
      (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

lemma twist_reflect {m R r:ℕ}{a:Fin m→ℕ}{ε:Fin m→ℝ}{p q:Laurent}
    (hε:∀i,ε i=1∨ε i= -1)(h:Twisted a ε R r p q):
    Twisted a ε R r (reflect p) (reflect q) := by
  refine ⟨support_weaken (support_reflect h.leftSupport) (fun j hj=>by
      simpa using wordRep_neg hj),
    support_weaken (support_reflect h.rightSupport) (fun j hj=>by
      simpa using wordRep_neg hj),?_⟩
  intro c hc
  have he:=h.coeff (-c) (by simpa using hc)
  rw [wordFreq_neg,wordChar_neg hε] at he
  rw [coef_reflect,coef_reflect,he,star_mul,star_star]
  exact mul_comm _ _

lemma twist_halfNeg {m R r:ℕ}{a:Fin m→ℕ}{ε:Fin m→ℝ}{p q:Laurent}
    (h:Twisted a ε R r p q):Twisted a ε R r (halfNeg p) (halfNeg q) := by
  refine ⟨support_weaken (halfNeg_support h.leftSupport (wordRep_zero a r)) (fun _ H=>H.1),
    support_weaken (halfNeg_support h.rightSupport (wordRep_zero a r)) (fun _ H=>H.1),?_⟩
  intro c hc
  rw [halfNeg_coef,halfNeg_coef]
  rcases lt_trichotomy (wordFreq a c) 0 with hn|he|hn
  · rw [ite_eq_left hn,ite_eq_left hn,h.coeff c hc]
  · have hh:=h.coeff c hc
    rw [he] at hh
    simp [he,hh]
    <;> ring
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),mul_zero]

lemma twist_mul {m R r s:ℕ}{a:Fin m→ℕ}{ε:Fin m→ℝ}{p q u v:Laurent}
    (hD:Dissociated (2*R) a)(hε:∀i,ε i=1∨ε i= -1)
    (hrs:r+s≤R)(hp:Twisted a ε R r p q)(hu:Twisted a ε R s u v):
    Twisted a ε R (r+s) (p*u) (q*v) := by
  refine ⟨support_mul hp.leftSupport hu.leftSupport (fun _ _ hi hj=>wordRep_add hi hj),
    support_mul hp.rightSupport hu.rightSupport (fun _ _ hi hj=>wordRep_add hi hj),?_⟩
  intro c hc
  rw [coef_mul_full,coef_mul_full,twist_support_eq hε (by omega) hp,
    twist_support_eq hε (by omega) hu,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases he:j+k=wordFreq a c
  · rw [ite_eq_left he,ite_eq_left he]
    obtain ⟨d,hd,hj'⟩:=hp.rightSupport j hj
    obtain ⟨e,he',hk'⟩:=hu.rightSupport k hk
    have hcd:c=d+e:=word_unique hD c (d+e)
      (by have h:=wordOrder_add d e;omega)
      (by simp [hj',hk',he])
    have hp' := hp.coeff d (by omega)
    have hu' := hu.coeff e (by omega)
    rw [hj'] at hp'
    rw [hk'] at hu'
    rw [hp',hu',hcd,wordChar_add hε]
    ring
  · rw [ite_eq_right he,ite_eq_right he,mul_zero]

lemma twist_norm {m R r:ℕ}{a:Fin m→ℕ}{ε:Fin m→ℝ}{p q:Laurent}
    (hε:∀i,ε i=1∨ε i= -1)(hr:r≤R)(h:Twisted a ε R r p q)(j:ℤ):
    ‖coef p j‖=‖coef q j‖ := by
  by_cases hj:j∈supp q
  · obtain ⟨c,hc,hj'⟩:=h.rightSupport j hj
    have he:=h.coeff c (hc.trans hr)
    rw [hj'] at he
    rw [he,norm_mul,wordChar_norm hε,one_mul]
  · have hp:j∉supp p:=by rwa [twist_support_eq hε hr h]
    rw [coef_eq_zero_of_notMem hp,coef_eq_zero_of_notMem hj]

/-- The actual sign bank, with the same scale in each monomial.
Unsigned coefficients use literal positive real amplitudes. -/
def signedBank {m:ℕ}(a:Fin m→ℕ)(ε:Fin m→ℝ)(c:ℝ):Laurent :=
  ∑ i,mono (a i:ℤ) ((c*ε i:ℝ):ℂ)
def unsignedBank {m:ℕ}(a:Fin m→ℕ)(c:ℝ):Laurent :=
  ∑ i,mono (a i:ℤ) (c:ℂ)
def bankSymbol (p:Laurent):Laurent := p*reflect p

lemma unsignedBank_support {m:ℕ}(a:Fin m→ℕ)(c:ℝ):
    HasSupport (unsignedBank a c) (WordRep a 1) := by
  unfold unsignedBank
  apply support_sum_hom
  intro i hi
  exact support_mono _ _ _ (wordRep_letter a i)

lemma signedBank_support {m:ℕ}(a:Fin m→ℕ)(ε:Fin m→ℝ)(c:ℝ):
    HasSupport (signedBank a ε c) (WordRep a 1) := by
  unfold signedBank
  apply support_sum_hom
  intro i hi
  exact support_mono _ _ _ (wordRep_letter a i)

lemma bank_twist {m R:ℕ}{a:Fin m→ℕ}(hD:Dissociated (2*R) a)
    (ε:Fin m→ℝ)(c:ℝ)(hR:1≤R):
    Twisted a ε R 1 (signedBank a ε c) (unsignedBank a c) := by
  refine ⟨signedBank_support a ε c,unsignedBank_support a c,?_⟩
  intro d hd
  unfold signedBank unsignedBank
  rw [coef_sum,coef_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he:(a i:ℤ)=wordFreq a d
  · rw [coef_mono,coef_mono,ite_eq_left he,ite_eq_left he]
    have hd':d=letter i:=word_unique hD d (letter i)
      (by simp;omega) (by simpa using he.symm)
    rw [hd',wordChar_letter,Complex.ofReal_mul,mul_comm]
  · rw [coef_mono,coef_mono,ite_eq_right he,ite_eq_right he,mul_zero]

lemma bank_symbol_twist {m R:ℕ}{a:Fin m→ℕ}(hD:Dissociated (2*R) a)
    (ε:Fin m→ℝ)(hε:∀i,ε i=1∨ε i= -1)(c:ℝ)(hR:2≤R):
    Twisted a ε R 2 (bankSymbol (signedBank a ε c)) (bankSymbol (unsignedBank a c)) := by
  have h:=bank_twist hD ε c (by omega)
  exact twist_mul hD hε hR h (twist_reflect hε h)

lemma homPos_twist {m R:ℕ}{a:Fin m→ℕ}{ε:Fin m→ℝ}{X Y:Laurent}
    (hD:Dissociated (2*R) a)(hε:∀i,ε i=1∨ε i= -1)
    (hXY:Twisted a ε R 2 X Y)(n:ℕ)(hR:2*(n+1)≤R):
    Twisted a ε R (2*(n+1)) (homPos X n) (homPos Y n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [homPos_zero,homPos_zero];simpa using twist_halfNeg hXY
    | succ n =>
      rw [homPos_next,homPos_next]
      apply twist_halfNeg
      apply twist_sum
      intro i hi
      have hp:=ih i.val (by omega) (by omega)
      have hq:=ih (n-i.val) (by omega) (by omega)
      have he:2*(i.val+1)+2*(n-i.val+1)=2*(n+1+1):=by omega
      have h:=twist_mul hD hε (by omega) hp (twist_reflect hε hq)
      rw [he] at h
      exact h

lemma homogeneous_twist {m R:ℕ}{a:Fin m→ℕ}{ε:Fin m→ℝ}{X Y:Laurent}
    (hD:Dissociated (2*R) a)(hε:∀i,ε i=1∨ε i= -1)
    (hXY:Twisted a ε R 2 X Y)(n:ℕ)(hR:2*n≤R):
    Twisted a ε R (2*n) (homogeneous X n) (homogeneous Y n) := by
  cases n with
  | zero => simpa using twist_one ε hD
  | succ n => exact homPos_twist hD hε hXY n hR

#print axioms twist_mul
#print axioms bank_symbol_twist
#print axioms homogeneous_twist
end BaxterNLFT
end
