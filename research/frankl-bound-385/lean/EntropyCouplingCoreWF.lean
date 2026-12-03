import EntropyIndependentWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

def attachLaw (P:Law A) (K:A→Law B):Law (A×B) :=
  ⟨fun ab=>P.mass ab.1*(K ab.1).mass ab.2,
   fun ab=>mul_nonneg (P.nonneg _) ((K _).nonneg _),
   by rw [Fintype.sum_prod_type]; simp [←Finset.mul_sum,Law.total]⟩

@[simp] theorem attach_left (P:Law A) (K:A→Law B) : leftMarg (attachLaw P K)=P := by
  apply Law.ext_mass
  funext a
  simp [leftMarg,attachLaw,←Finset.mul_sum,Law.total]

def mixLaw (W:Law I) (K:I→Law A):Law A :=
  ⟨fun a=>∑ i,W.mass i*(K i).mass a,
    fun a=>Finset.sum_nonneg (fun i _=>mul_nonneg (W.nonneg i) ((K i).nonneg a)),
    by rw [Finset.sum_comm]; simp [←Finset.mul_sum,Law.total]⟩

def uniformLaw (A:Type*) [Fintype A] [Nonempty A] : Law A :=
  ⟨fun _=>1/(Fintype.card A:ℝ), fun _=>by positivity,
    by simp [div_eq_mul_inv,show (Fintype.card A:ℝ)≠0 by exact_mod_cast Fintype.card_ne_zero]⟩

theorem H_uniformLaw (A:Type*) [Fintype A] [Nonempty A] :
    H (uniformLaw A)=Real.log (Fintype.card A) := by
  have hn:(Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold H Hmass uniformLaw
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold Real.negMulLog
  rw [one_div,Real.log_inv]
  field_simp

def bern (p:ℝ) (hp:0≤p) (hp':p≤1):Law Bool :=
  ⟨fun b=>if b then 1-p else p,
   fun b=>by cases b <;> simp [hp,hp'],
   by simp⟩

@[simp] theorem bern_false (p:ℝ) (hp:0≤p) (hp':p≤1) : (bern p hp hp').mass false=p:=rfl
@[simp] theorem bern_true (p:ℝ) (hp:0≤p) (hp':p≤1) : (bern p hp hp').mass true=1-p:=rfl

def equalMixture (K:Bool→Law A):Law A := mixLaw (uniformLaw Bool) K

theorem equalMixture_mass (K:Bool→Law A) (a:A) :
    (equalMixture K).mass a=((K false).mass a+(K true).mass a)/2 := by
  simp [equalMixture,mixLaw,uniformLaw]
  ring

/-- Shared-fresh-sign kernel extension: conditional on the sign,
the two local transitions are independent. -/
def extendKernel (K:Bool→A→Law B) (aa:A×A):Law (B×B) :=
  equalMixture (fun σ=>independent (K σ aa.1) (K σ aa.2))

def extendPair (R:Law (A×A)) (K:Bool→A→Law B):Law ((A×B)×(A×B)) :=
  push (attachLaw R (extendKernel K)) (fun ab=>((ab.1.1,ab.2.1),(ab.1.2,ab.2.2)))

theorem extendPair_mass (R:Law (A×A)) (K:Bool→A→Law B) (a a':A) (b b':B) :
    (extendPair R K).mass ((a,b),(a',b')) =
      R.mass (a,a') * (((K false a).mass b*(K false a').mass b'
                      +(K true a).mass b*(K true a').mass b')/2) := by
  let f:((A×A)×(B×B))→((A×B)×(A×B)) :=
    fun ab=>((ab.1.1,ab.2.1),(ab.1.2,ab.2.2))
  have hf:Function.Injective f := by
    rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ ⟨⟨x',y'⟩,⟨z',w'⟩⟩ h
    simp [f,Prod.mk.injEq] at h
    rcases h with ⟨⟨hx,hz⟩,⟨hy,hw⟩⟩
    subst x'; subst y'; subst z'; subst w'; rfl
  unfold extendPair
  change pushMass (attachLaw R (extendKernel K)).mass f (f ((a,a'),(b,b')))=_
  rw [pushMass_at_inj _ hf]
  simp only [attachLaw,extendKernel,equalMixture_mass,independent]

theorem extendPair_prefix (R:Law (A×A)) (K:Bool→A→Law B) :
    push (extendPair R K) (fun aa=>(aa.1.1,aa.2.1))=R := by
  unfold extendPair
  rw [push_comp]
  change push (attachLaw R (extendKernel K)) Prod.fst=R
  rw [←leftMarg_eq_push,attach_left]

theorem extendPair_left (R:Law (A×A)) (K:Bool→A→Law B) :
    leftMarg (extendPair R K)=attachLaw (leftMarg R) (fun a=>equalMixture (fun σ=>K σ a)) := by
  apply Law.ext_mass
  funext ab
  obtain ⟨a,b⟩:=ab
  simp only [leftMarg,Fintype.sum_prod_type,attachLaw,extendPair_mass,equalMixture_mass]
  calc
    (∑ a',∑ b', R.mass (a,a') * (((K false a).mass b*(K false a').mass b'
                      +(K true a).mass b*(K true a').mass b')/2)) =
      ∑ a', R.mass (a,a')*(((K false a).mass b+(K true a).mass b)/2) := by
        apply Finset.sum_congr rfl
        intro a' _
        rw [←Finset.mul_sum]
        simp_rw [div_eq_mul_inv]
        rw [←Finset.sum_mul,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Law.total,Law.total]
        simp
    _ = _ := by rw [Finset.sum_mul]

-- Mixture-of-i.i.d. representation. To avoid universe bookkeeping, all
-- history alphabets and sign-index alphabets here are ordinary types.
def CID {A:Type} [Fintype A] (R:Law (A×A)) : Prop :=
  ∃ (J:Type) (_:Fintype J) (W:Law J) (Q:J→Law A),
    ∀ a b, R.mass (a,b)=∑ j,W.mass j*(Q j).mass a*(Q j).mass b

theorem CID_independent {A:Type} [Fintype A] (P:Law A) : CID (independent P P) := by
  refine ⟨Unit,inferInstance,uniformLaw Unit,fun _=>P,?_⟩
  intro a b
  simp [independent,uniformLaw]

/-- Exact mixture of i.i.d. prefix rows is preserved by fresh shared sign. -/
theorem CID_extend {A B:Type} [Fintype A] [Fintype B] (R:Law (A×A))
    (K:Bool→A→Law B) (hR:CID R) : CID (extendPair R K) := by
  obtain ⟨J,hJ,W,Q,hR⟩:=hR
  let : Fintype J := hJ
  refine ⟨J×Bool,inferInstance,independent W (uniformLaw Bool),
    fun jσ=>attachLaw (Q jσ.1) (K jσ.2),?_⟩
  rintro ⟨a,b⟩ ⟨a',b'⟩
  rw [extendPair_mass,hR,Fintype.sum_prod_type]
  simp only [independent,uniformLaw,Fintype.card_bool,Nat.cast_ofNat,attachLaw,Fintype.sum_bool]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms CID_extend
end FranklEntropy
