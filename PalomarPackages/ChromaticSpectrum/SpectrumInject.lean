module
public import GoodPrimes
public import Mathlib.SetTheory.Cardinal.NatCard
@[expose] public section
namespace ChromaticSpectrum
open scoped BigOperators

theorem prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] (p : ℕ) (hp : p.Prime)
    (S : Finset ι) (f : ι→ℕ) (h : p∣∏i∈S,f i) : ∃i∈S,p∣f i := by
  induction S using Finset.induction_on with
  | empty => simp [hp.ne_one] at h
  | insert a S ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1|h2
    · exact ⟨a,Finset.mem_insert_self _ _,h1⟩
    · obtain ⟨i,hi,hi'⟩ := ih h2
      exact ⟨i,Finset.mem_insert_of_mem hi,hi'⟩

theorem product_injective {k L : ℕ} (p : Fin k×Fin L→ℕ)
    (hp : ∀i,(p i).Prime) (hinj : Function.Injective p) :
    Function.Injective (fun f : Fin k→Fin L => ∏i:Fin k,p (i,f i)) := by
  intro f g he
  change (∏ i:Fin k,p (i,f i))=(∏ i:Fin k,p (i,g i)) at he
  funext i
  have hdiv : p (i,f i) ∣ ∏j:Fin k,p (j,f j) := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [he] at hdiv
  obtain ⟨j,_,hj⟩ := prime_dvd_finset_prod (p (i,f i)) (hp _) Finset.univ (fun j=>p (j,g j)) hdiv
  have heq : p (i,f i)=p (j,g j) := (Nat.dvd_prime_two_le (hp _) (hp _).two_le).mp hj
  have h := hinj heq
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change i=j at h1
  change f i=g j at h2
  simpa [h1] using h2

theorem spectrum_from_prime_pool (r d L w : ℕ) (hr : d+2≤r) (hd : 1≤d)
    (hpool : r^2*L≤(goodPrimes r d).card) :
    L^(r^2)≤spectrumCard (3*r^2+w) d := by
  classical
  let k := r^2
  have hcard : Fintype.card (Fin k × Fin L)≤Fintype.card ↥(goodPrimes r d) := by
    simpa [k,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using hpool
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let p : Fin k×Fin L→ℕ := fun i=>(e i).val
  have hp : ∀i,(p i).Prime := fun i => (mem_goodPrimes.mp (e i).property).1.2
  have hi : Function.Injective p := fun a b h=>e.injective (Subtype.ext h)
  have hreal (a : Fin k×Fin L) : ∃A B : Finset (Fin k),pairValue d A B=p a :=
    good_prime_realized hr hd (e a).property
  let A (a : Fin k×Fin L) := Classical.choose (hreal a)
  let B (a : Fin k×Fin L) := Classical.choose (Classical.choose_spec (hreal a))
  have hval (a : Fin k×Fin L) : pairValue d (A a) (B a)=p a :=
    Classical.choose_spec (Classical.choose_spec (hreal a))
  let N (f : Fin k→Fin L) : Neighborhoods k k := fun i b => if b then B (i,f i) else A (i,f i)
  have hv (f : Fin k→Fin L) (i : Fin k) :
      pairValue d (N f i false) (N f i true)=p (i,f i) := by simp [N,hval]
  have hnum : k+2*k+w=3*r^2+w := by dsimp [k]; omega
  let F : (Fin k→Fin L) → ↥(spectrum (3*r^2+w) d) := fun f =>
    ⟨(gadgetPoly w (N f)).eval (-(d:ℝ)),by rw [←hnum]; exact gadget_spectrum w d (N f)⟩
  have hFinj : Function.Injective F := by
    intro f g he
    have he' := congrArg Subtype.val he
    change (gadgetPoly w (N f)).eval (-(d:ℝ))=(gadgetPoly w (N g)).eval (-(d:ℝ)) at he'
    rw [gadget_negative,gadget_negative] at he'
    simp_rw [hv] at he'
    have hneg : -(d:ℝ)<0 := by exact neg_neg_of_pos (by exact_mod_cast (show 0<d by omega))
    have h0 : (completePoly k).eval (-(d:ℝ))≠0 := complete_nonzero k _ hneg
    have h1 : (-(d:ℝ))^w≠0 := pow_ne_zero _ hneg.ne
    have hEq := mul_left_cancel₀ h0 (mul_right_cancel₀ h1 he')
    apply product_injective p hp hi
    exact_mod_cast hEq
  have hfinite : Finite ↥(spectrum (3*r^2+w) d) := spectrum_finite _ _
  have hle := @Finite.card_le_of_embedding (Fin k→Fin L) ↥(spectrum (3*r^2+w) d) hfinite ⟨F,hFinj⟩
  simpa [spectrumCard,Nat.card_fun,Nat.card_fin,k] using hle

end ChromaticSpectrum
