module
public import LiftModel
public import ProbUnion
@[expose] public section
open scoped BigOperators
namespace JiangPolyanskii
noncomputable section
variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

theorem uniformProb_empty {Ω:Type*} [Fintype Ω] (P:Ω→Prop) (h:∀x,¬P x) :
    uniformProb Ω P=0 := by
  classical
  rw [uniformProb_eq_card]
  have he:IsEmpty {x:Ω // P x}:=⟨fun x=>h x.val x.property⟩
  simp

def srcSet {N:ℕ} (e:I→E) (x:I→Fin N) (j:E) : Finset (Fin N) :=
  (Finset.univ.filter fun i=>e i=j).image x

omit [DecidableEq I] [Fintype E] in
lemma srcSet_card {N:ℕ} (e:I→E)(x:I→Fin N)
    (hinj:Function.Injective (fun i=>(e i,x i))) (j:E) :
    (srcSet e x j).card=(Finset.univ.filter fun i=>e i=j).card := by
  apply Finset.card_image_iff.mpr
  intro i hi i' hi' he
  have h1: e i=j:=(Finset.mem_filter.mp hi).2
  have h2:e i'=j:=(Finset.mem_filter.mp hi').2
  exact hinj (Prod.ext (h1.trans h2.symm) he)

omit [DecidableEq I] in
lemma srcSet_sum {N:ℕ} (e:I→E)(x:I→Fin N)
    (hinj:Function.Injective (fun i=>(e i,x i))) :
    ∑ j,(srcSet e x j).card=Fintype.card I := by
  simp_rw [srcSet_card _ _ hinj]
  simpa only [Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ) (f:=e)
      (fun _ _=>Finset.mem_univ _)).symm

omit [DecidableEq I] [Fintype E] in
lemma srcSet_card_le {N:ℕ} (e:I→E)(x:I→Fin N)(j:E) :
    (srcSet e x j).card≤Fintype.card I := by
  exact Finset.card_image_le.trans (Finset.card_le_univ _)

omit [DecidableEq I] in
theorem pattern_prob {N:ℕ} (e:I→E)(x y:I→Fin N)
    (hinj:Function.Injective (fun i=>(e i,x i,y i)))
    (hN:0<N) (hsmall:2*Fintype.card I≤N) :
    uniformProb (E→Equiv.Perm (Fin N)) (fun σ=>∀i,σ (e i) (x i)=y i)
      ≤ (2/(N:ℝ))^(Fintype.card I) := by
  classical
  by_cases h:∃σ:E→Equiv.Perm (Fin N),∀i,σ (e i) (x i)=y i
  · obtain ⟨τ,hτ⟩:=h
    have hinj2:Function.Injective (fun i=>(e i,x i)) := by
      intro i j h
      have he:e i=e j:=congrArg Prod.fst h
      have hx:x i=x j:=congrArg Prod.snd h
      have hy:y i=y j:=by rw [←hτ i,←hτ j,he,hx]
      exact hinj (Prod.ext he (Prod.ext hx hy))
    let P (j:E)(f:Equiv.Perm (Fin N)):Prop:=∀a:srcSet e x j,f a=τ j a
    have hmono:uniformProb (E→Equiv.Perm (Fin N)) (fun σ=>∀i,σ (e i) (x i)=y i)
        ≤ uniformProb (E→Equiv.Perm (Fin N)) (fun σ=>∀j,P j (σ j)) := by
      apply uniformProb_mono
      intro σ hσ j a
      obtain ⟨i,hi,hx⟩:=Finset.mem_image.mp a.property
      have he:e i=j:=(Finset.mem_filter.mp hi).2
      change σ j a.val=τ j a.val
      rw [←hx,←he,hσ i,hτ i]
    apply hmono.trans
    rw [prob_pi_restrictions]
    calc
      _ ≤ ∏ j,(2/(N:ℝ))^(srcSet e x j).card := by
        apply Finset.prod_le_prod₀
        · intro j _;exact uniformProb_nonneg _
        · intro j _
          apply (perm_prescribed_prob (srcSet e x j) (fun a=>τ j a)).trans
          rw [Fintype.card_fin]
          apply pow_le_pow_left₀ (by positivity)
          have hcard:=srcSet_card_le e x j
          have hn:(srcSet e x j).card≤N:=by omega
          have hden:0<((N-(srcSet e x j).card+1:ℕ):ℝ):=by positivity
          have hNR:(0:ℝ)<N:=by exact_mod_cast hN
          apply (div_le_div_iff₀ hden hNR).2
          push_cast [Nat.cast_sub hn]
          have hh:(2*(srcSet e x j).card:ℕ)≤N:=by omega
          have hhR:(2:ℝ)*(srcSet e x j).card≤N:=by exact_mod_cast hh
          linarith
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum,srcSet_sum e x hinj2]
  · rw [uniformProb_empty _ (fun σ hs=>h ⟨σ,hs⟩)]
    positivity

end
end JiangPolyanskii
