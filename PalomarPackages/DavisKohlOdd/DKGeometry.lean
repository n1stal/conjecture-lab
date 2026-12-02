module
public import DKSource
@[expose] public section
namespace DK
open Finset BigOperators
instance generatorFintype (N:ℕ) : Fintype (Generator N) := by
  unfold Generator
  infer_instance
def stableFeasible {N:ℕ} (t:ℝ) (x:Fin N→ℝ) : Prop :=
  ∃ w:StableSets N→ℝ, (∀ S,0≤w S) ∧ (∑ S,w S)=t ∧
    ∀ i,x i=∑ S,w S*ind S.1 i
lemma generator_sum {N:ℕ} (w:Generator N→ℝ) :
    (∑ g,w g)=w (.inl ())+(∑ i:Fin N,w (.inr (.inl i)))+
      (∑ i:Fin N,w (.inr (.inr i))) := by
  have he:=Fintype.sum_sum_type (fun g:Unit ⊕ (Fin N ⊕ Fin N)=>w g)
  change (∑ g:Generator N,w g)=_ at he
  rw [he]
  have h1:=Fintype.sum_sum_type (fun g:Fin N ⊕ Fin N=>w (.inr g))
  rw [h1]
  simp [add_assoc]
lemma ind_pair {N:ℕ} (hN:4≤N) (i j:Fin N) :
    ind {i,nxt i} j=(if i=j then 1 else 0)+(if nxt i=j then 1 else 0) := by
  by_cases h:i=j
  · subst j
    simp [ind,nxt_ne hN i]
  · by_cases h':nxt i=j
    · subst j
      simp [ind,h,Ne.symm h]
    · simp [ind,h,h',Ne.symm h,Ne.symm h']
lemma generator_coord {N:ℕ} (hN:4≤N) (w:Generator N→ℝ) (j:Fin N) :
    (∑ g,w g*ind (generatorMap g).1 j)=
      w (.inr (.inr (prv j)))+w (.inr (.inr j))+w (.inr (.inl j)) := by
  rw [generator_sum]
  change w (.inl ()) * ind ∅ j +
    (∑ i:Fin N,w (.inr (.inl i))*ind {i} j) +
    (∑ i:Fin N,w (.inr (.inr i))*ind {i,nxt i} j)=_
  have hsingle:(∑ i:Fin N,w (.inr (.inl i))*ind {i} j)=w (.inr (.inl j)):=by
    simp [ind,mul_ite]
  have hpair:(∑ i:Fin N,w (.inr (.inr i))*ind {i,nxt i} j)=
      w (.inr (.inr j))+w (.inr (.inr (prv j))):=by
    simp only [ind_pair hN,mul_add,sum_add_distrib]
    congr 1
    · simp [mul_ite]
    · have h:=sum_prv (fun i:Fin N=>w (.inr (.inr i))*(if nxt i=j then 1 else 0))
      rw [←h]
      simp only [nxt_prv]
      simp [mul_ite]
  rw [hsingle,hpair]
  simp [ind]
  ring
noncomputable def weights {N:ℕ} (t:ℝ) (a b:Fin N→ℝ) : Generator N→ℝ
  | .inl _=>t-∑ i,(a i+b i)
  | .inr (.inl i)=>b i
  | .inr (.inr i)=>a i
theorem stableFeasible_iff {N:ℕ} (hN:4≤N) (t:ℝ) (x:Fin N→ℝ) :
    stableFeasible t x ↔ feasible t x := by
  let eqv:=generatorEquiv hN
  constructor
  · intro ⟨w,hw,hs,hx⟩
    let u:=fun g=>w (eqv g)
    let a:=fun i:Fin N=>u (.inr (.inr i))
    let b:=fun i:Fin N=>u (.inr (.inl i))
    have hu:∀ g,0≤u g:=fun g=>hw _
    have hsum:(∑ g,u g)=t:=(eqv.sum_comp w).trans hs
    refine ⟨a,b,fun i=>⟨hu _,hu _⟩,?_,?_⟩
    · intro i
      have hh:=eqv.sum_comp (fun S:StableSets N=>w S*ind S.1 i)
      change (∑ g,u g*ind (generatorMap g).1 i)=∑ S,w S*ind S.1 i at hh
      rw [hx i,←hh,generator_coord hN]
    · rw [generator_sum] at hsum
      change u (.inl ())+(∑ i,b i)+(∑ i,a i)=t at hsum
      rw [sum_add_distrib]
      linarith [hu (.inl ())]
  · intro ⟨a,b,hab,hx,hs⟩
    let u:=weights t a b
    let w:=fun S=>u (eqv.symm S)
    have hu:∀ g:Generator N,0≤u g:=by
      intro g
      cases g with
      | inl g=>exact sub_nonneg.mpr hs
      | inr g=>cases g with
        | inl i=>exact (hab i).2
        | inr i=>exact (hab i).1
    have hsum:(∑ g,u g)=t:=by
      rw [generator_sum]
      dsimp [u,weights]
      rw [sum_add_distrib]
      ring
    refine ⟨w,fun S=>hu _,?_,?_⟩
    · exact (eqv.symm.sum_comp u).trans hsum
    · intro i
      have hh:=eqv.sum_comp (fun S:StableSets N=>w S*ind S.1 i)
      have he:∀ g:Generator N,w (eqv g)=u g:=by
        intro g
        dsimp [w]
        rw [Equiv.symm_apply_apply]
      have hh':(∑ g,u g*ind (generatorMap g).1 i)=(∑ S,w S*ind S.1 i):=by
        change (∑ g,w (eqv g)*ind (generatorMap g).1 i)=(∑ S,w S*ind S.1 i) at hh
        simpa only [he] using hh
      rw [←hh',generator_coord hN,hx i]
      rfl
#print axioms stableFeasible_iff
end DK
