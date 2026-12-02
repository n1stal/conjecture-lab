module
public import PatternProb
@[expose] public section
namespace JiangPolyanskii
open scoped BigOperators
noncomputable section
variable {E:Type*} [Fintype E] [DecidableEq E]
variable {N:ℕ}

theorem joint_hits (J:Finset (E×Fin N)) (B:E→Finset (Fin N)) (hN:0<N) :
    uniformProb (E→Equiv.Perm (Fin N)) (fun σ=>∀q∈J,σ q.1 q.2∈B q.1) ≤
      ∏ q∈J,((B q.1).card:ℝ)/N := by
  classical
  let A (e:E) := (J.filter fun q=>q.1=e).image Prod.snd
  have hcard (e:E) : (A e).card=(J.filter fun q=>q.1=e).card := by
    apply Finset.card_image_iff.mpr
    intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
  let P (e:E) (f:Equiv.Perm (Fin N)) := ∀x∈A e,f x∈B e
  have hmono : uniformProb (E→Equiv.Perm (Fin N)) (fun σ=>∀q∈J,σ q.1 q.2∈B q.1) ≤
      uniformProb (E→Equiv.Perm (Fin N)) (fun σ=>∀e,P e (σ e)) := by
    apply uniformProb_mono
    intro σ hσ e x hx
    obtain ⟨q,hq,hxq⟩:=Finset.mem_image.mp hx
    obtain ⟨hqJ,hqe⟩:=Finset.mem_filter.mp hq
    rw [←hxq,←hqe]
    exact hσ q hqJ
  apply hmono.trans
  rw [prob_pi_restrictions]
  calc
    _ ≤ ∏ e,(((B e).card:ℝ)/N)^(A e).card := by
      apply Finset.prod_le_prod₀
      · intro e _;exact uniformProb_nonneg _
      · intro e _
        simpa only [Fintype.card_fin] using perm_hits_prob (A e) (B e) (by simpa using hN)
    _ = _ := by
      simp_rw [hcard,←Finset.prod_const]
      exact Finset.prod_fiberwise' J Prod.fst (fun e=>((B e).card:ℝ)/N)

#print axioms joint_hits
end
end JiangPolyanskii
