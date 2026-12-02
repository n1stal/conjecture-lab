module

public import SignedFiniteFast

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
open scoped BigOperators Matrix ComplexOrder
open Finset Complex Matrix
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def xor4 (g h : Fin 4) : Fin 4 := Fin.ofNat 4 (g.val ^^^ h.val)
def hadSign (b g:Fin 4) : ℤ :=
  if b.val=0 then 1 else
  if b.val=1 then (if g.val%2=0 then 1 else -1) else
  if b.val=2 then (if g.val<2 then 1 else -1) else
    (if g.val=0∨g.val=3 then 1 else -1)

theorem had_reconstruct (z:Fin 4→ℂ) (g h:Fin 4) :
    (∑ b:Fin 4, (hadSign b g:ℂ)*(∑ t:Fin 4,(hadSign b t:ℂ)*z t)*(hadSign b h:ℂ))=
      (4:ℂ)*z (xor4 g h) := by
  have hcheck : ∀ g h t : Fin 4,
      (∑ b:Fin 4,hadSign b g*hadSign b t*hadSign b h) =
        if t=xor4 g h then 4 else 0 := by decide +kernel
  have hC (t:Fin 4) : (∑ b:Fin 4,(hadSign b g:ℂ)*(hadSign b t:ℂ)*(hadSign b h:ℂ)) =
      if t=xor4 g h then (4:ℂ) else 0 := by
    have hh := hcheck g h t
    exact_mod_cast hh
  calc
    _ = ∑ t:Fin 4,(∑ b:Fin 4,(hadSign b g:ℂ)*(hadSign b t:ℂ)*(hadSign b h:ℂ))*z t := by
      simp_rw [mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      apply sum_congr rfl
      intro b hb
      ring
    _ = _ := by simp_rw [hC,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

def hadBlock {N:ℕ} (C:Fin N→Fin N→Fin 4→ℂ) (b:Fin 4) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j=>∑ t:Fin 4,(hadSign b t:ℂ)*C i j t

def hadMat {N:ℕ} (C:Fin N→Fin N→Fin 4→ℂ) : Matrix (Fin N×Fin 4) (Fin N×Fin 4) ℂ :=
  fun i j=>C i.1 j.1 (xor4 i.2 j.2)

def hadTransform (N:ℕ) (b:Fin 4) : Matrix (Fin N) (Fin N×Fin 4) ℂ :=
  fun i j=>if i=j.1 then (hadSign b j.2:ℂ) else 0

theorem hadamard_psd {N:ℕ} (C:Fin N→Fin N→Fin 4→ℂ)
    (h:∀b:Fin 4,(hadBlock C b).PosSemidef) :
    (hadMat C).PosSemidef := by
  have hp : (∑b:Fin 4,(hadTransform N b)ᴴ * hadBlock C b * hadTransform N b).PosSemidef :=
    Matrix.posSemidef_sum _ (fun b _=>(h b).conjTranspose_mul_mul_same _)
  have he : (∑b:Fin 4,(hadTransform N b)ᴴ * hadBlock C b * hadTransform N b)=(4:ℝ) • hadMat C := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hadTransform, hadBlock, hadMat, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_ofNat]
    simp [apply_ite, star_intCast, ite_mul]
    exact had_reconstruct (C i.1 j.1) i.2 j.2
  rw [he] at hp
  have hq := hp.smul (show 0≤(1/4:ℝ) by norm_num)
  simpa [smul_smul] using hq

theorem intGram_row_certificate {N K:ℕ} (A:Fin N→Fin N→ℤ)
    (D:ℤ) (hD:0<D) (w:Array ℤ) (G:Array (Array ℤ)) (hw:w.size=K)
    (hGN:G.size=N) (hG:∀i:Fin N,(G[i.val]!).size=K) (hwpos:∀k:Fin K,0≤w.getD k.val 0)
    (h:∀i:Fin N,intGramRow w G i.val=List.ofFn (fun j:Fin N=>D*A i j)) :
    Matrix.PosSemidef (fun i j=> (A i j:ℂ)) := by
  apply gram_certificate D hD (fun k:Fin K=>w.getD k.val 0) (fun k:Fin K=>fun l:Fin N=>(G[l.val]!).getD k.val 0) hwpos
  intro i j
  have he := h i
  rw [intGramRow_eq w G hw hGN hG i] at he
  have hval := congrArg (fun l:List ℤ=>l.getD j.val 0) he
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_true, Option.getD_some] at hval
  exact_mod_cast hval.symm

end
end Pancake
