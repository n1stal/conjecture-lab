module

public import SignedFiniteBase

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
set_option maxHeartbeats 5000000

def intGramDot (w x y : Array ℤ) : ℤ :=
  (w.toList.zipWith (fun a z => if z=0 then 0 else a*z)
    (x.toList.zipWith (·*·) y.toList)).sum

theorem intGramDot_eq {K:ℕ} (w x y:Array ℤ) (hw:w.size=K) (hx:x.size=K) (hy:y.size=K) :
    intGramDot w x y=∑ k:Fin K,w.getD k.val 0*x.getD k.val 0*y.getD k.val 0 := by
  unfold intGramDot
  rw [←List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hw,hx,hy]
  · intro i hi1 hi2
    have h : i<K := by simpa using hi2
    have hw' : i<w.size := by omega
    have hx' : i<x.size := by omega
    have hy' : i<y.size := by omega
    simp only [List.getElem_zipWith,List.getElem_ofFn,Array.getElem_toList]
    rw [←Array.getElem_eq_getD (h:=hw') 0,←Array.getElem_eq_getD (h:=hx') 0,←Array.getElem_eq_getD (h:=hy') 0]
    split_ifs with hz
    · rw [mul_assoc,hz,mul_zero]
    · ring

def intGramRow (w:Array ℤ) (G:Array (Array ℤ)) (i:ℕ) : List ℤ :=
  G.toList.map (intGramDot w (G[i]!))

theorem intGramRow_eq {K N:ℕ} (w:Array ℤ) (G:Array (Array ℤ)) (hw:w.size=K)
    (hN:G.size=N) (hG:∀i:Fin N,(G[i.val]!).size=K) (i:Fin N) :
    intGramRow w G i.val=List.ofFn (fun j:Fin N =>
       intGram (fun k:Fin K => w.getD k.val 0) (fun k:Fin K => fun l:Fin N => (G[l.val]!).getD k.val 0) i j) := by
  unfold intGramRow
  apply List.ext_getElem
  · simp [hN]
  · intro j hj hj'
    have h : j<N := by simpa using hj'
    have hGj : j<G.size := by omega
    simp only [List.getElem_map,Array.getElem_toList,List.getElem_ofFn]
    have he : G[j] = G[j]! := by
      rw [Array.getElem!_eq_getD]
      exact Array.getElem_eq_getD _
    rw [he]
    exact intGramDot_eq w (G[i.val]!) (G[j]!) hw (hG i) (hG ⟨j,h⟩)

def neighborMat (fl:Fin N→Fin n→Fin N) (a:Fin N→Fin n→ℤ) (i j:Fin N) : ℤ :=
  (if i=j then (n:ℤ)-1 else 0) - ∑ k:Fin n,if j=fl i k then a i k else 0

theorem signedIntMatrix_neighbor (t:Fin N→Fin n→Fin n) (ht:Function.Injective t) (q:ℕ)
    (fl:Fin N→Fin n→Fin N) (a:Fin N→Fin n→ℤ)
    (hf:∀i k l,t (fl i k) l=reverseAt k (t i l))
    (ha:∀i k,a i k=if (∑ l:Fin n,if (t i l).val≤k.val then canonCharge q l else 0)=0 then 1 else -1)
    (i j:Fin N) : signedIntMatrix t q i j=neighborMat fl a i j := by
  unfold signedIntMatrix neighborMat
  have he (k:Fin n) : (∀l:Fin n,t j l=reverseAt k (t i l)) ↔ j=fl i k := by
    constructor
    · intro h
      apply ht
      funext l
      rw [hf]
      exact h l
    · intro h
      rw [h]
      exact hf i k
  simp only [he,←ha,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  split_ifs <;> ring

theorem rowCheck_certificate {K N n:ℕ} (t:Fin N→Fin n→Fin n) (ht:∀i,Function.Bijective (t i))
    (hi:Function.Injective t) (hN:N=n.factorial) (q:ℕ)
    (fl:Fin N→Fin n→Fin N) (a:Fin N→Fin n→ℤ)
    (hf:∀i k l,t (fl i k) l=reverseAt k (t i l))
    (ha:∀i k,a i k=if (∑ l:Fin n,if (t i l).val≤k.val then canonCharge q l else 0)=0 then 1 else -1)
    (D:ℤ) (hD:0<D) (w:Array ℤ) (G:Array (Array ℤ)) (hw:w.size=K)
    (hGN:G.size=N) (hG:∀i:Fin N,(G[i.val]!).size=K) (hwpos:∀k:Fin K,0≤w.getD k.val 0)
    (h:∀i:Fin N,intGramRow w G i.val=List.ofFn (fun j:Fin N=>D*neighborMat fl a i j)) :
    (sectorMatrix (canonCharge (n:=n) q)-1).PosSemidef := by
  apply signedInt_certificate t ht hi hN q D hD (fun k:Fin K=>w.getD k.val 0) (fun k:Fin K=>fun l:Fin N=>(G[l.val]!).getD k.val 0) hwpos
  intro i j
  rw [signedIntMatrix_neighbor t hi q fl a hf ha]
  have he := h i
  rw [intGramRow_eq w G hw hGN hG i] at he
  have hval := congrArg (fun l:List ℤ=>l.getD j.val 0) he
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_true, Option.getD_some] using hval.symm

end Pancake
