module
public import UnitRidge
@[expose] public section
namespace DouaiSharp
open Finset
theorem greedy_tail_product {d:ℕ}(k:ℕ)(b:ℕ→ℝ)(u:ℕ→Fin d→ℤ)
    (ht:pref b (k+2)=1)(hb:∀j,pref (fun i=>b i*(u i j:ℝ)) (k+2)=0)
    (hp:∀ i < k,b i=term i)(ha:0<b k)(hc:0<b (k+1))
    (hu:u k≠u (k+1))(hg:∀i∈({k,k+1}:Finset ℕ),∃q:ℕ,b i=1/(q:ℝ)):
    1/(den k:ℝ)^2 ≤ b k*b (k+1)*(latticeLength (u k) (u (k+1)):ℝ)^2 := by
  let L:=latticeLength (u k) (u (k+1))
  have hz:=greedy_balance_tail k b u ht hb hp
  have Kpos:0<(den k:ℝ):=by exact_mod_cast den_pos k
  have hmass:pref b k=1-1/(den k:ℝ):=by
    rw [←term_pref]; exact sum_congr rfl fun i hi=>hp i (mem_range.mp hi)
  rw [pref_succ,pref_succ,hmass] at ht
  have ht':(den k:ℝ)*b k+(den k:ℝ)*b (k+1)=1:=by field_simp at ht;linarith
  have hz':∀j,∃m:ℤ,(den k:ℝ)*b (k+1)*((u k j:ℝ)-(u (k+1) j:ℝ))=m:=by
    intro j;obtain ⟨m,hm⟩:=hz j
    refine ⟨u k j-u (k+1) j-m,?_⟩
    push_cast;linarith only [hm,congrArg (fun x:ℝ=>x*((u k j:ℝ)-(u (k+1) j:ℝ))) ht']
  have aux (i:ℕ)(hi:i∈({k,k+1}:Finset ℕ))(hbi:0<b i)
      (hx:∀j,∃m:ℤ,(den k:ℝ)*b i*((u k j:ℝ)-(u (k+1) j:ℝ))=m):
      1/(den k:ℝ)≤b i*(L:ℝ):=by
    obtain ⟨q,hq⟩:=hg i hi
    have hqp:q≠0:=by rintro rfl; simp [hq] at hbi
    have hqr:0<(q:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hqp
    have hzq:∀j,∃m:ℤ,((den k:ℝ)/q)*((u k j:ℝ)-(u (k+1) j:ℝ))=m:=by
      intro j;obtain ⟨m,hm⟩:=hx j;refine ⟨m,?_⟩;rw [hq] at hm; simpa [div_eq_mul_inv] using hm
    have hh:=scaled_tail_length (u k) (u (k+1)) (den k) q (den_pos k) hu hzq (Nat.pos_of_ne_zero hqp)
    rw [hq]
    change (q:ℝ) ≤ (den k:ℝ)*(L:ℝ) at hh
    field_simp;linarith
  have h1:=aux k (by simp) ha hz
  have h2:=aux (k+1) (by simp) hc hz'
  have mult:=mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  dsimp [L] at mult
  rw [←one_div_pow]
  simpa only [one_div, sq, mul_assoc, mul_left_comm, mul_comm, mul_inv_rev] using mult
#print axioms greedy_tail_product
end DouaiSharp
