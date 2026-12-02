module
public import RandomKernel
public import Axes
@[expose] public section
namespace BinaryMW
open Finset Matrix Module Submodule Classical
noncomputable section
variable {E V:Type*} [hE:Fintype E] [hD:DecidableEq E] [hV:Fintype V] [hNV:Nonempty V]

def restrictEquiv (S:Finset E) : (E→V)≃((↥S→V)×(↥Sᶜ→V)) where
  toFun f:=(fun e=>f e.val,fun e=>f e.val)
  invFun p:=fun e=>if h:e∈S then p.1 ⟨e,h⟩ else p.2 ⟨e,Finset.mem_compl.mpr h⟩
  left_inv f:=by funext e; by_cases h:e∈S <;> simp [h]
  right_inv p:=by
    apply Prod.ext
    · funext e; simp [e.property]
    · funext e; simp [Finset.mem_compl.mp e.property]

theorem avg_restrict (S:Finset E) (g:(↥S→V)→ℝ) :
    avg (fun f:E→V=>g (f∘Subtype.val))=avg g := by
  unfold avg
  rw [Fintype.card_congr (restrictEquiv (V:=V) S)]
  have hs:(∑ f:E→V,g (f∘Subtype.val))=∑ p:(↥S→V)×(↥Sᶜ→V),g p.1:=by
    apply Fintype.sum_equiv (restrictEquiv S)
    intro f;rfl
  rw [hs,Fintype.sum_prod_type]
  simp only [Finset.sum_const,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  rw [←Finset.mul_sum]
  have h0:(Fintype.card (↥Sᶜ→V):ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp
  simp only [Finset.card_univ]
  ring

variable {n r:ℕ}

def colMatrix {E:Type*} (A:E→Fin r→F) : Matrix (Fin r) E F:=fun i e=>A e i
def colMatrixEquiv (S:Finset (Fin n)) : (↥S→Fin r→F)≃Matrix (Fin r) ↥S F:=
  ⟨colMatrix,fun A e i=>A i e,fun _=>rfl,fun _=>rfl⟩

theorem rk_eq_matrix (A:Columns n r) (S:Finset (Fin n)) :
    rk A S=(colMatrix (A∘(Subtype.val:↥S→Fin n))).rank := by
  rw [rk,Matrix.rank_eq_finrank_span_cols]
  have he : A '' (S:Set (Fin n))=Set.range (colMatrix (A∘(Subtype.val:↥S→Fin n))).col:=by
    ext v
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨⟨e,he⟩,rfl⟩
    · rintro ⟨e,rfl⟩
      exact ⟨e.val,e.property,rfl⟩
  rw [he]

theorem avg_deficit_subset (S:Finset (Fin n)) :
    avg (fun A:Columns n r=>(2:ℝ)^(min r S.card-rk A S))≤2 := by
  have he:(fun A:Columns n r=>(2:ℝ)^(min r S.card-rk A S)) =
      fun A=> (fun B:↥S→Fin r→F=>(2:ℝ)^(min r S.card-(colMatrix B).rank)) (A∘Subtype.val):=by funext A;rw [rk_eq_matrix]
  rw [he,avg_restrict S (fun B:↥S→Fin r→F=>(2:ℝ)^(min r S.card-(colMatrix B).rank))]
  unfold avg
  rw [Fintype.card_congr (colMatrixEquiv (r:=r) S)]
  have hs:(∑ B:↥S→Fin r→F,(2:ℝ)^(min r S.card-(colMatrix B).rank)) =
      ∑ M:Matrix (Fin r) ↥S F,(2:ℝ)^(min r S.card-M.rank):=by
    apply Fintype.sum_equiv (colMatrixEquiv S)
    intro B;rfl
  rw [hs]
  simpa only [avg,Fintype.card_fin,Fintype.card_coe] using (expected_deficit (R:=Fin r) (C:=↥S))
#print axioms avg_deficit_subset
end
end BinaryMW
