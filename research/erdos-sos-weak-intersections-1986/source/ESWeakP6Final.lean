module
public import ESWeakP6Link
public import ESWeakP6Colour

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

/-- The conjectural identification in Erdős--Sós (1986), Problem 6,
is false in every rank at least three, for every n≥r+8. A genuine
clique-free hypergraph is strictly larger than *any* baseline host. -/
theorem problem6_clique_guess_false (r n:ℕ) (hr:3≤r) (hn:r+8≤n):
    ∃ H:Finset (Finset (Fin n)),Uniform r H∧HyperCliqueFree r (r+2) H∧
      ∀ B:Finset (Finset (Fin n)),Uniform r B→WeakBaseline r B→B.card<H.card:=by
  classical
  obtain ⟨C,hC⟩:=exists_large_orderedColour (n:=n) hr (by omega)
  refine ⟨orderedColourGraph r C,orderedColour_uniform C,orderedColour_cliqueFree hr C,?_⟩
  intro B hu hb
  let m:=n-(r-2)
  let A:=n.choose (r-2)
  let R:=r.choose (r-2)
  let Q:=n.choose r
  have hm:10≤m:=by dsimp [m];omega
  have hA:0<A:=Nat.choose_pos (by omega)
  have hident:Q*R=A*m.choose 2:=by
    unfold Q R A m
    simpa [show r-(r-2)=2 by omega] using (Nat.choose_mul (n:=n) (k:=r) (s:=r-2) (by omega))
  have hupper:3*R*B.card≤A*m^2:=baseline_global_link_bound (by omega) hu hb
  have htri:2*m.choose 2=m*(m-1):=by
    rw [Nat.choose_two_right,mul_comm 2,Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
  have hstrict:4*m^2<9*m.choose 2:=by
    obtain ⟨t,ht⟩:=Nat.exists_eq_add_of_le hm
    have hm1:m-1=9+t:=by omega
    nlinarith [htri]
  have hmul: (3*R)*(4*B.card)<(3*R)*(3*Q):=calc
    _=4*(3*R*B.card):=by ring
    _≤4*(A*m^2):=Nat.mul_le_mul_left _ hupper
    _=A*(4*m^2):=by ring
    _<A*(9*m.choose 2):=Nat.mul_lt_mul_of_pos_left hstrict hA
    _=9*(A*m.choose 2):=by ring
    _=9*(Q*R):=by rw [hident]
    _=_:=by ring
  have hlt:=lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
  change 3*Q≤4*(orderedColourGraph r C).card at hC
  exact (Nat.mul_lt_mul_left (by decide : 0<4)).mp (hlt.trans_le hC)

end ErdosSos1986
#print axioms ErdosSos1986.problem6_clique_guess_false
