module
public import TDTools

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V : Type*} [LinearOrder V]

def SafeNeighbor (S:Finset V)(E:Finset (V×V))(u v:V):Prop:=
  2≤deg S E v ∧ ∀w, Adj E v w → w≠u → 4≤deg S E v+deg S E w

theorem erase_good {S:Finset V}{E:Finset (V×V)}(h:Good S E)
    {u v:V}(hu:4≤deg S E u)(ha:Adj E u v)(hs:SafeNeighbor S E u v):
    Good S (E.erase (edgeOf u v)):=by
  let e:=edgeOf u v
  have he:e∈E:=(adj_iff_edge h.1 _ _).1 ha
  have huv:u≠v:=(adj_mem h.1 ha).2.2
  have hf(x:V):x=e.1∨x=e.2 ↔ x=u∨x=v:=by
    rcases le_total u v with hh|hh
    · simp[edgeOf,e,min_eq_left hh,max_eq_right hh]
    · simp[edgeOf,e,min_eq_right hh,max_eq_left hh,or_comm]
  have hd(x:V):(deg S (E.erase e) x:ℤ)=(deg S E x:ℤ)-(if x=u∨x=v then 1 else 0):=by
    rw[erase_degree h.1 he]
    simp only[hf]
  change Good S (E.erase e)
  refine ⟨erase_valid h.1 e,?_,?_⟩
  · intro x hx
    have hh:=hd x
    have hp:=h.2.1 x hx
    by_cases hu':x=u
    · subst x
      simp at hh
      omega
    · by_cases hv':x=v
      · subst x
        simp[hu'] at hh
        have ht:=hs.1
        omega
      · simp[hu',hv'] at hh
        omega
  · intro a b hab
    have hh:Adj E a b ∧ edgeOf a b≠e:=(erase_adj_iff h.1 _ _).1 hab
    have hda:=hd a
    have hdb:=hd b
    have hA:=h.2.1 a (adj_mem h.1 hh.1).1
    have hB:=h.2.1 b (adj_mem h.1 hh.1).2.1
    have hne:a≠b:= (adj_mem h.1 hh.1).2.2
    have hn:¬(a=u∧b=v) :=by rintro ⟨rfl,rfl⟩;exact hh.2 rfl
    have hn':¬(a=v∧b=u) :=by rintro ⟨rfl,rfl⟩;exact hh.2 (edgeOf_symm _ _)
    have horig:=h.2.2 _ _ hh.1
    by_cases hau:a=u
    · subst a
      simp at hda
      split_ifs at hdb <;> omega
    · by_cases hbu:b=u
      · subst b
        simp at hdb
        split_ifs at hda <;> omega
      · by_cases hav:a=v
        · subst a
          have hbv:b≠v:=hne.symm
          have hp:=hs.2 b hh.1 hbu
          simp[hau,hbu,hbv] at hda hdb
          omega
        · by_cases hbv:b=v
          · subst b
            have hp:=hs.2 a (adj_symm hh.1) hau
            simp[hau,hav,hbu] at hda hdb
            omega
          · simp[hau,hav,hbu,hbv] at hda hdb
            omega

theorem erase_excess {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)
    {u v:V}(ha:Adj E u v)(d:ℕ)(hu:d<deg S E u):
    excess S (E.erase (edgeOf u v)) d + 1 ≤ excess S E d :=by
  let e:=edgeOf u v
  have he:e∈E:=(adj_iff_edge h _ _).1 ha
  have hum:u∈S:=(adj_mem h ha).1
  have hva:u=e.1∨u=e.2:=by
    rcases le_total u v with hh|hh
    · simp[edgeOf,e,min_eq_left hh]
    · simp[edgeOf,e,max_eq_left hh]
  change excess S (E.erase e) d + 1 ≤ excess S E d
  unfold excess
  rw [←sum_erase_add _ _ hum,←sum_erase_add _ _ hum]
  have hsum:∑x∈S.erase u,max 0 ((deg S (E.erase e) x:ℤ)-d)≤
      ∑x∈S.erase u,max 0 ((deg S E x:ℤ)-d):=by
    apply sum_le_sum
    intro x hx
    have hh:=erase_degree h he x
    apply max_le_max le_rfl
    split_ifs at hh <;> omega
  have hEq:(deg S (E.erase e) u:ℤ)=(deg S E u:ℤ)-1:=by rw[erase_degree h he,ite_eq_left hva]
  rw[hEq]
  omega

theorem nonsafe_classify {S:Finset V}{E:Finset (V×V)}(h:Good S E)
    {u v:V}(ha:Adj E u v)(hn:¬SafeNeighbor S E u v):
    deg S E v=1 ∨ (deg S E v=2 ∧ ∃w, Adj E v w ∧ w≠u ∧ deg S E w=1):=by
  have hv:=h.2.1 v (adj_mem h.1 ha).2.1
  by_cases hd:deg S E v=1
  · exact Or.inl hd
  · right
    have hh:¬∀w,Adj E v w→w≠u→4≤deg S E v+deg S E w:=by
      intro hi
      exact hn ⟨by omega,hi⟩
    push Not at hh
    obtain ⟨w,hw,hw',hs⟩:=hh
    have hwpos:=h.2.1 w (adj_mem h.1 hw).2.1
    exact ⟨by omega,w,hw,hw',by omega⟩

end TotalAnnihilation
