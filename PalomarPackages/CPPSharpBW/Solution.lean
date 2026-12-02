module
public import CPPFinal
@[expose] public section
namespace CPP
open Finset
universe u
section
variable {V : Type u} [hF:Fintype V] [hE:DecidableEq V] [hP:PartialOrder V]

/-- The unconditional version of Chan--Pak--Panova, Theorem 4.13, equation (4.16). -/
theorem sharpened_bw_exact (t:ℕ) :
    (t:ℚ)^(maxVertices (V:=V)).card *
      (∏ x∈nonmaxVertices (V:=V),((t:ℚ)/(principalSize univ x)+1/2))
      ≤(omega (V:=V) t:ℚ) := by
  classical
  by_cases ht:0<t
  · exact sharpened_order_polynomial (V:=V) t ht
  · have h0:t=0:=by omega
    subst t
    by_cases hv:Nonempty V
    · obtain ⟨v⟩:=hv
      obtain ⟨x,hx⟩:=(univ:Finset V).exists_maximal ⟨v,mem_univ v⟩
      have hm:x∈maxVertices (V:=V):=by
        unfold maxVertices
        exact mem_filter.mpr ⟨mem_univ _,fun y hy=>hx.eq_of_le (mem_univ y) hy⟩
      have hc:(maxVertices (V:=V)).card≠0:=Nat.ne_of_gt (card_pos.mpr ⟨x,hm⟩)
      simp [zero_pow hc]
    · let : IsEmpty V := not_nonempty_iff.mp hv
      have hU:(univ:Finset V)=∅:=by simp
      have hm:maxVertices (V:=V)=∅:=by simp [maxVertices]
      have hn:nonmaxVertices (V:=V)=∅:=by simp [nonmaxVertices]
      have hmap: maps (V:=V) 0={fun v=>isEmptyElim v}:=by
        ext f
        rw [mem_maps,mem_singleton]
        exact ⟨fun _=>Subsingleton.elim _ _,fun _ a=>isEmptyElim a⟩
      simp [hm,hn,omega,hmap]

#print axioms sharpened_bw_exact
end
end CPP
