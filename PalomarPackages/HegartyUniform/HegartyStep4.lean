module

public import HegartyStabilityComb

@[expose] public section

namespace HegartyStep4
open Finset
open HegartyStabilityComb

theorem card_filter_pair (S : Finset ℤ) (p : ℤ → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter (fun x => ¬p x)).card = S.card := by
  have hd : Disjoint (S.filter p) (S.filter (fun x => ¬p x)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hh : S.filter p ∪ S.filter (fun x => ¬p x) = S := by
    ext x; simp [Finset.mem_union,Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hd, hh]

theorem card_holes (A B : Finset ℤ) (h : A ⊆ B) :
    ((B\A).card:ℤ)+(A.card:ℤ)=(B.card:ℤ) := by
  rw [Finset.card_sdiff_of_subset h]
  have hh := Finset.card_le_card h
  omega

theorem card_Icc_eq_max (a b : ℤ) :
    ((Icc a b).card:ℤ)=max 0 (b+1-a) := by
  rw [Int.card_Icc]
  omega

/-- A dense upper tail of P and a large quarter-band force the low portion
    of the middle band to be bounded, independently of the leading gap g1. -/
theorem low_middle_bound
    (P : Finset ℤ) (n K g1 s1 s2 : ℤ)
    (_hn : 0 ≤ n) (hK : 0 ≤ K) (_hg1 : 0 ≤ g1) (hf : FourFree P)
    (hA : P ∩ T n ⊆ Icc s1 s2)
    (hholes : (((Icc s1 s2) \ (P∩T n)).card:ℤ) ≤ K)
    (hs1lo : n+2*g1-K ≤ 2*s1) (hs1hi : 2*s1 ≤ n+2*g1+K)
    (hs2 : n-K ≤ s2)
    (hB : g1-K ≤ 2*((P∩Q n).card:ℤ)) :
    (((P∩M n).filter (fun x => 8*x ≤ n+2*g1)).card:ℤ) ≤ 12*K+20 := by
  let A := P∩T n
  let B := P∩Q n
  let h : ℤ := ((Icc s1 s2)\A).card
  have h0 : 0≤h := Int.natCast_nonneg _
  change h≤K at hholes
  let B1 := B.filter (fun x => 2*x < s1+h)
  let B2 := B.filter (fun x => ¬2*x < s1+h)
  have hBsplit : B1.card+B2.card=B.card := card_filter_pair B _
  have hB2 : ∀ x∈B2, n-2*K ≤ 2*x ∧ 2*x≤n := by
    intro x hx
    have hx1 := Finset.mem_filter.mp hx
    have hxQ := Finset.mem_Icc.mp (Finset.mem_inter.mp hx1.1).2
    have hx' : s2-h < 2*x := by
      by_contra hh
      have hz : 4*x∈addSet A A := dense_sumset A s1 s2 (4*x) hA (by omega) (by omega)
      obtain ⟨u,hu,v,hv,heq⟩ := mem_addSet.mp hz
      exact hf x (Finset.mem_inter.mp hx1.1).1 u (Finset.mem_inter.mp hu).1
        v (Finset.mem_inter.mp hv).1 (by omega)
    omega
  have hB2card := card_scaled_interval B2 (n-2*K) n 2 (by omega) (by omega) hB2
  let a := n/4+1
  let b := (s1+h-1)/2
  let J := Icc a b
  have hsub : B1 ⊆ J := by
    intro x hx
    have hx1 := Finset.mem_filter.mp hx
    have hxQ := Finset.mem_Icc.mp (Finset.mem_inter.mp hx1.1).2
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  let H : ℤ := (J\B1).card
  have hJcard : (J.card:ℤ) = max 0 (b+1-a) := card_Icc_eq_max a b
  have hJh : H+(B1.card:ℤ)=(J.card:ℤ) := card_holes B1 J hsub
  have hH : H ≤ 4*K+4 := by
    change g1-K ≤ 2*(B.card:ℤ) at hB
    dsimp [a,b] at hJcard
    omega
  have hH0 : 0 ≤ H := Int.natCast_nonneg _
  let D := (P∩M n).filter (fun x => 8*x ≤ n+2*g1)
  let D1 := D.filter (fun x => 4*x < 2*(a+H))
  let D2 := D.filter (fun x => ¬4*x < 2*(a+H))
  have hDsplit : D1.card+D2.card=D.card := card_filter_pair D _
  have hD1 : ∀ x∈D1, n≤8*x ∧ 8*x≤n+16*K+20 := by
    intro x hx
    have hx1 := Finset.mem_filter.mp hx
    have hxD := Finset.mem_filter.mp hx1.1
    have hxM := Finset.mem_Icc.mp (Finset.mem_inter.mp hxD.1).2
    dsimp [a] at hx1
    omega
  have hD2 : ∀ x∈D2, n+2*g1-17*K-20 ≤ 8*x ∧ 8*x≤n+2*g1 := by
    intro x hx
    have hx1 := Finset.mem_filter.mp hx
    have hxD := Finset.mem_filter.mp hx1.1
    have hx2 : 2*(b-H) < 4*x := by
      by_contra hh
      have hl : 2*(a+((Icc a b\B1).card:ℤ))≤4*x := by change 2*(a+H)≤4*x; omega
      have hupp : 4*x≤2*(b-((Icc a b\B1).card:ℤ)) := by change 4*x≤2*(b-H); omega
      have hz : 4*x∈addSet B1 B1 := dense_sumset B1 a b (4*x) hsub hl hupp
      obtain ⟨u,hu,v,hv,heq⟩ := mem_addSet.mp hz
      exact hf x (Finset.mem_inter.mp hxD.1).1
        u (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1
        v (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1 (by omega)
    dsimp [b] at hx2
    omega
  have hD1card := card_scaled_interval D1 n (n+16*K+20) 8 (by omega) (by omega) hD1
  have hD2card := card_scaled_interval D2 (n+2*g1-17*K-20) (n+2*g1) 8 (by omega) (by omega) hD2
  change (D.card:ℤ) ≤ 12*K+20
  omega

/-- Convert the low-middle count to the scaled fourth-step upper inequality,
    with one explicit universal slack term. -/
theorem step4_upper
    (P : Finset ℤ) (n K g1 : ℤ)
    (hK : 0≤K) (_hg1 : 0≤g1) (hn : 500*K+1000<n)
    (hf : FourFree P)
    (hlo : (((P∩M n).filter (fun x => 8*x ≤ n+2*g1)).card:ℤ) ≤ 12*K+20)
    (hm : n-K ≤ 32*((P∩M n).card:ℤ)) :
    128*((P∩M n).card:ℤ) ≤
      32*((T n\P).card:ℤ)+max 0 (4*n-24*g1)+(800000+2000*K) := by
  let F := P∩M n
  let D := F.filter (fun x => 8*x ≤ n+2*g1)
  let Z := F.filter (fun x => ¬8*x ≤ n+2*g1)
  have hpart : D.card+Z.card=F.card := card_filter_pair F _
  have hZpos : 0<Z.card := by
    change (D.card:ℤ) ≤ 12*K+20 at hlo
    change n-K ≤ 32*(F.card:ℤ) at hm
    omega
  have hZ : Z.Nonempty := Finset.card_pos.mp hZpos
  let u := Z.min' hZ
  have hu : u∈Z := Finset.min'_mem _ _
  have hmin : ∀ z∈Z,u≤z := fun z hz=>Finset.min'_le _ _ hz
  have hsub : Z⊆P∩M n := Finset.filter_subset _ _
  have hu' := (Finset.mem_filter.mp hu).2
  have hb := middle_tradeoff n P Z (by omega) hf hsub u hu hmin
  have hc := Finset.card_le_card (Finset.filter_subset (fun z : ℤ => z≤n-u) (T n\P))
  have hmax : 32*max (n/2-3*u) 0 ≤ max 0 (4*n-24*g1) := by omega
  change (D.card:ℤ) ≤ 12*K+20 at hlo
  change 128*(F.card:ℤ)≤_
  omega

#print axioms low_middle_bound
#print axioms step4_upper
end HegartyStep4
