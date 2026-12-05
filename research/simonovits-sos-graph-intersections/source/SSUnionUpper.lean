module
public import SSUnionClasses

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

lemma polynomial_arithmetic (n : ℕ) :
    n^5+1+n*(n*n+100*(n+1))≤103*(n+1)^5 := by
  have hn:n≤n+1 := by omega
  have hs : n*n≤(n+1)^2 := by
    simpa [pow_two] using Nat.mul_le_mul hn hn
  have hz : n+1≤(n+1)^2 := by
    calc
      n+1=(n+1)*1 := by simp
      _≤(n+1)*(n+1) := Nat.mul_le_mul_left _ (by omega)
      _=(n+1)^2 := by rw [pow_two]
  have hM : n*n+100*(n+1)≤101*(n+1)^2 := by omega
  have hprod := Nat.mul_le_mul hn hM
  have he : (n+1)*(101*(n+1)^2)=101*(n+1)^3 := by ring
  rw [he] at hprod
  have hp : (n+1)^3≤(n+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn5 : n^5≤(n+1)^5 := Nat.pow_le_pow_left hn 5
  have hone : 1≤(n+1)^5 := Nat.one_le_pow _ _ (by omega)
  omega

/-- Uniform bound for each color class, for arbitrary actual graph rows
and any fixed (possibly infinite) sequence of valid levels. -/
theorem color_family_bound (levels : Levels) (b:Bool) {n : ℕ} (F:Finset (Graph n))
    (hF:FamilyOK (Allowed levels b) F) : F.card≤103*(n+1)^5 := by
  classical
  let L:=F\highRows F 3
  have hhi : (highRows F 3).card≤n^5 := by
    apply highRows_bound
    intro G hG H hH hne
    exact allowed_deg (hF.2 G hG H hH hne)
  have hsplit := graph_split_card (D:=3) F
  change L.card+(highRows F 3).card=F.card at hsplit
  by_cases hne:L.Nonempty
  · obtain ⟨R,hR⟩:=hne
    let M:=L.erase R
    have hRdeg : ∀v,deg R v≤3 := graph_remaining_deg hR
    have hRF : R∈F := (mem_sdiff.mp hR).1
    have hkey : ∀ G∈M,∃ x:Vtx n,∃q : ℕ, ∃ D:LevelData q,levels q=some D ∧
        ∃i j : Fin D.N,i≠j∧D.col (edge i j)=b∧∃e : Node q ↪ Vtx n,
          Embedded (R∩G) e (NativeRel (label D.A i j))∧x∈coreImage e := by
      intro G hG
      obtain ⟨hGR,hGL⟩:=mem_erase.mp hG
      have hGF : G∈F := (mem_sdiff.mp hGL).1
      obtain ⟨q,D,hD,i,j,hij,hc,e,he⟩:=hF.2 R hRF G hGF hGR.symm
      refine ⟨e (Sum.inl (0,0)),q,D,hD,i,j,hij,hc,e,he,?_⟩
      exact mem_coreImage.mpr ⟨(0,0),rfl⟩
    choose key hkey using hkey
    let anchor : M→Vtx n:=fun G=>key G.1 G.2
    have hfib (x : Vtx n) : Fintype.card {G : M // anchor G=x}≤n*n+100*(n+1) := by
      let I:={G : M // anchor G=x}
      let A:Finset (Graph n):=univ.image (fun G : I=>G.1.1)
      have hcard : A.card=Fintype.card I := by
        unfold A
        rw [card_image_of_injective]
        · simp
        · intro a b hh
          exact Subtype.ext (Subtype.ext hh)
      have hAM : A⊆M := by
        intro G hG
        obtain ⟨a,ha,rfl⟩:=mem_image.mp hG
        exact a.1.2
      have hAF : A⊆F := fun G hG=>(mem_sdiff.mp (mem_erase.mp (hAM hG)).2).1
      have hAdeg : ∀ G∈A,∀v,deg G v≤3 := fun G hG=>graph_remaining_deg (mem_erase.mp (hAM hG)).2
      have hAkey : ∀G∈A,∃q : ℕ, ∃ D:LevelData q,levels q=some D ∧
          ∃i j : Fin D.N,i≠j∧D.col (edge i j)=b∧∃e : Node q ↪ Vtx n,
            Embedded (R∩G) e (NativeRel (label D.A i j))∧x∈coreImage e := by
        intro G hG
        obtain ⟨a,ha,rfl⟩:=mem_image.mp hG
        have hh:=hkey a.1.1 a.1.2
        have he: key a.1.1 a.1.2=x := a.2
        rwa [he] at hh
      have hb := anchor_group_bound R hRdeg A (fun G hG=>hF.1 G (hAF hG)) hAdeg
        (fun G hG H hH hne=>hF.2 G (hAF hG) H (hAF hH) hne) x hAkey
      rwa [hcard] at hb
    have hc := finite_fiber_bound anchor (n*n+100*(n+1)) hfib
    rw [Fintype.card_coe,Fintype.card_fin] at hc
    have hM : M.card+1=L.card := by
      exact card_erase_add_one hR
    have hh:F.card≤n^5+1+n*(n*n+100*(n+1)) := by omega
    exact hh.trans (polynomial_arithmetic n)
  · have h0:L.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
    have hh:F.card≤n^5+1+n*(n*n+100*(n+1)) := by omega
    exact hh.trans (polynomial_arithmetic n)

end SSGraphIntersections.UnionCounterexample

#print axioms SSGraphIntersections.UnionCounterexample.color_family_bound
