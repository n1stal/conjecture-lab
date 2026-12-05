module
public import SSCycleGraphClass
public import SSGraphAssemble

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- The literal single-edge graph on its two nonisolated vertices. -/
def singleEdgeRep : GraphRepresentative := ⟨2,{(0,1)}⟩

lemma singleEdgeRep_valid : Valid singleEdgeRep.2 := by
  intro e he
  change e∈({(0,1)}:Graph 2) at he
  rw [mem_singleton.mp he]
  decide

lemma singleEdgeRep_adj (x y:Fin 2) : adj singleEdgeRep.2 x y ↔ x≠y := by
  constructor
  · exact fun h=>h.1
  · intro hne
    refine ⟨hne,?_⟩
    change edge x y∈({(0,1)}:Graph 2)
    apply mem_singleton.mpr
    fin_cases x <;> fin_cases y
    · exact (hne rfl).elim
    · rfl
    · rfl
    · exact (hne rfl).elim

lemma singleEdgeRep_no_isolates : ∀ x,∃ y,adj singleEdgeRep.2 x y := by
  change ∀ x:Fin 2,∃ y:Fin 2,adj singleEdgeRep.2 x y
  intro x
  fin_cases x
  · exact ⟨1,(singleEdgeRep_adj _ _).mpr (by decide)⟩
  · exact ⟨0,(singleEdgeRep_adj _ _).mpr (by decide)⟩

private lemma singleEdgeRep_embedded_card {n:ℕ} {G:Graph n} (hG:Valid G)
    (f:Vtx singleEdgeRep.1↪Vtx n) (h:Embedded G f (adj singleEdgeRep.2)) :
    G.card=1 := by
  have he:=oscMap_eq_of_embedded f singleEdgeRep_valid hG h
  rw [←he,oscMap_card f singleEdgeRep_valid]
  rfl

private lemma singleton_rows_bound {n:ℕ} (F:Finset (Graph n)) :
    (F.filter (fun G=>G.card≤1)).card≤n*n+1 := by
  classical
  let B := insert (∅:Graph n) ((univ:Finset (Edge n)).image fun e=>({e}:Graph n))
  have hsub:F.filter (fun G=>G.card≤1)⊆B := by
    intro G hG
    have hcard: G.card≤1 := (mem_filter.mp hG).2
    by_cases he:G=∅
    · rw [he];exact mem_insert_self _ _
    · have hne:G.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨e,he⟩:=hne
      have heq : ({e}:Graph n)=G :=
        Finset.eq_of_subset_of_card_le (by simpa using he) (by simpa using hcard)
      exact mem_insert_of_mem (mem_image.mpr ⟨e,mem_univ _,heq⟩)
  have hBcard : B.card≤n*n+1 := by
    calc
      _≤((univ:Finset (Edge n)).image fun e=>({e}:Graph n)).card+1 := card_insert_le ..
      _≤(univ:Finset (Edge n)).card+1 := Nat.add_le_add_right card_image_le _
      _=_ := by rw [card_univ,edge_type_card]
  exact (card_le_card hsub).trans hBcard

/-- Adding the single-edge isomorphism type to any polynomial-growth
graph-intersection class preserves polynomial growth. This is an actual
arbitrary-host assertion, not merely a bound on designated witnesses. -/
theorem polynomial_adjoin_singleEdge (L:Set GraphRepresentative) (h:PolynomialClass L) :
    PolynomialClass (insert singleEdgeRep L) := by
  classical
  obtain ⟨C,k,hC⟩:=h
  refine ⟨C+1,k+4,?_⟩
  intro n F hF
  let A:=F.filter fun G=>1<G.card
  let B:=F.filter fun G=>G.card≤1
  have hsplit:A.card+B.card=F.card := by
    have hh:=card_filter_add_card_filter_not (s:=F) (fun G=>1<G.card)
    simpa only [A,B,not_lt] using hh
  let U:Finset (Edge n×Edge n):=univ
  let group (p:Edge n×Edge n):Finset (Graph n) :=
    if p.1=p.2 then ∅ else F.filter (fun G=>p.1∈G∧p.2∈G)
  have hgroup (p:Edge n×Edge n) (hp:p∈U) : (group p).card≤C*(n+1)^k := by
    by_cases he:p.1=p.2
    · simp [group,he]
    · have hs:group p⊆F := by dsimp [group];rw [ite_eq_right he];exact filter_subset _ _
      have hpair:∀ G∈group p,p.1∈G ∧ p.2∈G := by
        intro G hG
        dsimp [group] at hG
        rw [ite_eq_right he] at hG
        exact (mem_filter.mp hG).2
      have hgood:FamilyOK (OfGraphClass L) (group p) := by
        refine ⟨fun G hG=>hF.1 G (hs hG),?_⟩
        intro G hG H hH hn
        obtain ⟨P,hP,f,hEmb⟩:=hF.2 G (hs hG) H (hs hH) hn
        rcases Set.mem_insert_iff.mp hP with hP'|hP'
        · subst P
          have hvalid := valid_inter (H:=H) (hF.1 G (hs hG))
          have hcard:=singleEdgeRep_embedded_card hvalid f hEmb
          have hp1 := hpair G hG
          have hp2 := hpair H hH
          have hsub:({p.1,p.2}:Graph n)⊆G∩H := by
            intro e he'
            simp only [mem_insert,mem_singleton] at he'
            rcases he' with rfl|rfl
            · exact mem_inter.mpr ⟨hp1.1,hp2.1⟩
            · exact mem_inter.mpr ⟨hp1.2,hp2.2⟩
          have hc:=card_le_card hsub
          rw [card_pair he,hcard] at hc
          omega
        · exact ⟨P,hP',f,hEmb⟩
      exact hC n (group p) hgood
  have hcover:A⊆U.biUnion group := by
    intro G hG
    obtain ⟨hGF,hsize⟩:=mem_filter.mp hG
    have hne:G.Nonempty := card_pos.mp (by omega)
    obtain ⟨e,he⟩:=hne
    obtain ⟨f,hf,hn⟩:=Finset.exists_mem_ne hsize e
    apply mem_biUnion.mpr
    refine ⟨(e,f),mem_univ _,?_⟩
    change G∈(if e=f then ∅ else F.filter (fun G=>e∈G∧f∈G))
    rw [ite_eq_right hn.symm]
    exact mem_filter.mpr ⟨hGF,he,hf⟩
  have hA := (card_le_card hcover).trans (card_biUnion_le_card_mul U group (C*(n+1)^k) hgroup)
  have hU:U.card=(n*n)^2 := by
    simp [U,Fintype.card_prod,pow_two]
  rw [hU] at hA
  have hA' : A.card≤C*(n+1)^(k+4) := by
    calc
      _≤(n*n)^2*(C*(n+1)^k) := hA
      _≤(n+1)^4*(C*(n+1)^k) := Nat.mul_le_mul_right _
        (by rw [show (n*n)^2=n^4 by ring]; exact Nat.pow_le_pow_left (by omega) _)
      _=C*(n+1)^(k+4) := by rw [pow_add];ring
  have hB : B.card≤n*n+1 := singleton_rows_bound F
  have hB' : B.card≤(n+1)^(k+4) := by
    exact hB.trans ((show n*n+1≤(n+1)^2 by nlinarith).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  calc
    F.card=A.card+B.card := hsplit.symm
    _≤C*(n+1)^(k+4)+(n+1)^(k+4) := Nat.add_le_add hA' hB'
    _=(C+1)*(n+1)^(k+4) := by ring

end SSGraphIntersections.UnionCounterexample
#print axioms SSGraphIntersections.UnionCounterexample.polynomial_adjoin_singleEdge
