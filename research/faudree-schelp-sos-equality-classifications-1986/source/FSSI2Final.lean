module
public import FSSI2Shapes
public import FSSFinalI1
public import FSSDiameterOdd
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical BigOperators

theorem diffOn_univ_cubeDist {q:ℕ} (a b:Fin q→Bool) :
    diffOn univ a b=cubeDist a b:=rfl

theorem slice_card_bound_sum {q:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (F:Finset (Word V)) (M:ℕ)
    (hB:∀x:Input V head,(slice head F x).card≤M) :
    F.card≤Fintype.card (Input V head)*M := by
  classical
  rw [card_slices head]
  simpa [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s:=univ) (fun x _=>hB x))

theorem slice_card_eq_from_bound {q:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (F:Finset (Word V)) (M:ℕ)
    (hB:∀x:Input V head,(slice head F x).card≤M)
    (hC:F.card=Fintype.card (Input V head)*M) :
    ∀x:Input V head,(slice head F x).card=M := by
  classical
  intro x
  apply le_antisymm (hB x)
  by_contra! hn
  have hlt:(∑y:Input V head,(slice head F y).card)<∑_y:Input V head,M :=
    Finset.sum_lt_sum (fun i _=>hB i) ⟨x,mem_univ _,hn⟩
  rw [←card_slices head,Finset.sum_const,card_univ,nsmul_eq_mul,hC] at hlt
  exact (lt_irrefl _ hlt)

theorem arbitrary_even_bound {q k r:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:2≤k) (hqr:k+2*r=q) {F:Finset (Word V)} (hF:ArbitraryAgree k F) :
    F.card≤Fintype.card (Input V head)*diamBallCard q r := by
  apply slice_card_bound_sum head
  intro x
  have hA:CubeDiam (2*r) (slice head F x):=by
    intro a ha b hb
    rw [←diffOn_univ_cubeDist]
    have h:=slice_diff_bound head (by omega : k≤q) hF x ha hb
    omega
  exact (even_cube_diameter (by omega : 2*r+2≤q) _ hA).1

theorem arbitrary_odd_bound {q k r:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:2≤k) (hqr:k+2*r+1=q) {F:Finset (Word V)} (hF:ArbitraryAgree k F) :
    F.card≤Fintype.card (Input V head)*(2*diamBallCard (q-1) r) := by
  apply slice_card_bound_sum head
  intro x
  have hA:CubeDiam (2*r+1) (slice head F x):=by
    intro a ha b hb
    rw [←diffOn_univ_cubeDist]
    have h:=slice_diff_bound head (by omega : k≤q) hF x ha hb
    omega
  exact (odd_cube_diameter (by omega : 2*r+3≤q) _ hA).1

theorem arbitrary_even_classification {q k r:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:2≤k) (hqr:k+2*r=q) (F:Finset (Word V)) :
    (ArbitraryAgree k F∧F.card=Fintype.card (Input V head)*diamBallCard q r)
      ↔EvenShape r F := by
  classical
  constructor
  · rintro ⟨hF,hC⟩
    have hB : ∀x:Input V head,
        (slice head F x).card≤diamBallCard q r ∧
        ((slice head F x).card=diamBallCard q r→
          ∃c:Fin q→Bool,∀a,a∈slice head F x↔cubeDist a c≤r) := by
      intro x
      apply even_cube_diameter (by omega : 2*r+2≤q)
      intro a ha b hb
      rw [←diffOn_univ_cubeDist]
      have hh:=slice_diff_bound head (by omega : k≤q) hF x ha hb
      omega
    have hEq:=slice_card_eq_from_bound head F (diamBallCard q r)
      (fun x=>(hB x).1) hC
    have hCen : ∀x:Input V head,∃c:Fin q→Bool,∀a,a∈slice head F x↔cubeDist a c≤r :=
      fun x=>(hB x).2 (hEq x)
    choose c hc using hCen
    apply even_shape_of_ball_slices head hk hqr hF c
    intro x a
    simpa [diffOn_univ_cubeDist] using hc x a
  · intro hF
    refine ⟨even_shape_agree hqr hF,?_⟩
    obtain ⟨c,hc⟩:=even_shape_ball_slices head hF
    have hCount : ∀x:Input V head,(slice head F x).card=diamBallCard q r := by
      intro x
      have he:slice head F x=univ.filter (fun a:Fin q→Bool=>cubeDist a (c x)≤r) := by
        ext a; simp [hc x a,diffOn_univ_cubeDist]
      rw [he,cube_ball_card]
    rw [card_slices head]
    simp [hCount,Finset.sum_const,nsmul_eq_mul]

theorem arbitrary_odd_classification {q k r:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:2≤k) (hqr:k+2*r+1=q) (F:Finset (Word V)) :
    (ArbitraryAgree k F∧F.card=Fintype.card (Input V head)*(2*diamBallCard (q-1) r))
      ↔OddShape head r F := by
  classical
  constructor
  · rintro ⟨hF,hC⟩
    have hB : ∀x:Input V head,
        (slice head F x).card≤2*diamBallCard (q-1) r ∧
        ((slice head F x).card=2*diamBallCard (q-1) r→
          ∃j:Fin q,∃c:Fin q→Bool,∀a,a∈slice head F x↔
            ((univ.erase j).filter (fun i=>a i≠c i)).card≤r) := by
      intro x
      apply odd_cube_diameter (by omega : 2*r+3≤q)
      intro a ha b hb
      rw [←diffOn_univ_cubeDist]
      have hh:=slice_diff_bound head (by omega : k≤q) hF x ha hb
      omega
    have hEq:=slice_card_eq_from_bound head F (2*diamBallCard (q-1) r)
      (fun x=>(hB x).1) hC
    have hCen : ∀x:Input V head,∃j:Fin q,∃c:Fin q→Bool,∀a,a∈slice head F x↔
          ((univ.erase j).filter (fun i=>a i≠c i)).card≤r :=
      fun x=>(hB x).2 (hEq x)
    choose j c hc using hCen
    exact odd_shape_of_ball_slices head hk hqr hF j c hc
  · intro hF
    refine ⟨odd_shape_agree head hqr hF,?_⟩
    obtain ⟨j,c,hc,_⟩:=hF
    have hCount : ∀x:Input V head,(slice head F x).card=2*diamBallCard (q-1) r := by
      intro x
      have he:slice head F x=univ.filter (fun a:Fin q→Bool=>
          ((univ.erase (j x)).filter (fun i=>a i≠c x i)).card≤r) := by
        ext a; simp [hc x a,diffOn,diffOnSet]
      rw [he,cube_edge_ball_card]
    rw [card_slices head]
    simp [hCount,Finset.sum_const,nsmul_eq_mul]

theorem arbitrary_one_iff_cyclic {q:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] {F:Finset (Word V)} :
    ArbitraryAgree 1 F↔CyclicAgree 1 F := by
  classical
  constructor
  · intro h w hw u hu
    have ha:=h w hw u hu
    obtain ⟨i,hi⟩:=card_pos.mp (by omega : 0<(agreeSet w u).card)
    refine ⟨i,?_⟩
    intro j hj
    obtain ⟨a,ha',he⟩:=mem_run.mp hj
    have ha0:a=0:=by omega
    have hj' : i=j:=by simpa [ha0] using he
    rw [←hj']
    exact (mem_filter.mp hi).2
  · intro h w hw u hu
    obtain ⟨i,hi⟩:=h w hw u hu
    have ha:i∈agreeSet w u:=mem_filter.mpr ⟨mem_univ _,hi i (run_self_mem _ (by omega))⟩
    have :=card_pos.mpr ⟨i,ha⟩
    omega

/-- Exact cardinality attainment in the original Theorem 3. The k=1
degenerate diameter is global complement-pair selection. For k≥2 the
known sharp binomial expressions are written in their standard parity form. -/
def ArbitraryMax {q:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (k:ℕ) (F:Finset (Word V)) : Prop :=
  ArbitraryAgree k F∧
    ((k=1∧F.card*2=Fintype.card (Word V))∨
     (2≤k∧∃r:ℕ,k+2*r=q∧F.card=Fintype.card (Input V head)*diamBallCard q r)∨
     (2≤k∧∃r:ℕ,k+2*r+1=q∧F.card=Fintype.card (Input V head)*(2*diamBallCard (q-1) r)))

/-- Complete answer to the second half of FSS 1986 p332: ALL extremal
families in Theorem 3, for arbitrary nonempty partitions.
Prior Frankl/Kleitman/Katona anticode equality is reproved in the
imported FSSDiameter modules, with standard construction and no axioms. -/
theorem fss1986_arbitrary_classification {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:0<k) (hkl:k≤q) (F:Finset (Word V)) :
    ArbitraryMax head k F↔
      (k=1∧GlobalSelectorShape F)∨
      (2≤k∧∃r:ℕ,k+2*r=q∧EvenShape r F)∨
      (2≤k∧∃r:ℕ,k+2*r+1=q∧OddShape head r F) := by
  classical
  constructor
  · rintro ⟨hF,⟨h1,hc⟩|⟨hk2,r,hr,hc⟩|⟨hk2,r,hr,hc⟩⟩
    · subst k
      have h : CyclicMax 1 F:=⟨arbitrary_one_iff_cyclic.mp hF,by simpa using hc⟩
      exact Or.inl ⟨rfl,(cyclic_one_iff_selector head (by omega)).mp h⟩
    · exact Or.inr (Or.inl ⟨hk2,r,hr,(arbitrary_even_classification head hk2 hr F).mp ⟨hF,hc⟩⟩)
    · exact Or.inr (Or.inr ⟨hk2,r,hr,(arbitrary_odd_classification head hk2 hr F).mp ⟨hF,hc⟩⟩)
  · rintro (⟨h1,hS⟩|⟨hk2,r,hr,hS⟩|⟨hk2,r,hr,hS⟩)
    · subst k
      have h: CyclicMax 1 F:=(cyclic_one_iff_selector head (by omega)).mpr hS
      exact ⟨arbitrary_one_iff_cyclic.mpr h.1,Or.inl ⟨rfl,by simpa using h.2⟩⟩
    · have h:=(arbitrary_even_classification head hk2 hr F).mpr hS
      exact ⟨h.1,Or.inr (Or.inl ⟨hk2,r,hr,h.2⟩)⟩
    · have h:=(arbitrary_odd_classification head hk2 hr F).mpr hS
      exact ⟨h.1,Or.inr (Or.inr ⟨hk2,r,hr,h.2⟩)⟩

#print axioms fss1986_arbitrary_classification
#print axioms arbitrary_even_bound
#print axioms arbitrary_odd_bound

end FSS1986
