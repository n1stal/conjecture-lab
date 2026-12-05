module
public import FSSDiameterEven

@[expose] public section
namespace FSS1986.DiameterProof
open Finset
open scoped Classical BigOperators
variable {α:Type*} [DecidableEq α]

def parityRows (F:Finset (Finset α))(p:ℕ):Finset (Finset α):=
  F.filter (fun A=>A.card%2=p)

def paritySlice (F:Finset (Finset α))(z:α)(p:ℕ):Finset (Finset α):=
  (parityRows F p).image (fun A=>A.erase z)

theorem card_split_erase (A:Finset α)(z:α): A.card=(A.erase z).card+(if z∈A then 1 else 0):=by
  by_cases hz:z∈A
  · rw [ite_eq_left hz,card_erase_of_mem hz]
    have hp:0<A.card:=card_pos.mpr ⟨z,hz⟩
    omega
  · simp [hz]

theorem parity_erase_inj (F:Finset (Finset α))(z:α)(p:ℕ):
    Set.InjOn (fun A:Finset α=>A.erase z) (parityRows F p) := by
  intro A hA B hB he
  change A.erase z=B.erase z at he
  have ha: A.card%2=p:=(mem_filter.mp hA).2
  have hb: B.card%2=p:=(mem_filter.mp hB).2
  have hca:=card_split_erase A z
  have hcb:=card_split_erase B z
  rw [he] at hca
  by_cases hza:z∈A <;> by_cases hzb:z∈B
  · have h:=congrArg (insert z) he
    simpa [insert_erase hza,insert_erase hzb] using h
  · simp [hza,hzb] at hca hcb
    omega
  · simp [hza,hzb] at hca hcb
    omega
  · simpa [erase_eq_of_notMem hza,erase_eq_of_notMem hzb] using he

theorem parity_card (F:Finset (Finset α))(z:α):
    (paritySlice F z 0).card+(paritySlice F z 1).card=F.card:=by
  classical
  have he:parityRows F 0∪parityRows F 1=F:=by
    ext A
    simp only [parityRows,mem_union,mem_filter]
    constructor
    · tauto
    · intro h
      have ha:A.card%2=0∨A.card%2=1:=by omega
      tauto
  have hd:Disjoint (parityRows F 0) (parityRows F 1):=disjoint_left.mpr
    (fun A hA hB=>by
      have ha: A.card%2=0:=(mem_filter.mp hA).2
      have hb: A.card%2=1:=(mem_filter.mp hB).2
      omega)
  rw [paritySlice,paritySlice,card_image_of_injOn (parity_erase_inj F z 0),
    card_image_of_injOn (parity_erase_inj F z 1),←card_union_of_disjoint hd,he]

theorem parity_slice_supported {S:Finset α}{F:Finset (Finset α)}(hFS:Supported S F)
    (z:α)(p:ℕ): Supported (S.erase z) (paritySlice F z p):=by
  intro A hA
  obtain ⟨B,hB,rfl⟩:=mem_image.mp hA
  intro x hx
  exact mem_erase.mpr ⟨(mem_erase.mp hx).1,hFS _ (mem_filter.mp hB).1 (mem_erase.mp hx).2⟩

theorem parity_slice_diam {F:Finset (Finset α)}{r:ℕ}(hD:SDiameter (2*r+1) F)
    (z:α)(p:ℕ): SDiameter (2*r) (paritySlice F z p):=by
  intro A hA B hB
  obtain ⟨A',hA',rfl⟩:=mem_image.mp hA
  obtain ⟨B',hB',rfl⟩:=mem_image.mp hB
  obtain ⟨hA,mA⟩:=mem_filter.mp hA'
  obtain ⟨hB,mB⟩:=mem_filter.mp hB'
  have h:=hD _ hA _ hB
  have hf:=sdist_card_formula A' B'
  have hD0:SDist A' B'≤2*r:=by omega
  rw [sdist_split z A' B'] at hD0
  omega

theorem mem_parity_slice_iff {F:Finset (Finset α)}(z:α)(A:Finset α)(p:ℕ):
    A∈F→A.card%2=p→A.erase z∈paritySlice F z p:=
  fun hA hp=>mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,hp⟩,rfl⟩

theorem mem_of_parity_slice {F:Finset (Finset α)}(z:α)(A:Finset α)
    (h:A.erase z∈paritySlice F z (A.card%2)):A∈F:=by
  obtain ⟨B,hB,he⟩:=mem_image.mp h
  have hBp:B.card%2=A.card%2:=(mem_filter.mp hB).2
  have hca:=card_split_erase A z
  have hcb:=card_split_erase B z
  rw [he] at hcb
  have hEq:B=A:=by
    by_cases hza:z∈A <;> by_cases hzb:z∈B
    · have hh:=congrArg (insert z) he
      simpa [insert_erase hza,insert_erase hzb] using hh
    · simp [hza,hzb] at hca hcb
      omega
    · simp [hza,hzb] at hca hcb
      omega
    · simpa [erase_eq_of_notMem hza,erase_eq_of_notMem hzb] using he
  exact hEq ▸ (mem_filter.mp hB).1

theorem sxor_eq_union_of_disjoint {A B:Finset α}(h:Disjoint A B):sxor A B=A∪B:=by
  ext x
  simp only [mem_sxor,mem_union]
  have hn:¬(x∈A∧x∈B):=fun h'=>disjoint_left.mp h h'.1 h'.2
  tauto

/-- Two radius-r balls with centers distance at least two contain
a cross pair at distance at least 2r+2, provided the ambient has that size. -/
theorem far_ball_pair {S C D:Finset α}{r:ℕ}
    (hS:2*r+2≤S.card)(hC:C⊆S)(hD:D⊆S)(hc:2≤SDist C D) :
    ∃A∈Ball S r C,∃B∈Ball S r D,2*r+2≤SDist A B:=by
  classical
  by_cases hfar:2*r+2≤SDist C D
  · exact ⟨C,mem_ball.mpr ⟨hC,by simp⟩,D,mem_ball.mpr ⟨hD,by simp⟩,hfar⟩
  let T:=sxor C D
  have hTS:T⊆S:=sxor_subset hC hD
  have hcT:2≤T.card:=hc
  have hTle:T.card≤2*r+2:=by change SDist C D≤_; omega
  let q:=2*r+2-T.card
  have hq:q≤(S\T).card:=by rw [card_sdiff_of_subset hTS]; omega
  obtain ⟨U,hU,hqU⟩:=exists_subset_card_eq hq
  have hUsub:U⊆S:=hU.trans sdiff_subset
  obtain ⟨L,hL,hLc⟩:=exists_subset_card_eq (s:=U) (n:=min r U.card) (min_le_right _ _)
  let R:=U\L
  have hRsub:R⊆U:=sdiff_subset
  have hLs:L⊆S:=hL.trans hUsub
  have hRs:R⊆S:=hRsub.trans hUsub
  have hlr:L.card≤r:=by rw [hLc]; exact min_le_left _ _
  have hrr:R.card≤r:=by
    change (U\L).card≤r
    rw [card_sdiff_of_subset hL,hLc,hqU]
    have h2:q≤2*r:=by dsimp [q]; omega
    omega
  have hLR:Disjoint L R:=disjoint_left.mpr (fun x hx hy=>(mem_sdiff.mp hy).2 hx)
  have hLRU:L∪R=U:=by
    ext x
    simp only [R,mem_union,mem_sdiff]
    have h:=@hL x
    tauto
  have hTU:Disjoint T U:=disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp (hU hy)).2 hx
  refine ⟨sxor C L,mem_ball.mpr ⟨sxor_subset hC hLs,by rw [sdist_xor_center]; exact hlr⟩,
    sxor D R,mem_ball.mpr ⟨sxor_subset hD hRs,by rw [sdist_xor_center]; exact hrr⟩,?_⟩
  have hE:sxor (sxor C L) (sxor D R)=sxor T (sxor L R):=by
    ext x
    simp only [T,mem_sxor]
    tauto
  rw [sdist_eq_card,hE,sxor_eq_union_of_disjoint hLR,hLRU,sxor_eq_union_of_disjoint hTU,
    card_union_of_disjoint hTU,hqU]
  dsimp [q]
  omega

end FSS1986.DiameterProof
