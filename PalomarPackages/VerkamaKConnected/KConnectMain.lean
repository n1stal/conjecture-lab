module

public import KConnectPathDegree
public import KConnectCount

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace VerkamaOptimal
open SimpleGraph
open D5.S3.Combinatorics.Graph.Walks.MengerCertificates
noncomputable section
open scoped BigOperators

theorem bound (n k : ℕ) (hk : 1 ≤ k) (π : Equiv.Perm (Fin n))
    (hconn : KConnected (valueGraph π) k) : (k+1)*n ≤ 2*invCount π+2*k := by
  classical
  let G := valueGraph π
  have hdeg := min_degree G hconn
  by_cases hsmall : n ≤ 2*k
  · have hs : n*k ≤ ∑ v : Fin n, (nbr G Finset.univ v).card := by
      calc n*k = ∑ _v : Fin n, k := by simp
           _ ≤ _ := Finset.sum_le_sum (fun v _ => hdeg v)
    have he := degree_sum_inv π
    change (∑ v : Fin n, (nbr G Finset.univ v).card) = 2*invCount π at he
    rw [he] at hs
    have hm : (k+1)*n=n*k+n := by ring
    omega
  have hbig : 2*k ≤ n := by omega
  let A : Finset (Fin n) := low k
  let B : Finset (Fin n) := high k
  have hA : A.card=k := low_card (by omega)
  have hB : B.card=k := high_card (by omega)
  have hAB : Disjoint A B := low_high_disjoint hbig
  obtain ⟨P,hP,hd⟩ := fam_of_le G.edgeSet.ncard G rfl A B k
    (fun X hX => separator_card G hconn A B X hA hB hX)
  let a (i : Fin k) := (P i).1
  let b (i : Fin k) := (P i).2.1
  let p (i : Fin k) : G.Walk (a i) (b i) := (P i).2.2
  let S (i : Fin k) : Finset (Fin n) := (p i).support.toFinset
  let H := Finset.univ.biUnion S
  let C := A ∪ B
  have hsupp (i : Fin k) (v : Fin n) : v∈S i ↔ v∈(p i).support := List.mem_toFinset
  have hsdisj : ∀ i j, i≠j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hd i j hij v ((hsupp i v).mp hvi) ((hsupp j v).mp hvj)
  have hmemH (v : Fin n) : v∈H ↔ ∃ i, v∈S i := by simp [H]
  have ha (i : Fin k) : a i∈A := (hP i).1
  have hb (i : Fin k) : b i∈B := (hP i).2.1
  have hal (i : Fin k) : (a i).val < k := (mem_low _).mp (ha i)
  have hbh (i : Fin k) : n-k ≤ (b i).val := (mem_high _).mp (hb i)
  have has (i : Fin k) : a i∈S i := (hsupp _ _).mpr (p i).start_mem_support
  have hbs (i : Fin k) : b i∈S i := (hsupp _ _).mpr (p i).end_mem_support
  have hab (i : Fin k) : a i≠b i := by
    intro he
    exact (Finset.disjoint_left.mp hAB) (ha i) (he.symm ▸ hb i)
  have hainj : Function.Injective a := by
    intro i j he
    by_contra h
    exact (Finset.disjoint_left.mp (hsdisj i j h)) (has i) (he.symm ▸ has j)
  have hbinj : Function.Injective b := by
    intro i j he
    by_contra h
    exact (Finset.disjoint_left.mp (hsdisj i j h)) (hbs i) (he.symm ▸ hbs j)
  have hae : Finset.univ.image a = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact ha i
    · rw [Finset.card_image_of_injective _ hainj,Finset.card_univ,Fintype.card_fin,hA]
  have hbe : Finset.univ.image b = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact hb i
    · rw [Finset.card_image_of_injective _ hbinj,Finset.card_univ,Fintype.card_fin,hB]
  have hC : C⊆H := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · rw [← hae] at h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (hmemH _).mpr ⟨i,has i⟩
    · rw [← hbe] at h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (hmemH _).mpr ⟨i,hbs i⟩
  have hcard : C.card=2*k := by
    dsimp [C]
    rw [Finset.card_union_of_disjoint hAB,hA,hB]
    omega
  obtain ⟨a0,ha0,ha0max⟩ := Finset.exists_max_image A (fun v => (π.symm v).val)
    (Finset.card_pos.mp (by omega : 0<A.card))
  obtain ⟨b0,hb0,hb0min⟩ := Finset.exists_min_image B (fun v => (π.symm v).val)
    (Finset.card_pos.mp (by omega : 0<B.card))
  let U := insert a0 (insert b0 (H\C))
  have ha0C : a0∈C := Finset.mem_union.mpr (Or.inl ha0)
  have hb0C : b0∈C := Finset.mem_union.mpr (Or.inr hb0)
  have hU : U⊆H := by
    intro v hv
    simp only [U,Finset.mem_insert,Finset.mem_sdiff] at hv
    rcases hv with rfl|rfl|h
    · exact hC ha0C
    · exact hC hb0C
    · exact h.1
  have hI : H\C⊆U := by intro v hv; simp [U,hv]
  have span (v : Fin n) (i : Fin k) (halv : a i<v) (hbv : v<b i) :
      1≤(nbr G (S i) v).card := by
    by_cases hv : v∈S i
    · exact path_has_neighbor (p i) (hab i) ((hsupp _ _).mp hv)
    · obtain ⟨w,hw,he⟩ := walk_spanning_neighbor π (p i) halv hbv (fun hh => hv ((hsupp _ _).mpr hh))
      exact Finset.one_le_card.mpr ⟨w,mem_nbr.mpr ⟨(hsupp _ _).mpr hw,he⟩⟩
  have pa0 (i : Fin k) : 1≤(nbr G (S i) a0).card := by
    by_cases hmem : a0∈S i
    · exact path_has_neighbor (p i) (hab i) ((hsupp _ _).mp hmem)
    · have hne : a i≠a0 := fun h => hmem (h ▸ has i)
      have ha0l := (mem_low _).mp ha0
      by_cases hlt : a i<a0
      · apply span _ _ hlt
        have := hbh i
        change a0.val<(b i).val
        omega
      · have hpos := ha0max (a i) (ha i)
        have hpne : (π.symm (a i)).val ≠ (π.symm a0).val := fun h => hne (π.symm.injective (Fin.ext h))
        have he : G.Adj a0 (a i) := by
          change (a0<a i ∧ π.symm (a i)<π.symm a0) ∨ (a i<a0 ∧ π.symm a0<π.symm (a i))
          left
          constructor <;> omega
        exact Finset.one_le_card.mpr ⟨a i,mem_nbr.mpr ⟨has i,he⟩⟩
  have pb0 (i : Fin k) : 1≤(nbr G (S i) b0).card := by
    by_cases hmem : b0∈S i
    · exact path_has_neighbor (p i) (hab i) ((hsupp _ _).mp hmem)
    · have hne : b i≠b0 := fun h => hmem (h ▸ hbs i)
      have hb0h := (mem_high _).mp hb0
      by_cases hlt : b0<b i
      · apply span _ _ _ hlt
        have := hal i
        change (a i).val<b0.val
        omega
      · have hpos := hb0min (b i) (hb i)
        have hpne : (π.symm (b i)).val ≠ (π.symm b0).val := fun h => hne (π.symm.injective (Fin.ext h))
        have he : G.Adj b0 (b i) := by
          change (b0<b i ∧ π.symm (b i)<π.symm b0) ∨ (b i<b0 ∧ π.symm b0<π.symm (b i))
          right
          constructor <;> omega
        exact Finset.one_le_card.mpr ⟨b i,mem_nbr.mpr ⟨hbs i,he⟩⟩
  have pcentral (v : Fin n) (hv : v∉C) (i : Fin k) : 1≤(nbr G (S i) v).card := by
    have hvl : k≤v.val := by
      by_contra! h; exact hv (Finset.mem_union.mpr (Or.inl ((mem_low _).mpr h)))
    have hvh : v.val<n-k := by
      by_contra! h; exact hv (Finset.mem_union.mpr (Or.inr ((mem_high _).mpr h)))
    apply span
    · change (a i).val<v.val
      have := hal i
      omega
    · change v.val<(b i).val
      have := hbh i
      omega
  have hgood : ∀ v∈U, k+(if v∈C then 0 else 1) ≤ (nbr G H v).card := by
    intro v hv
    simp only [U,Finset.mem_insert,Finset.mem_sdiff] at hv
    rcases hv with rfl|rfl|⟨hv,hvc⟩
    · simpa [ha0C,H] using path_degree_basic G S hsdisj v pa0
    · simpa [hb0C,H] using path_degree_basic G S hsdisj v pb0
    · obtain ⟨i,hi⟩ := (hmemH v).mp hv
      have hva : v≠a i := fun h => hvc (h ▸ Finset.mem_union.mpr (Or.inl (ha i)))
      have hvb : v≠b i := fun h => hvc (h ▸ Finset.mem_union.mpr (Or.inr (hb i)))
      have htwo := path_internal_two (p i) (hP i).2.2.1 ((hsupp i v).mp hi) hva hvb
      simpa [hvc,H] using path_degree_internal G S hsdisj v (pcentral v hvc) i htwo
  have hout : ∀ v∉H, 1≤(nbr G U v).card := by
    intro v hv
    have hvc : v∉C := fun h => hv (hC h)
    let i : Fin k := ⟨0,by omega⟩
    obtain ⟨w,hw⟩ := Finset.one_le_card.mp (pcentral v hvc i)
    obtain ⟨hws,hvw⟩ := mem_nbr.mp hw
    have hwh : w∈H := (hmemH w).mpr ⟨i,hws⟩
    by_cases hwa : w∈A
    · have hwl := (mem_low _).mp hwa
      have hvl : k≤v.val := by by_contra! h; exact hvc (Finset.mem_union.mpr (Or.inl ((mem_low _).mpr h)))
      have hpos := ha0max w hwa
      have he : G.Adj v a0 := by
        have ha0l := (mem_low _).mp ha0
        change (v<w ∧ π.symm w<π.symm v) ∨ (w<v ∧ π.symm v<π.symm w) at hvw
        change (v<a0 ∧ π.symm a0<π.symm v) ∨ (a0<v ∧ π.symm v<π.symm a0)
        omega
      exact Finset.one_le_card.mpr ⟨a0,mem_nbr.mpr ⟨by simp [U],he⟩⟩
    · by_cases hwb : w∈B
      · have hwhi := (mem_high _).mp hwb
        have hvh : v.val<n-k := by by_contra! h; exact hvc (Finset.mem_union.mpr (Or.inr ((mem_high _).mpr h)))
        have hpos := hb0min w hwb
        have he : G.Adj v b0 := by
          have hb0h := (mem_high _).mp hb0
          change (v<w ∧ π.symm w<π.symm v) ∨ (w<v ∧ π.symm v<π.symm w) at hvw
          change (v<b0 ∧ π.symm b0<π.symm v) ∨ (b0<v ∧ π.symm v<π.symm b0)
          omega
        exact Finset.one_le_card.mpr ⟨b0,mem_nbr.mpr ⟨by simp [U],he⟩⟩
      · have hwc : w∉C := by simp [C,hwa,hwb]
        exact Finset.one_le_card.mpr ⟨w,mem_nbr.mpr ⟨hI (Finset.mem_sdiff.mpr ⟨hwh,hwc⟩),hvw⟩⟩
  have hh := count_from_good G H C U hC hU hI hcard hdeg hgood hout
  have he := degree_sum_inv π
  change (∑ v : Fin n, (nbr G Finset.univ v).card) = 2*invCount π at he
  rwa [he] at hh

#print axioms bound
end
end VerkamaOptimal
