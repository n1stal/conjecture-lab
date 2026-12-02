module

public import HegartyStabilityComb
public import HegartyStep4

@[expose] public section

namespace HegartyFinalCounts
open Finset
open HegartyStabilityComb
open HegartyStep4

def symDist (S U : Finset ℤ) : ℕ := (S\U).card+(U\S).card

theorem core_subset_M (n : ℤ) (hn : 0≤n) : core n ⊆ M n := by
  intro x hx
  have hh := Finset.mem_Icc.mp hx
  exact Finset.mem_Icc.mpr ⟨hh.1,by omega⟩
theorem core_card_bounds (n : ℤ) (hn : 0≤n) :
    n-64 ≤ 32*((core n).card:ℤ) ∧ 32*((core n).card:ℤ) ≤ n+32 := by
  unfold core
  simp only [card_Icc_eq_max]
  omega
theorem tail_card_bounds (n : ℤ) (hn : 0≤n) :
    n ≤ 2*((T n).card:ℤ) ∧ 2*((T n).card:ℤ) ≤ n+1 := by
  unfold T
  simp only [card_Icc_eq_max]
  omega

theorem template_sub (n : ℤ) (hn : 0≤n) :
    signed (T n ∪ core n) (T n) ⊆ Icc (-n) n := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hx with hx|hx
    · have h := Finset.mem_Icc.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega,h.2⟩
    · have h := Finset.mem_Icc.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_Icc.mp hy
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem template_free (n : ℤ) (hn : 0<n) :
    FourFree (signed (T n ∪ core n) (T n)) := by
  intro x hx y hy z hz he
  have hcase : ∀ w∈signed (T n ∪ core n) (T n),
      (n<2*w ∧ w≤n) ∨ (8*w≥n ∧ 32*w≤5*n ∧ w∈core n) ∨ (2*w < -n ∧ -n≤w) := by
    intro w hw
    rcases Finset.mem_union.mp hw with h|h
    · rcases Finset.mem_union.mp h with ht|hc
      · have hh := Finset.mem_Icc.mp ht
        exact Or.inl ⟨by omega,hh.2⟩
      · have hh := Finset.mem_Icc.mp hc
        exact Or.inr (Or.inl ⟨by omega,by omega,hc⟩)
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      have hh := Finset.mem_Icc.mp hu
      exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  rcases hcase x hx with h|h|h <;> rcases hcase y hy with hy|hy|hy <;> rcases hcase z hz with hz|hz|hz <;> omega

theorem signed_card (P N : Finset ℤ) (hp : ∀ x∈P,0<x) (hn : ∀ x∈N,0<x) :
    (signed P N).card=P.card+N.card := by
  have hdisj : Disjoint P (N.image (fun z=>-z)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y,hyN,he⟩ := Finset.mem_image.mp hy
    have h1 := hp x hx
    have h2 := hn y hyN
    omega
  rw [signed,Finset.card_union_of_disjoint hdisj,Finset.card_image_of_injective _ (by intro x y h; change -x = -y at h; omega)]

theorem template_card_lower (n : ℤ) (hn : 0<n) :
    33*n-64 ≤ 32*((signed (T n ∪ core n) (T n)).card:ℤ) := by
  have hT : ∀ x∈T n,0<x := by intro x hx; have h := Finset.mem_Icc.mp hx; omega
  have hcore : ∀ x∈core n,0<x := by intro x hx; have h := Finset.mem_Icc.mp hx; omega
  have hdisj : Disjoint (T n) (core n) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := Finset.mem_Icc.mp hx
    have h2 := Finset.mem_Icc.mp hy
    omega
  have hP : ∀ x∈T n∪core n,0<x := by
    intro x hx; rcases Finset.mem_union.mp hx with h|h
    · exact hT x h
    · exact hcore x h
  rw [signed_card _ _ hP hT,Finset.card_union_of_disjoint hdisj]
  have h1 := (tail_card_bounds n (by omega)).1
  have h2 := (core_card_bounds n (by omega)).1
  omega
theorem extra_middle (P : Finset ℤ) (n a : ℤ) (hf : FourFree P) (ha : a∈P∩M n) :
    32*((((P∩M n)\core n).card):ℤ) ≤ 32*((T n\P).card:ℤ)+8*a-n+32 := by
  let E := (P∩M n)\core n
  let E1 := E.filter (fun x => n/2 < 4*x-a)
  let E2 := E.filter (fun x => ¬n/2 < 4*x-a)
  have hp := card_filter_pair E (fun x => n/2<4*x-a)
  have ha' := Finset.mem_Icc.mp (Finset.mem_inter.mp ha).2
  have haP := (Finset.mem_inter.mp ha).1
  have hE1 : (E1.image (fun x => 4*x-a)) ⊆ T n\P := by
    intro y hy
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hy
    have hx' := Finset.mem_filter.mp hx
    have hxM := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx'.1).1).2
    have hxP := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx'.1).1).1
    have hyP : y∉P := by
      intro hyP
      exact hf x hxP a haP y hyP (by omega)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hyP⟩
  have hcardE1 := Finset.card_le_card hE1
  rw [Finset.card_image_of_injective _ (by intro x y h; change 4*x-a=4*y-a at h; omega)] at hcardE1
  have hE2 : ∀ x∈E2, 5*n ≤ 32*x ∧ 32*x ≤ 4*n+8*a := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hx0 := Finset.mem_sdiff.mp hx'.1
    have hm := Finset.mem_Icc.mp (Finset.mem_inter.mp hx0.1).2
    have hnc : ¬((n+7)/8 ≤ x ∧ x ≤ 5*n/32) := fun h => hx0.2 (Finset.mem_Icc.mpr h)
    omega
  have hE2card := card_scaled_interval E2 (5*n) (4*n+8*a) 32 (by omega) (by omega) hE2
  change E1.card+E2.card=E.card at hp
  change 32*(E.card:ℤ)≤_
  omega

theorem inner_missing (P : Finset ℤ) (n : ℤ) (hn : 0≤n) :
    (((core n)\P).card:ℤ) = ((core n).card:ℤ) - ((P∩M n).card:ℤ) + (((P∩M n)\core n).card:ℤ) := by
  have h := card_holes (P∩core n) (core n) (Finset.inter_subset_right)
  have h' := card_holes ((P∩M n)∩core n) (P∩M n) Finset.inter_subset_left
  have heq : ((P∩M n)∩core n)=P∩core n := by
    ext x; simp only [Finset.mem_inter]; constructor
    · rintro ⟨⟨hp,hm⟩,hc⟩; exact ⟨hp,hc⟩
    · rintro ⟨hp,hc⟩; exact ⟨⟨hp,core_subset_M n hn hc⟩,hc⟩
  have hdiff : core n \ (P∩core n)=core n\P := by ext x; simp [Finset.mem_sdiff]
  have hdiff' : (P∩M n) \ ((P∩M n)∩core n)= (P∩M n)\core n := by ext x; simp [Finset.mem_sdiff,Finset.mem_inter]; tauto
  rw [hdiff] at h
  rw [hdiff',heq] at h'
  omega

theorem pairwise_partition (n : ℤ) (X : Finset ℤ) (hx : X⊆Icc 1 n) (_hn : 0≤n) :
    (X∩L n) ∪ (X∩M n) ∪ (X∩Q n) ∪ (X∩T n) = X := by
  ext x
  simp only [Finset.mem_union,Finset.mem_inter]
  constructor
  · rintro (((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩)|⟨h,_⟩) <;> exact h
  · intro hx'
    have hh := Finset.mem_Icc.mp (hx hx')
    have h : x∈L n ∨ x∈M n ∨ x∈Q n ∨ x∈T n := by
      simp only [L,M,Q,T,Finset.mem_Icc]
      omega
    tauto
theorem split_total (n : ℤ) (X : Finset ℤ) (hx : X⊆Icc 1 n) (hn : 0≤n) :
    X.card=(X∩L n).card+(X∩M n).card+(X∩Q n).card+(X∩T n).card := by
  have hd1 : Disjoint (X∩L n) (X∩M n) := by
    rw [Finset.disjoint_left]; intro x h h'
    have hh := Finset.mem_Icc.mp (Finset.mem_inter.mp h).2
    have hh' := Finset.mem_Icc.mp (Finset.mem_inter.mp h').2
    omega
  have hd2 : Disjoint ((X∩L n)∪(X∩M n)) (X∩Q n) := by
    rw [Finset.disjoint_left]; intro x h h'
    have hh' := Finset.mem_Icc.mp (Finset.mem_inter.mp h').2
    rcases Finset.mem_union.mp h with h|h <;> have hh := Finset.mem_Icc.mp (Finset.mem_inter.mp h).2 <;> omega
  have hd3 : Disjoint (((X∩L n)∪(X∩M n))∪(X∩Q n)) (X∩T n) := by
    rw [Finset.disjoint_left]; intro x h h'
    have hh' := Finset.mem_Icc.mp (Finset.mem_inter.mp h').2
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h <;> have hh := Finset.mem_Icc.mp (Finset.mem_inter.mp h).2 <;> omega
    · have hh := Finset.mem_Icc.mp (Finset.mem_inter.mp h).2; omega
  have he := congrArg Finset.card (pairwise_partition n X hx hn)
  rw [Finset.card_union_of_disjoint hd3,Finset.card_union_of_disjoint hd2,Finset.card_union_of_disjoint hd1] at he
  exact he.symm
theorem signed_diff (P N U V : Finset ℤ)
    (hp : ∀ x∈P,0<x) (hn : ∀ x∈N,0<x) (hu : ∀ x∈U,0<x) (hv : ∀ x∈V,0<x) :
    signed P N \ signed U V = signed (P\U) (N\V) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hnx⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hx with hpX|hnX
    · exact signed_pos (Finset.mem_sdiff.mpr ⟨hpX,fun h=>hnx (signed_pos h)⟩)
    · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hnX
      have hnV : y∉V := by intro h; exact hnx (he ▸ signed_neg h)
      exact he ▸ signed_neg (Finset.mem_sdiff.mpr ⟨hy,hnV⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with hpX|hnX
    · obtain ⟨hpX,hno⟩ := Finset.mem_sdiff.mp hpX
      refine Finset.mem_sdiff.mpr ⟨signed_pos hpX,?_⟩
      intro hx'
      rcases Finset.mem_union.mp hx' with h|h
      · exact hno h
      · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
        have h1 := hp x hpX
        have h2 := hv y hy
        omega
    · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hnX
      obtain ⟨hyN,hno⟩ := Finset.mem_sdiff.mp hy
      refine Finset.mem_sdiff.mpr ⟨he ▸ signed_neg hyN,?_⟩
      intro hx'
      rcases Finset.mem_union.mp hx' with h|h
      · have h1 := hu x h
        have h2 := hn y hyN
        omega
      · obtain ⟨z,hz,he'⟩ := Finset.mem_image.mp h
        have heq : y=z := by omega
        exact hno (heq ▸ hz)

theorem signed_dist (P N U V : Finset ℤ)
    (hp : ∀ x∈P,0<x) (hn : ∀ x∈N,0<x) (hu : ∀ x∈U,0<x) (hv : ∀ x∈V,0<x) :
    symDist (signed P N) (signed U V) = symDist P U + symDist N V := by
  unfold symDist
  rw [signed_diff _ _ _ _ hp hn hu hv,signed_diff _ _ _ _ hu hv hp hn,
      signed_card _ _ (fun x hx=>hp x (Finset.mem_sdiff.mp hx).1) (fun x hx=>hn x (Finset.mem_sdiff.mp hx).1),
      signed_card _ _ (fun x hx=>hu x (Finset.mem_sdiff.mp hx).1) (fun x hx=>hv x (Finset.mem_sdiff.mp hx).1)]
  omega

theorem template_dist (P N : Finset ℤ) (n : ℤ) (hn : 0<n)
    (hp : P⊆Icc 1 n) (hm : N⊆Icc 1 n) (hmid : N∩M n=∅) :
    symDist (signed P N) (signed (T n∪core n) (T n)) =
      (T n\P).card+(T n\N).card+
      (P∩L n).card+(N∩L n).card+(P∩Q n).card+(N∩Q n).card+
      ((P∩M n)\core n).card+(core n\P).card := by
  have hT : ∀ x∈T n,0<x := by intro x hx; have h := Finset.mem_Icc.mp hx; omega
  have hcore : ∀ x∈core n,0<x := by intro x hx; have h := Finset.mem_Icc.mp hx; omega
  have hU : ∀ x∈T n∪core n,0<x := by
    intro x hx; rcases Finset.mem_union.mp hx with h|h
    · exact hT x h
    · exact hcore x h
  rw [signed_dist _ _ _ _ (fun x hx=>by have h := Finset.mem_Icc.mp (hp hx); omega)
    (fun x hx=>by have h := Finset.mem_Icc.mp (hm hx); omega) hU hT]
  unfold symDist
  have hTcore : Disjoint (T n\P) (core n\P) := by
    rw [Finset.disjoint_left]; intro x hx hy
    have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hy).1
    omega
  have hmiss : (T n∪core n)\P =(T n\P)∪(core n\P) := by
    ext x; simp only [Finset.mem_union,Finset.mem_sdiff]; tauto
  rw [hmiss,Finset.card_union_of_disjoint hTcore]
  -- Both sides are counted through the four disjoint magnitude intervals.
  have hPP : P\(T n∪core n)=(P∩L n)∪(P∩Q n)∪((P∩M n)\core n) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,L,M,Q,T,core,Finset.mem_Icc]
    constructor
    · rintro ⟨hx,hnot⟩
      have hh := Finset.mem_Icc.mp (hp hx)
      have ht : ¬(n/2+1≤x ∧ x≤n) := fun h=>hnot (Or.inl h)
      have hc : ¬((n+7)/8≤x ∧ x≤5*n/32) := fun h=>hnot (Or.inr h)
      by_cases hL : x≤(n-1)/8
      · exact Or.inl (Or.inl ⟨hx,hh.1,hL⟩)
      by_cases hQ : n/4+1≤x
      · exact Or.inl (Or.inr ⟨hx,hQ,by omega⟩)
      exact Or.inr ⟨⟨hx,by omega,by omega⟩,hc⟩
    · rintro ((⟨hx,hL⟩|⟨hx,hQ⟩)|⟨⟨hx,hM⟩,hc⟩)
      · exact ⟨hx,by intro h; rcases h with h|h <;> omega⟩
      · exact ⟨hx,by intro h; rcases h with h|h <;> omega⟩
      · refine ⟨hx,?_⟩
        intro h
        rcases h with h|h
        · omega
        · exact hc h
  have hd1 : Disjoint (P∩L n) (P∩Q n) := by
    rw [Finset.disjoint_left]; intro x h h'
    have h1 := Finset.mem_Icc.mp (Finset.mem_inter.mp h).2
    have h2 := Finset.mem_Icc.mp (Finset.mem_inter.mp h').2
    omega
  have hd2 : Disjoint ((P∩L n)∪(P∩Q n)) ((P∩M n)\core n) := by
    rw [Finset.disjoint_left]; intro x h h'
    have h2 := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h').1).2
    rcases Finset.mem_union.mp h with h|h <;> have h1 := Finset.mem_Icc.mp (Finset.mem_inter.mp h).2 <;> omega
  have hNN : N\T n=(N∩L n)∪(N∩Q n) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,L,Q,T,Finset.mem_Icc]
    constructor
    · rintro ⟨hx,hnot⟩
      have hh := Finset.mem_Icc.mp (hm hx)
      have hM : ¬((n+7)/8≤x ∧ x≤n/4) := by
        intro h
        have h' : x∈N∩M n := Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr h⟩
        rw [hmid] at h'
        simp at h'
      by_cases hL : x≤(n-1)/8
      · exact Or.inl ⟨hx,hh.1,hL⟩
      exact Or.inr ⟨hx,by omega,by omega⟩
    · rintro (⟨hx,hL⟩|⟨hx,hQ⟩)
      · exact ⟨hx,by intro h; omega⟩
      · exact ⟨hx,by intro h; omega⟩
  have hd3 : Disjoint (N∩L n) (N∩Q n) := by
    rw [Finset.disjoint_left]; intro x h h'
    have h1 := Finset.mem_Icc.mp (Finset.mem_inter.mp h).2
    have h2 := Finset.mem_Icc.mp (Finset.mem_inter.mp h').2
    omega
  rw [hPP,Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,hNN,Finset.card_union_of_disjoint hd3]
  omega

#print axioms template_free
#print axioms template_card_lower
#print axioms extra_middle
#print axioms inner_missing
#print axioms template_dist

end HegartyFinalCounts
