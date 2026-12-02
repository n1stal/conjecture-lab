module

public import HegartyInitialCounts
public import HegartyFinalCounts

@[expose] public section

namespace HegartyAsymptotic
open Finset
open HegartyStabilityComb
open HegartyInitialCounts
open HegartyFinalCounts
open HegartyStep4
open HegartyMixed

def template (n : ℤ) : Finset ℤ := signed (T n∪core n) (T n)
def reflected (n : ℤ) : Finset ℤ := signed (T n) (T n∪core n)
def IsMaximum (n : ℤ) (S : Finset ℤ) : Prop :=
    S⊆Icc (-n) n ∧ FourFree S ∧
      ∀ U : Finset ℤ, U⊆Icc (-n) n → FourFree U → U.card≤S.card

/-- A single numerical consequence of the source Theorem 1.2 (o(n)
    asymptotic symmetric-difference stability), not a new axiom. -/
def AsymptoticInput : Prop :=
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀≤n → ∀ S : Finset ℤ,
      IsMaximum n S → 1000*symDist S (template n) ≤ n ∨
                         1000*symDist S (reflected n) ≤ n

def Conjecture13 : Prop :=
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Finset ℤ, IsMaximum n S →
      symDist S (template n) ≤ C ∨ symDist S (reflected n) ≤ C

def posPart (S : Finset ℤ) := S.filter (fun x=>0<x)
def negPart (S : Finset ℤ) := (S.filter (fun x=>x<0)).image (fun x=>-x)

theorem decompose (S : Finset ℤ) (hf : FourFree S) :
    signed (posPart S) (negPart S)=S := by
  have h0 : (0:ℤ)∉S := fun h=>hf 0 h 0 h 0 h (by omega)
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
      obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp hy
      have heq : x=z := by omega
      rw [heq]
      exact (Finset.mem_filter.mp hz).1
  · intro hx
    by_cases h : 0<x
    · exact signed_pos (Finset.mem_filter.mpr ⟨hx,h⟩)
    · have hneg : x<0 := by
        by_contra h'
        have hEq : x=0 := by omega
        exact h0 (hEq ▸ hx)
      have hm : -x∈negPart S := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hneg⟩)
      have hh := signed_neg (P:=posPart S) hm
      simpa using hh

theorem pos_sub (n : ℤ) (S : Finset ℤ) (h : S⊆Icc (-n) n) :
    posPart S ⊆ Icc 1 n := by
  intro x hx
  have hh := Finset.mem_filter.mp hx
  have hb := Finset.mem_Icc.mp (h hh.1)
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
theorem neg_sub (n : ℤ) (S : Finset ℤ) (h : S⊆Icc (-n) n) :
    negPart S ⊆ Icc 1 n := by
  intro x hx
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
  have hh := Finset.mem_filter.mp hy
  have hb := Finset.mem_Icc.mp (h hh.1)
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem reflected_image (P N : Finset ℤ) :
    (signed P N).image (fun x=>-x)=signed N P := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hy with hy|hy
    · exact he ▸ signed_neg hy
    · obtain ⟨z,hz,he'⟩ := Finset.mem_image.mp hy
      have heq : x=z := by omega
      exact heq ▸ signed_pos hz
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_image.mpr ⟨-x,signed_neg h,by omega⟩
    · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨y,signed_pos hy,he⟩

theorem neg_dist (S U : Finset ℤ) :
    symDist (S.image (fun x=>-x)) (U.image (fun x=>-x))=symDist S U := by
  have h : ∀ A B : Finset ℤ, (A.image (fun x=>-x))\(B.image (fun x=>-x))=(A\B).image (fun x=>-x) := by
    intro A B
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
      have ha' : a∉B := by intro hb; exact hn (he ▸ Finset.mem_image_of_mem _ hb)
      exact Finset.mem_image.mpr ⟨a,Finset.mem_sdiff.mpr ⟨ha,ha'⟩,he⟩
    · intro hx
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
      obtain ⟨haA,haB⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_sdiff.mpr ⟨he ▸ Finset.mem_image_of_mem _ haA,?_⟩
      intro hx'
      obtain ⟨b,hb,he'⟩ := Finset.mem_image.mp hx'
      have heq : b=a := by omega
      exact haB (heq ▸ hb)
  unfold symDist
  rw [h S U,h U S]
  simp only [Finset.card_image_of_injective _ (show Function.Injective (fun x : ℤ=>-x) from by intro a b h; change -a= -b at h; omega)]

theorem swap_dist (P N : Finset ℤ) (n : ℤ) :
    symDist (signed N P) (template n)=symDist (signed P N) (reflected n) := by
  have h := neg_dist (signed P N) (reflected n)
  rw [reflected_image] at h
  have hR : (reflected n).image (fun x=>-x)=template n := reflected_image _ _
  rw [hR] at h
  exact h

theorem tail_res_bound (n r : ℤ) (hr : r∈({0,1,2,3}:Finset ℤ)) :
    n-24 ≤ 8*((res (T n) r).card:ℤ) := by
  have hr' : 0≤r ∧ r<4 := by simp only [Finset.mem_insert,Finset.mem_singleton] at hr; omega
  let J := Icc (n/8+1) (n/4-1)
  have hsub : J.image (fun j=>4*j+r) ⊆ res (T n) r := by
    intro x hx
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hx
    have hJ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (by intro a b h; change 4*a+r=4*b+r at h; omega)] at hc
  have hJcard := card_Icc_eq_max (n/8+1) (n/4-1)
  change (J.card:ℤ)=_ at hJcard
  omega

theorem close_counts (P N : Finset ℤ) (n : ℤ) (hn : 1000<n)
    (hp : P⊆Icc 1 n) (hm : N⊆Icc 1 n)
    (hf : FourFree (signed P N))
    (hclose : 1000*(symDist (signed P N) (template n):ℤ)≤n) :
    FullResidues (P∩T n) ∧ FullResidues (N∩T n) ∧ N∩M n=∅ ∧ (P∩M n).Nonempty ∧ 16*gc P n≤n := by
  let d := symDist (signed P N) (template n)
  have hd : 1000*(d:ℤ)≤n := hclose
  have hT : ∀ x∈T n,0<x := by intro x hx; have h := Finset.mem_Icc.mp hx; omega
  have hcore : ∀ x∈core n,0<x := by intro x hx; have h := Finset.mem_Icc.mp hx; omega
  have hU : ∀ x∈T n∪core n,0<x := by
    intro x hx; rcases Finset.mem_union.mp hx with h|h
    · exact hT x h
    · exact hcore x h
  have hdp : d=symDist P (T n∪core n)+symDist N (T n) := by
    exact signed_dist _ _ _ _ (fun x hx=>by have h := Finset.mem_Icc.mp (hp hx); omega)
      (fun x hx=>by have h := Finset.mem_Icc.mp (hm hx); omega) hU hT
  have hgP : (T n\P).card≤d := by
    have hs : T n\P ⊆ (T n∪core n)\P := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
    have hc := Finset.card_le_card hs
    unfold symDist at hdp
    omega
  have hgN : (T n\N).card≤d := by unfold symDist at hdp; omega
  have hcoreP : (core n\P).card≤d := by
    have hs : core n\P ⊆ (T n∪core n)\P := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
    have hc := Finset.card_le_card hs
    unfold symDist at hdp
    omega
  have hfull : ∀ X : Finset ℤ, (T n\X).card≤d → FullResidues (X∩T n) := by
    intro X hX r hr
    by_contra hh
    have hs : res (T n) r ⊆ T n\X := by
      intro x hx
      have h1 := Finset.mem_filter.mp hx
      refine Finset.mem_sdiff.mpr ⟨h1.1,?_⟩
      intro hx'
      exact hh ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hx',h1.1⟩,h1.2⟩⟩
    have hc := Finset.card_le_card hs
    have hrb := tail_res_bound n r hr
    omega
  have hpc : (core n\P).card+(P∩core n).card=(core n).card := by
    have h := card_holes (P∩core n) (core n) Finset.inter_subset_right
    have he : core n\(P∩core n)=core n\P := by ext x; simp [Finset.mem_sdiff]
    rw [he] at h
    omega
  have hcb := (core_card_bounds n (by omega)).1
  have hcpos : d<(P∩core n).card := by omega
  have hZ : N∩M n=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have hbn := (Finset.mem_inter.mp hb).1
    have hbM := Finset.mem_Icc.mp (Finset.mem_inter.mp hb).2
    have hs : (P∩core n).image (fun x=>4*x+b) ⊆ T n\P := by
      intro t ht
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ht
      have hxP := (Finset.mem_inter.mp hx).1
      have hxc := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      intro htP
      exact hf x (signed_pos hxP) t (signed_pos htP) (-b) (signed_neg hbn) (by omega)
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ (by intro x y h; change 4*x+b=4*y+b at h; omega)] at hc
    omega
  refine ⟨hfull P hgP,hfull N hgN,hZ,?_,?_⟩
  · have hsub : P∩core n ⊆ P∩M n := by intro x hx; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,core_subset_M n (by omega) (Finset.mem_inter.mp hx).2⟩
    exact (Finset.card_pos.mp (by omega : 0<(P∩core n).card)).mono hsub
  · unfold gc; omega

theorem size_lower (n : ℤ) (S P N : Finset ℤ) (hn : 0<n)
    (hmax : IsMaximum n S) (hdecomp : signed P N=S)
    (hp : P⊆Icc 1 n) (hm : N⊆Icc 1 n) :
    33*n-64 ≤32*((P.card:ℤ)+(N.card:ℤ)) := by
  have h := hmax.2.2 (template n) (template_sub n (by omega)) (template_free n hn)
  have h' := template_card_lower n hn
  have hc := signed_card P N (fun x hx=>by have h := Finset.mem_Icc.mp (hp hx); omega)
    (fun x hx=>by have h := Finset.mem_Icc.mp (hm hx); omega)
  rw [hdecomp] at hc
  change (template n).card≤S.card at h
  change 33*n-64≤32*((template n).card:ℤ) at h'
  omega

/-- It suffices to prove a quantitative result for one orientation after a
    fixed threshold. The only missing input is an explicit proposition
    entailed by the original paper's asymptotic Theorem 1.2. -/
theorem from_oriented
    (hA : AsymptoticInput) (K C₀ : ℕ)
    (hlocal : ∀ n : ℕ, K≤n → 1000<n → ∀ P N : Finset ℤ,
      P⊆Icc 1 (n:ℤ) → N⊆Icc 1 (n:ℤ) → FourFree (signed P N) →
      1000*(symDist (signed P N) (template n):ℤ)≤(n:ℤ) →
      33*(n:ℤ)-64≤32*((P.card:ℤ)+(N.card:ℤ)) →
      symDist (signed P N) (template n)≤C₀) :
    Conjecture13 := by
  obtain ⟨N₀,hA⟩ := hA
  let B := max (max N₀ K) 1001
  refine ⟨max C₀ (4*B+2),?_⟩
  intro n S hmax
  by_cases hlarge : B≤n
  · have hn : 1000<n := by dsimp [B] at hlarge; omega
    let P := posPart S
    let N := negPart S
    have hdec : signed P N=S := decompose S hmax.2.1
    have hp : P⊆Icc 1 (n:ℤ) := pos_sub n S hmax.1
    have hm : N⊆Icc 1 (n:ℤ) := neg_sub n S hmax.1
    have hf : FourFree (signed P N) := by rw [hdec]; exact hmax.2.1
    have hsize := size_lower n S P N (by omega) hmax hdec hp hm
    have hK : K≤n := by dsimp [B] at hlarge; omega
    have hN₀ : N₀≤n := by dsimp [B] at hlarge; omega
    rcases hA n hN₀ S hmax with h|h
    · left
      have hclose : 1000*(symDist (signed P N) (template n):ℤ)≤(n:ℤ) := by rw [hdec]; omega
      have hb  := hlocal n hK hn P N hp hm hf hclose hsize
      rw [hdec] at hb
      omega
    · right
      have hclose : 1000*(symDist (signed N P) (template n):ℤ)≤(n:ℤ) := by
        rw [swap_dist,hdec]
        omega
      have hb := hlocal n hK hn N P hm hp (swap_free hf) hclose (by omega)
      rw [swap_dist,hdec] at hb
      omega
  · left
    have hS := Finset.card_le_card hmax.1
    have hU := Finset.card_le_card (template_sub (n:ℤ) (by omega))
    have hI := card_Icc_eq_max (-(n:ℤ)) (n:ℤ)
    have hD1 := Finset.card_le_card (Finset.sdiff_subset (s:=S) (t:=template n))
    have hD2 := Finset.card_le_card (Finset.sdiff_subset (s:=template n) (t:=S))
    unfold symDist
    change (template n).card≤(Icc (-(n:ℤ)) (n:ℤ)).card at hU
    omega

#print axioms from_oriented
#print axioms size_lower
#print axioms close_counts
#print axioms decompose
#print axioms swap_dist
end HegartyAsymptotic
