module

public import HegartyUniform
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace HegartyStabilityComb
open Finset

def L (n : ℤ) := Icc (1:ℤ) ((n-1)/8)
def M (n : ℤ) := Icc ((n+7)/8) (n/4)
def Q (n : ℤ) := Icc (n/4+1) (n/2)
def T (n : ℤ) := Icc (n/2+1) n
def core (n : ℤ) := Icc ((n+7)/8) (5*n/32)
def signed (P N : Finset ℤ) := P ∪ N.image (fun z => -z)
def FourFree (S : Finset ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 4*x ≠ y+z

theorem signed_pos {P N : Finset ℤ} {x : ℤ} (hx : x ∈ P) : x ∈ signed P N :=
  Finset.mem_union_left _ hx

theorem signed_neg {P N : Finset ℤ} {x : ℤ} (hx : x ∈ N) : -x ∈ signed P N :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)

theorem swap_free {P N : Finset ℤ} (hf : FourFree (signed P N)) :
    FourFree (signed N P) := by
  intro x hx y hy z hz heq
  have inv {w : ℤ} (hw : w ∈ signed N P) : -w ∈ signed P N := by
    rcases Finset.mem_union.mp hw with hn|hp
    · exact signed_neg hn
    · rcases Finset.mem_image.mp hp with ⟨a,ha,haw⟩
      have : -w=a := by omega
      rw [this]
      exact signed_pos ha
  exact hf (-x) (inv hx) (-y) (inv hy) (-z) (inv hz) (by omega)

theorem own_free {P N : Finset ℤ} (hf : FourFree (signed P N)) :
    FourFree P := fun x hx y hy z hz => hf x (signed_pos hx) y (signed_pos hy) z (signed_pos hz)

theorem card_scaled_interval (F : Finset ℤ) (a b k : ℤ) (hk : 0 < k) (hba : a ≤ b)
    (hb : ∀ x ∈ F, a ≤ k*x ∧ k*x ≤ b) :
    k * (F.card : ℤ) ≤ b-a+k := by
  by_cases he : F.Nonempty
  · let u := F.min' he
    let v := F.max' he
    have hu := hb u (Finset.min'_mem _ _)
    have hv := hb v (Finset.max'_mem _ _)
    have hsub : F ⊆ Finset.Icc u v := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
    have huv : u ≤ v := Finset.min'_le _ _ (Finset.max'_mem _ _)
    have hc : (F.card:ℤ) ≤ (Finset.Icc u v).card := by exact_mod_cast Finset.card_le_card hsub
    rw [Int.card_Icc_of_le (a:=u) (b:=v) (by omega)] at hc
    have hmul := mul_le_mul_of_nonneg_left hc (le_of_lt hk)
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp
    omega

def addSet (A B : Finset ℤ) := (A.product B).image (fun z => z.1+z.2)
def subSet (A B : Finset ℤ) := (A.product B).image (fun z => z.1-z.2)

theorem mem_addSet {A B : Finset ℤ} {z : ℤ} :
    z ∈ addSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, a+b=z := by
  unfold addSet
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨p,hp,h⟩
    exact ⟨p.1,(Finset.mem_product.mp hp).1,p.2,(Finset.mem_product.mp hp).2,h⟩
  · rintro ⟨a,ha,b,hb,h⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,h⟩

theorem mem_subSet {A B : Finset ℤ} {z : ℤ} :
    z ∈ subSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, a-b=z := by
  unfold subSet
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨p,hp,h⟩
    exact ⟨p.1,(Finset.mem_product.mp hp).1,p.2,(Finset.mem_product.mp hp).2,h⟩
  · rintro ⟨a,ha,b,hb,h⟩
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,h⟩

theorem elementary_add (A B : Finset ℤ) (ha : A.Nonempty) (hb : B.Nonempty) :
    (A.card:ℤ)+(B.card:ℤ)-1 ≤ (addSet A B).card := by
  let a := A.max' ha
  let b := B.min' hb
  let U := A.image (fun x => x+b)
  let V := B.image (fun y => a+y)
  have hU : U.card=A.card := Finset.card_image_of_injective _ (by intro x y h; change x+b=y+b at h; omega)
  have hV : V.card=B.card := Finset.card_image_of_injective _ (by intro x y h; change a+x=a+y at h; omega)
  have hsub : U ∪ V ⊆ addSet A B := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
      exact mem_addSet.mpr ⟨x,hx,b,Finset.min'_mem _ _,he⟩
    · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
      exact mem_addSet.mpr ⟨a,Finset.max'_mem _ _,y,hy,he⟩
  have hint : (U∩V).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have val : ∀ z∈U∩V, z=a+b := by
      intro z hz
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
      obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
      have := Finset.le_max' A u hu
      have := Finset.min'_le B v hv
      omega
    rw [val x hx,val y hy]
  have h := Finset.card_union_add_card_inter U V
  have h' := Finset.card_le_card hsub
  omega

theorem elementary_sub (A B : Finset ℤ) (ha : A.Nonempty) (hb : B.Nonempty) :
    (A.card:ℤ)+(B.card:ℤ)-1 ≤ (subSet A B).card := by
  let a := A.max' ha
  let b := B.max' hb
  let U := A.image (fun x => x-b)
  let V := B.image (fun y => a-y)
  have hU : U.card=A.card := Finset.card_image_of_injective _ (by intro x y h; change x-b=y-b at h; omega)
  have hV : V.card=B.card := Finset.card_image_of_injective _ (by intro x y h; change a-x=a-y at h; omega)
  have hsub : U ∪ V ⊆ subSet A B := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
      exact mem_subSet.mpr ⟨x,hx,b,Finset.max'_mem _ _,he⟩
    · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
      exact mem_subSet.mpr ⟨a,Finset.max'_mem _ _,y,hy,he⟩
  have hint : (U∩V).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have val : ∀ z∈U∩V, z=a-b := by
      intro z hz
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
      obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
      have := Finset.le_max' A u hu
      have := Finset.le_max' B v hv
      omega
    rw [val x hx,val y hy]
  have h := Finset.card_union_add_card_inter U V
  have h' := Finset.card_le_card hsub
  omega

theorem dense_sumset (Z : Finset ℤ) (a b t : ℤ)
    (_hZ : Z ⊆ Icc a b)
    (htlo : 2*(a+((Icc a b \ Z).card:ℤ)) ≤ t)
    (hthi : t ≤ 2*(b-((Icc a b \ Z).card:ℤ))) :
    t ∈ addSet Z Z := by
  let H := Icc a b \ Z
  let h : ℤ := H.card
  let U := Icc (max a (t-b)) (min b (t-a))
  have hh : 0≤h := Int.natCast_nonneg _
  change 2*(a+h)≤t at htlo
  change t≤2*(b-h) at hthi
  have hUb : min b (t-a) - max a (t-b) ≥ 2*h := by omega
  have hUc : (U.card:ℤ)≥2*h+1 := by
    dsimp [U]
    rw [Int.card_Icc_of_le (a:=max a (t-b)) (b:=min b (t-a)) (by omega)]
    omega
  by_contra hnot
  have hsub : U ⊆ H ∪ H.image (fun x=>t-x) := by
    intro x hx
    change x∈Icc (max a (t-b)) (min b (t-a)) at hx
    have hx' := Finset.mem_Icc.mp hx
    have hxa : x∈Icc a b := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hta : t-x∈Icc a b := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    by_cases hxZ : x ∈ Z
    · have htnot : t-x ∉ Z := fun htx=>hnot (mem_addSet.mpr ⟨x,hxZ,t-x,htx,by omega⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t-x,Finset.mem_sdiff.mpr ⟨hta,htnot⟩,by omega⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxa,hxZ⟩)
  have hc := Finset.card_le_card hsub
  have hc' := Finset.card_union_le H (H.image (fun x=>t-x))
  have hIm := Finset.card_image_le (s:=H) (f:=fun x=>t-x)
  omega

/-- The key middle-interval trade-off, with an explicit bounded error and
    excluding large holes which cannot be generated by the dilate. -/
theorem middle_tradeoff (n : ℤ) (P Z : Finset ℤ) (hn : 0≤n) (hf : FourFree P)
    (hZ : Z ⊆ P ∩ M n) (u : ℤ) (hu : u∈Z) (humin : ∀ z∈Z,u≤z) :
    4*(Z.card:ℤ) ≤
      (((T n \ P).filter (fun z => z≤n-u)).card:ℤ)
      + 24576 + max (n/2-3*u) 0 := by
  have hcard := HegartyUniform.uniform_threshold Z u hu humin (n/2)
  let D := ((Z.product Z).image (fun z=>4*z.1-z.2)).filter (fun z=>n/2<z)
  have hh : D ⊆ (T n \ P).filter (fun z=>z≤n-u) := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hD : z ∈ HegartyOneSided.dilate Z Z := hz'.1
    obtain ⟨x,hx,y,hy,hxy⟩ := (HegartyOneSided.mem_dilate Z Z z).mp hD
    have hxP := (Finset.mem_inter.mp (hZ hx)).1
    have hyP := (Finset.mem_inter.mp (hZ hy)).1
    have hxM := (Finset.mem_inter.mp (hZ hx)).2
    have huM := (Finset.mem_inter.mp (hZ hu)).2
    have hxm := Finset.mem_Icc.mp hxM
    have hum := Finset.mem_Icc.mp huM
    have hymin := humin y hy
    have hzP : z ∉ P := fun hzP => hf x hxP y hyP z hzP (by omega)
    have hzle : z≤n-u := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hzP⟩,hzle⟩
  have hc := Finset.card_le_card hh
  change 4*(Z.card:ℤ) ≤ (D.card:ℤ) + 24576 + max (n/2-3*u) 0 at hcard
  omega

#print axioms dense_sumset
#print axioms middle_tradeoff
end HegartyStabilityComb
