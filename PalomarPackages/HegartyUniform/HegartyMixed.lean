module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset
open scoped BigOperators
namespace HegartyMixed
def dilate (X Y : Finset ℤ) : Finset ℤ := (X.product Y).image (fun z => 4 * z.1 - z.2)
def MixedBound (D : ℤ) : Prop := ∀ X Y : Finset ℤ, X.Nonempty → X ⊆ Y → 4*(X.card:ℤ)+(Y.card:ℤ)≤((dilate X Y).card:ℤ)+D
def ScaledBound (a D : ℤ) : Prop := ∀ X Y : Finset ℤ, X.Nonempty → X ⊆ Y → a*(X.card:ℤ)+5*(Y.card:ℤ) ≤ 5*((dilate X Y).card:ℤ)+D
def res (Y : Finset ℤ) (r : ℤ) := Y.filter (fun y => y % 4 = r)
def rs (Y : Finset ℤ) := Y.image (fun y => y % 4)
def norm (Y : Finset ℤ) (r : ℤ) := (res Y r).image (fun y => y / 4)
theorem mem_dilate {X Y : Finset ℤ} {z : ℤ} : z ∈ dilate X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, 4*x-y=z := by
  simp only [dilate, Finset.mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, hxy, h⟩
    exact ⟨x,(Finset.mem_product.mp hxy).1,y,(Finset.mem_product.mp hxy).2,h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,h⟩
theorem dilate_mono {X Y X' Y' : Finset ℤ} (hx : X ⊆ X') (hy : Y ⊆ Y') : dilate X Y ⊆ dilate X' Y' := by
  intro z hz
  obtain ⟨x,xx,y,yy,h⟩ := mem_dilate.mp hz
  exact mem_dilate.mpr ⟨x,hx xx,y,hy yy,h⟩
theorem elementary (X Y : Finset ℤ) (hx : X.Nonempty) (hy : Y.Nonempty) :
    (X.card:ℤ)+(Y.card:ℤ)-1 ≤ ((dilate X Y).card:ℤ) := by
  let x := X.max' hx
  let y := Y.max' hy
  let U := X.image (fun u => 4*u-y)
  let V := Y.image (fun v => 4*x-v)
  have hU : U.card = X.card := Finset.card_image_of_injective _ (by intro a b h; change 4*a-y=4*b-y at h; omega)
  have hV : V.card = Y.card := Finset.card_image_of_injective _ (by intro a b h; change 4*x-a=4*x-b at h; omega)
  have hsub : U ∪ V ⊆ dilate X Y := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      exact mem_dilate.mpr ⟨u, hu, y, Finset.max'_mem _ _, rfl⟩
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      exact mem_dilate.mpr ⟨x, Finset.max'_mem _ _, v, hv, rfl⟩
  have hI : (U ∩ V).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have hval : ∀ z ∈ U ∩ V, z = 4*x-y := by
      intro z hz
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
      obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
      have h1 : u ≤ x := Finset.le_max' _ _ hu
      have h2 : v ≤ y := Finset.le_max' _ _ hv
      omega
    rw [hval a ha, hval b hb]
  have hcard := Finset.card_union_add_card_inter U V
  have hh := Finset.card_le_card hsub
  omega
theorem res_sub (Y : Finset ℤ) (r : ℤ) : res Y r ⊆ Y := Finset.filter_subset _ _
theorem res_mono {X Y : Finset ℤ} (h : X ⊆ Y) (r : ℤ) : res X r ⊆ res Y r := by
  intro a ha
  exact Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
theorem res_nonempty {Y : Finset ℤ} {r : ℤ} : (res Y r).Nonempty ↔ r ∈ rs Y := by
  simp only [res, rs, Finset.Nonempty, Finset.mem_filter, Finset.mem_image]
theorem mem_rs_range {Y : Finset ℤ} {r : ℤ} (h : r ∈ rs Y) : 0 ≤ r ∧ r < 4 := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  omega
theorem rs_subset (Y : Finset ℤ) : rs Y ⊆ ({0,1,2,3} : Finset ℤ) := by
  intro r hr
  have h := mem_rs_range hr
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
theorem rs_card_le (Y : Finset ℤ) : (rs Y).card ≤ 4 := by
  have h := Finset.card_le_card (rs_subset Y)
  have h4 : ({0,1,2,3}:Finset ℤ).card = 4 := by decide
  omega
theorem res_card_sum (Y : Finset ℤ) : ∑ r ∈ rs Y, (res Y r).card = Y.card := by
  exact (Finset.card_eq_sum_card_fiberwise (s := Y) (t := rs Y) (f := fun y : ℤ => y % 4) (by intro a ha; exact Finset.mem_image_of_mem _ ha)).symm
theorem res_card_sum_on {X Y : Finset ℤ} (h : X ⊆ Y) : ∑ r ∈ rs Y, (res X r).card = X.card := by
  exact (Finset.card_eq_sum_card_fiberwise (s := X) (t := rs Y) (f := fun y : ℤ => y % 4) (by intro a ha; exact Finset.mem_image_of_mem _ (h ha))).symm
theorem res_dilate_disj (X Y : Finset ℤ) : (↑(rs Y):Set ℤ).PairwiseDisjoint (fun r => dilate X (res Y r)) := by
  intro r hr s hs hrs
  change Disjoint (dilate X (res Y r)) (dilate X (res Y s))
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨x,hx,y,hy,h⟩ := mem_dilate.mp hz
  obtain ⟨x',hx',y',hy',h'⟩ := mem_dilate.mp hz'
  have h1 : y % 4 = r := (Finset.mem_filter.mp hy).2
  have h2 : y' % 4 = s := (Finset.mem_filter.mp hy').2
  omega
theorem partition_bound (X Y : Finset ℤ) :
    (∑ r ∈ rs Y, (dilate X (res Y r)).card) ≤ (dilate X Y).card := by
  rw [← Finset.card_biUnion (res_dilate_disj X Y)]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨r,hr,hz⟩ := Finset.mem_biUnion.mp hz
  exact dilate_mono (by simp) (res_sub Y r) hz
theorem sum_le_sum_int {α : Type} [DecidableEq α] (s : Finset α) (f g : α → ℤ) (h : ∀ a ∈ s, f a ≤ g a) : ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hh := h a (Finset.mem_insert_self _ _)
      have hi := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
      omega
theorem cast_sum_nat {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℕ) : ((∑ a ∈ s, f a : ℕ):ℤ) = ∑ a ∈ s, (f a:ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp [Finset.sum_insert ha, ih]
theorem basic_res (X Y : Finset ℤ) (hx : X.Nonempty) :
    ((rs Y).card:ℤ)*(X.card:ℤ)+(Y.card:ℤ)-(rs Y).card ≤ (dilate X Y).card := by
  have h := partition_bound X Y
  have hs : (∑ r ∈ rs Y, ((X.card:ℤ)+(res Y r).card-1)) ≤
      ∑ r ∈ rs Y, ((dilate X (res Y r)).card:ℤ) := by
    apply sum_le_sum_int
    intro r hr
    exact elementary X (res Y r) hx (res_nonempty.mpr hr)
  have hr : ∑ r ∈ rs Y, ((res Y r).card:ℤ) = (Y.card:ℤ) := by
    rw [← cast_sum_nat, res_card_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  rw [hr] at hs
  have hh : ((∑ r ∈ rs Y, (dilate X (res Y r)).card : ℕ):ℤ) ≤ ((dilate X Y).card:ℤ) := by omega
  rw [cast_sum_nat] at hh
  linarith
theorem affine_card (X : Finset ℤ) (a b : ℤ) (ha : a ≠ 0) :
    (X.image (fun x => a*x+b)).card = X.card := by
  apply Finset.card_image_of_injective
  intro x y h
  change a*x+b=a*y+b at h
  have H : a*(x-y)=0 := by nlinarith
  rcases mul_eq_zero.mp H with h0|h0
  · exact False.elim (ha h0)
  · omega
theorem affine_dilate (X Y : Finset ℤ) (a b : ℤ) :
    dilate (X.image (fun x => a*x+b)) (Y.image (fun y => a*y+b)) =
      (dilate X Y).image (fun z => a*z+3*b) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,v,hv,h⟩ := mem_dilate.mp hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_image.mpr
    refine ⟨4*x-y,mem_dilate.mpr ⟨x,hx,y,hy,rfl⟩,?_⟩
    nlinarith
  · intro hz
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hz
    obtain ⟨x,hx,y,hy,h⟩ := mem_dilate.mp ht
    refine mem_dilate.mpr ⟨a*x+b,Finset.mem_image_of_mem _ hx,a*y+b,Finset.mem_image_of_mem _ hy,?_⟩
    rw [← h] at he
    nlinarith
theorem norm_image (Y : Finset ℤ) (r : ℤ) :
    (norm Y r).image (fun x => 4*x+r) = res Y r := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hz
    obtain ⟨v,hv,hvu⟩ := Finset.mem_image.mp hu
    have hmod := (Finset.mem_filter.mp hv).2
    have hEq : z=v := by omega
    simpa [hEq] using hv
  · intro hz
    refine Finset.mem_image.mpr ⟨z/4,Finset.mem_image_of_mem _ hz,?_⟩
    have hmod := (Finset.mem_filter.mp hz).2
    omega
theorem norm_card (Y : Finset ℤ) (r : ℤ) : (norm Y r).card = (res Y r).card := by
  rw [← norm_image Y r, affine_card _ 4 r (by decide)]
theorem norm_mono {X Y : Finset ℤ} (h : X ⊆ Y) (r : ℤ) : norm X r ⊆ norm Y r := by
  exact Finset.image_subset_image (res_mono h r)
theorem norm_dilate_card (X Y : Finset ℤ) (r : ℤ) :
    (dilate (norm X r) (norm Y r)).card = (dilate (res X r) (res Y r)).card := by
  rw [← norm_image X r, ← norm_image Y r, affine_dilate, affine_card _ 4 (3*r) (by decide)]
theorem split_dilate_disj (X X' Y : Finset ℤ) (r : ℤ) :
    Disjoint (dilate X (res Y r)) (dilate X' (Y \ res Y r)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨x,hx,y,hy,h⟩ := mem_dilate.mp hz
  obtain ⟨x',hx',y',hy',h'⟩ := mem_dilate.mp hz'
  have hy0 := (Finset.mem_filter.mp hy).2
  obtain ⟨hy',hn⟩ := Finset.mem_sdiff.mp hy'
  have hne : y'%4 ≠ r := by
    intro hEq
    exact hn (Finset.mem_filter.mpr ⟨hy',hEq⟩)
  omega
theorem split_card (X _Y : Finset ℤ) (r : ℤ) :
    (X \ res X r).card + (res X r).card = X.card := by
  rw [Finset.card_sdiff_of_subset (res_sub X r)]
  have h := Finset.card_le_card (res_sub X r)
  omega
theorem split_subset {X Y : Finset ℤ} (h : X ⊆ Y) (r : ℤ) :
    X \ res X r ⊆ Y \ res Y r := by
  intro x hx
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hx
  refine Finset.mem_sdiff.mpr ⟨h h1,?_⟩
  intro hr
  exact h2 (Finset.mem_filter.mpr ⟨h1,(Finset.mem_filter.mp hr).2⟩)
theorem split_bound (X X' Y : Finset ℤ) (r : ℤ) (h : X' ⊆ X) :
    (dilate X (res Y r)).card + (dilate X' (Y \ res Y r)).card ≤ (dilate X Y).card := by
  rw [← Finset.card_union_of_disjoint (split_dilate_disj X X' Y r)]
  apply Finset.card_le_card
  intro z hz
  rcases Finset.mem_union.mp hz with hz|hz
  · exact dilate_mono (by simp) (res_sub Y r) hz
  · exact dilate_mono h Finset.sdiff_subset hz
theorem grow_bound (X Y : Finset ℤ) (r : ℤ) (hx : res X r ⊆ X) :
    (dilate (res X r) (res Y r)).card + (dilate X (res Y r) \ dilate (res X r) (res Y r)).card =
      (dilate X (res Y r)).card := by
  have h := dilate_mono hx (show res Y r ⊆ res Y r from fun _ h => h)
  rw [Finset.card_sdiff_of_subset h]
  have hh := Finset.card_le_card h
  omega
def HasOddGap (Y : Finset ℤ) : Prop := ∃ x ∈ Y, ∃ y ∈ Y, (x-y)%2=1
theorem normalized_lift (a D : ℤ) (ha : a ≤ 20) (hD : 20 ≤ D)
    (H : ∀ X Y : Finset ℤ, X.Nonempty → X ⊆ Y → HasOddGap Y →
          a*(X.card:ℤ)+5*(Y.card:ℤ) ≤ 5*((dilate X Y).card:ℤ)+D) :
    ScaledBound a D := by
  have hb : ∀ n : ℕ, ∀ X Y : Finset ℤ, X.Nonempty → X ⊆ Y →
      ∀ lo : ℤ, (∀ y ∈ Y, lo ≤ y ∧ y ≤ lo+(n:ℤ)) →
        a*(X.card:ℤ)+5*(Y.card:ℤ) ≤ 5*((dilate X Y).card:ℤ)+D := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X Y hx hxy lo hy
      by_cases hg : HasOddGap Y
      · exact H X Y hx hxy hg
      by_cases hn : n=0
      · have hY : Y.card ≤ 1 := Finset.card_le_one.mpr (by intro u hu v hv; have h1 := hy u hu; have h2 := hy v hv; omega)
        have hX : X.card ≤ 1 := le_trans (Finset.card_le_card hxy) hY
        have hpos := hx.card_pos
        have hYpos := (hx.mono hxy).card_pos
        have he := elementary X Y hx (hx.mono hxy)
        have heq1 : X.card=1 := by omega
        have heq2 : Y.card=1 := by omega
        rw [heq1,heq2] at he ⊢
        push_cast at he ⊢
        omega
      · obtain ⟨y0,hy0⟩ := hx.mono hxy
        let r := (y0-lo)%2
        let X' := X.image (fun x => (x-lo)/2)
        let Y' := Y.image (fun y => (y-lo)/2)
        have hmod : ∀ y ∈ Y, (y-lo)%2=r := by
          intro y hmem
          by_contra hne
          have h1 : (y-y0)%2=1 := by dsimp [r] at hne; omega
          exact hg ⟨y,hmem,y0,hy0,h1⟩
        have haff : ∀ Z : Finset ℤ, Z ⊆ Y →
            (Z.image (fun x => (x-lo)/2)).image (fun x => 2*x+(lo+r))=Z := by
          intro Z hZ
          ext z
          constructor
          · intro hz
            obtain ⟨t,ht,h⟩ := Finset.mem_image.mp hz
            obtain ⟨u,hu,huEq⟩ := Finset.mem_image.mp ht
            have hmodu := hmod u (hZ hu)
            have hEq : z=u := by omega
            simpa [hEq] using hu
          · intro hz
            refine Finset.mem_image.mpr ⟨(z-lo)/2,Finset.mem_image_of_mem _ hz,?_⟩
            have hmodz := hmod z (hZ hz)
            omega
        have hX : X'.image (fun x => 2*x+(lo+r))=X := haff X hxy
        have hY : Y'.image (fun x => 2*x+(lo+r))=Y := haff Y (by simp)
        have hx' : X'.Nonempty := hx.image _
        have hxy' : X' ⊆ Y' := Finset.image_subset_image hxy
        have hbounds : ∀ y ∈ Y', (0:ℤ) ≤ y ∧ y ≤ ((n/2:ℕ):ℤ) := by
          intro y hmem
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hmem
          have hz1 := hy z hz
          omega
        have hsmall : n/2 < n := by omega
        have hI := ih (n/2) hsmall X' Y' hx' hxy' 0 (by simpa using hbounds)
        rw [← hX, ← hY, affine_dilate, affine_card _ 2 (lo+r) (by decide),
          affine_card _ 2 (lo+r) (by decide), affine_card _ 2 (3*(lo+r)) (by decide)]
        exact hI
  intro X Y hx hxy
  have hy := hx.mono hxy
  let lo := Y.min' hy
  let hi := Y.max' hy
  have hle : lo ≤ hi := Finset.min'_le _ _ (Finset.max'_mem _ _)
  exact hb (hi-lo).toNat X Y hx hxy lo (by intro y hmem; have h1 : lo≤y := Finset.min'_le _ _ hmem; have h2 : y≤hi := Finset.le_max' _ _ hmem; omega)
theorem odd_rs_card {Y : Finset ℤ} (hg : HasOddGap Y) : 2 ≤ (rs Y).card := by
  obtain ⟨u,hu,v,hv,h⟩ := hg
  by_contra hh
  have hc : (rs Y).card ≤ 1 := by omega
  have he := Finset.card_le_one.mp hc (u%4) (Finset.mem_image_of_mem _ hu) (v%4) (Finset.mem_image_of_mem _ hv)
  omega
theorem rs_has_odd_shift {Y : Finset ℤ} (hg : HasOddGap Y) (r : ℤ) :
    ∃ h ∈ rs Y, (h-r)%2=1 := by
  obtain ⟨u,hu,v,hv,h⟩ := hg
  by_cases H : (u%4-r)%2=1
  · exact ⟨u%4,Finset.mem_image_of_mem _ hu,H⟩
  · exact ⟨v%4,Finset.mem_image_of_mem _ hv,by omega⟩
theorem base_bound : ScaledBound 10 20 := by
  apply normalized_lift 10 20 (by decide) (by decide)
  intro X Y hx hxy hg
  have h := basic_res X Y hx
  have h1 := odd_rs_card hg
  have h2 := rs_card_le Y
  nlinarith
theorem closure_full (Z : Finset ℤ) (hz : Z.Nonempty) (s : ℤ) (hs : s%2=1)
    (hcl : ∀ r ∈ rs Z, (r-s)%4 ∈ rs Z) : (rs Z).card = 4 := by
  obtain ⟨z,hz⟩ := hz
  let a := z%4
  have ha : a ∈ rs Z := Finset.mem_image_of_mem _ hz
  have h1 := hcl a ha
  have h2 := hcl ((a-s)%4) h1
  have h3 := hcl (((a-s)%4-s)%4) h2
  have h2' : (a-2*s)%4 ∈ rs Z := by
    have hEq : ((a-s)%4-s)%4=(a-2*s)%4 := by omega
    rwa [hEq] at h2
  have h3' : (a-3*s)%4 ∈ rs Z := by
    have hEq : (((a-s)%4-s)%4-s)%4=(a-3*s)%4 := by omega
    rwa [hEq] at h3
  have hsub : ({0,1,2,3}:Finset ℤ) ⊆ rs Z := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    have hbound := mem_rs_range ha
    have ha4 : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    have hs4 : s%4=1 ∨ s%4=3 := by omega
    have he : r=a ∨ r=(a-s)%4 ∨ r=(a-2*s)%4 ∨ r=(a-3*s)%4 := by
      rcases ha4 with ha0|ha1|ha2|ha3 <;> rcases hs4 with hs1|hs3 <;> omega
    rcases he with rfl|rfl|rfl|rfl
    · exact ha
    · exact h1
    · exact h2'
    · exact h3'
  have hh := Finset.card_le_card hsub
  have h4 : ({0,1,2,3}:Finset ℤ).card = 4 := by decide
  have hle := rs_card_le Z
  omega
theorem growth (X Y : Finset ℤ) (_hxy : X ⊆ Y) (hg : HasOddGap Y) (j : ℤ)
    (hj : j ∈ rs Y) (hnf : (rs (norm Y j)).card < 4)
    (hlarge : ∀ r ∈ rs Y, (X.card:ℤ) < 5*(res X r).card) :
    (X.card:ℤ) < 5*((dilate X (res Y j) \ dilate (res X j) (res Y j)).card:ℤ) := by
  let New := dilate X (res Y j) \ dilate (res X j) (res Y j)
  change (X.card:ℤ)<5*(New.card:ℤ)
  by_contra hnot
  have hnot' : 5*(New.card:ℤ) ≤ (X.card:ℤ) := by omega
  obtain ⟨h,hh,hs⟩ := rs_has_odd_shift hg j
  have hsize' := hlarge h hh
  have hsize : New.card < (res X h).card := by omega
  have hcl : ∀ r ∈ rs (norm Y j), (r-(h-j))%4 ∈ rs (norm Y j) := by
    intro r hr
    obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hr
    by_contra hmissing
    let T := (res X h).image (fun x => 4*x-(4*y+j))
    have hT : T.card=(res X h).card := affine_card _ 4 (-(4*y+j)) (by decide)
    have hsub : T ⊆ New := by
      intro z hz
      obtain ⟨x,hx,hzx⟩ := Finset.mem_image.mp hz
      have hyj : 4*y+j ∈ res Y j := by
        rw [← norm_image Y j]
        exact Finset.mem_image_of_mem _ hy
      apply Finset.mem_sdiff.mpr
      constructor
      · exact mem_dilate.mpr ⟨x,res_sub X h hx,4*y+j,hyj,hzx⟩
      · intro hbase
        obtain ⟨x',hx',v,hv,hz'⟩ := mem_dilate.mp hbase
        have hvq : v/4 ∈ norm Y j := Finset.mem_image_of_mem _ hv
        have hvmod := (Finset.mem_filter.mp hv).2
        have hxmod := (Finset.mem_filter.mp hx).2
        have hxmod' := (Finset.mem_filter.mp hx').2
        have hEq : (v/4)%4=(r-(h-j))%4 := by omega
        exact hmissing (hEq ▸ Finset.mem_image_of_mem (fun y : ℤ => y%4) hvq)
    have hh := Finset.card_le_card hsub
    omega
  have hn : (norm Y j).Nonempty := (res_nonempty.mpr hj).image _
  have hfull := closure_full (norm Y j) hn (h-j) hs hcl
  omega
theorem fd_bound (X Y : Finset ℤ) (hx : X.Nonempty) (hy : (rs Y).card = 4) :
    4*(X.card:ℤ)+(Y.card:ℤ)-4 ≤ (dilate X Y).card := by
  have h := basic_res X Y hx
  simpa [hy] using h
theorem mul_sum_int {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℤ) (k : ℤ) : ∑ a ∈ s, k*f a = k*(∑ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]; nlinarith
theorem fd_all_bound (X Y : Finset ℤ) (_hx : X.Nonempty) (hxy : X ⊆ Y)
    (hlarge : ∀ r ∈ rs Y, (X.card:ℤ) < 5*(res X r).card)
    (hall : ∀ r ∈ rs Y, (rs (norm Y r)).card=4) :
    4*(X.card:ℤ)+(Y.card:ℤ)-4*(rs Y).card ≤ (dilate X Y).card := by
  have h := partition_bound X Y
  have hs : (∑ r ∈ rs Y, (4*((res X r).card:ℤ)+(res Y r).card-4)) ≤
      ∑ r ∈ rs Y, ((dilate X (res Y r)).card:ℤ) := by
    apply sum_le_sum_int
    intro r hr
    have hg := hlarge r hr
    have hpos : 0 < (norm X r).card := by rw [norm_card]; omega
    have hn := fd_bound (norm X r) (norm Y r) (Finset.card_pos.mp hpos) (hall r hr)
    rw [norm_card, norm_card, norm_dilate_card] at hn
    have hc := Finset.card_le_card (dilate_mono (res_sub X r) (show res Y r ⊆ res Y r from by simp))
    omega
  have hrY : ∑ r ∈ rs Y, ((res Y r).card:ℤ) = (Y.card:ℤ) := by
    rw [← cast_sum_nat, res_card_sum]
  have hrX : ∑ r ∈ rs Y, ((res X r).card:ℤ) = (X.card:ℤ) := by
    rw [← cast_sum_nat, res_card_sum_on hxy]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_sum_int] at hs
  rw [hrY,hrX] at hs
  have hh : ((∑ r ∈ rs Y, (dilate X (res Y r)).card : ℕ):ℤ) ≤ ((dilate X Y).card:ℤ) := by omega
  rw [cast_sum_nat] at hh
  linarith
theorem bootstrap (a D : ℤ) (ha1 : 10 ≤ a) (ha2 : a < 20) (_hD : 20 ≤ D)
    (H : ScaledBound a D) :
    ScaledBound (a+1) (max (2*D) 60) := by
  let C := max (2*D) 60
  change ScaledBound (a+1) C
  apply normalized_lift (a+1) C (by omega) (by dsimp [C]; omega)
  intro X Y hx hxy hg
  have hC1 : 2*D ≤ C := le_max_left _ _
  have hC2 : 60 ≤ C := le_max_right _ _
  have hpos := hx.card_pos
  have hY := hx.mono hxy
  have h1 := odd_rs_card hg
  have h2 := rs_card_le Y
  by_cases hfd : (rs Y).card = 4
  · have hb := fd_bound X Y hx hfd
    nlinarith
  by_cases hsmall : ∃ r ∈ rs Y, 5*(res X r).card ≤ (X.card:ℤ)
  · obtain ⟨r,hr,hsmall⟩ := hsmall
    have hsplitX := split_card X Y r
    have hsplitY := split_card Y Y r
    have hrest : (X \ res X r).Nonempty := Finset.card_pos.mp (by omega)
    have hb1 := elementary X (res Y r) hx (res_nonempty.mpr hr)
    have hb2 := H (X \ res X r) (Y \ res Y r) hrest (split_subset hxy r)
    have hsplit := split_bound X (X \ res X r) Y r Finset.sdiff_subset
    have hsmall' : a*((res X r).card:ℤ) ≤ (a-4)*(X.card:ℤ) := by
      nlinarith [mul_nonneg (show 0 ≤ a from by omega) (show 0 ≤ (X.card:ℤ)-5*(res X r).card from by omega),
        mul_nonneg (show 0 ≤ 20-a from by omega) (show 0 ≤ (X.card:ℤ) from by omega)]
    have hsplitX' : ((X \ res X r).card:ℤ) = (X.card:ℤ)-(res X r).card := by omega
    rw [hsplitX'] at hb2
    nlinarith
  have hlarge : ∀ r ∈ rs Y, (X.card:ℤ)<5*(res X r).card := by
    intro r hr; by_contra h; exact hsmall ⟨r,hr,by omega⟩
  by_cases hall : ∀ r ∈ rs Y, (rs (norm Y r)).card=4
  · have hf := fd_all_bound X Y hx hxy hlarge hall
    have h3 : ((rs Y).card:ℤ) ≤ 3 := by omega
    nlinarith
  push Not at hall
  obtain ⟨j,hj,hnf⟩ := hall
  have hn4 := rs_card_le (norm Y j)
  have hgrow := growth X Y hxy hg j hj (by omega) hlarge
  have hsum := grow_bound X Y j (res_sub X j)
  have hsize := hlarge j hj
  obtain ⟨k,hk,hkodd⟩ := rs_has_odd_shift hg j
  have hneq : k≠j := by omega
  have hkj := hlarge k hk
  have hdisj : Disjoint (res X j) (res X k) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    have ha := (Finset.mem_filter.mp hu).2
    have hb := (Finset.mem_filter.mp hu').2
    omega
  have hu : res X j ∪ res X k ⊆ X := by
    intro u hu; rcases Finset.mem_union.mp hu with hu|hu
    · exact res_sub X j hu
    · exact res_sub X k hu
  have hc : (res X j).card + (res X k).card ≤ X.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hu
  have hXcost := split_card X Y j
  have hYcost := split_card Y Y j
  have hxj : (res X j).Nonempty := Finset.card_pos.mp (by omega)
  have hxrest : (X \ res X j).Nonempty := Finset.card_pos.mp (by omega)
  have hb1 := H (res X j) (res Y j) hxj (res_mono hxy j)
  have hb2 := H (X \ res X j) (Y \ res Y j) hxrest (split_subset hxy j)
  have hsplit := split_bound X (X \ res X j) Y j Finset.sdiff_subset
  have hsplitX' : ((X \ res X j).card:ℤ) = (X.card:ℤ)-(res X j).card := by omega
  rw [hsplitX'] at hb2
  nlinarith
theorem mixed_bound : MixedBound 6144 := by
  have h11 : ScaledBound 11 60 := by exact bootstrap 10 20 (by decide) (by decide) (by decide) base_bound
  have h12 : ScaledBound 12 120 := by exact bootstrap 11 60 (by decide) (by decide) (by decide) h11
  have h13 : ScaledBound 13 240 := by exact bootstrap 12 120 (by decide) (by decide) (by decide) h12
  have h14 : ScaledBound 14 480 := by exact bootstrap 13 240 (by decide) (by decide) (by decide) h13
  have h15 : ScaledBound 15 960 := by exact bootstrap 14 480 (by decide) (by decide) (by decide) h14
  have h16 : ScaledBound 16 1920 := by exact bootstrap 15 960 (by decide) (by decide) (by decide) h15
  have h17 : ScaledBound 17 3840 := by exact bootstrap 16 1920 (by decide) (by decide) (by decide) h16
  have h18 : ScaledBound 18 7680 := by exact bootstrap 17 3840 (by decide) (by decide) (by decide) h17
  have h19 : ScaledBound 19 15360 := by exact bootstrap 18 7680 (by decide) (by decide) (by decide) h18
  have h20 : ScaledBound 20 30720 := by exact bootstrap 19 15360 (by decide) (by decide) (by decide) h19
  intro X Y hx hxy
  have h := h20 X Y hx hxy
  omega
#print axioms mixed_bound

end HegartyMixed
