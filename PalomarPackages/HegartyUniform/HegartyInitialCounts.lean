module

public import HegartyStabilityComb
@[expose] public section

open HegartyStabilityComb
open HegartyMixed
open scoped BigOperators
namespace HegartyInitialCounts
open Finset

def lc (P : Finset ℤ) (n : ℤ) : ℤ := (P∩L n).card
def mc (P : Finset ℤ) (n : ℤ) : ℤ := (P∩M n).card
def qc (P : Finset ℤ) (n : ℤ) : ℤ := (P∩Q n).card
def tc (P : Finset ℤ) (n : ℤ) : ℤ := (P∩T n).card
def gc (P : Finset ℤ) (n : ℤ) : ℤ := (T n \ P).card
def FullResidues (A : Finset ℤ) : Prop :=
  ∀ r ∈ ({0,1,2,3}:Finset ℤ), (res A r).Nonempty

theorem residue_sum4 (A : Finset ℤ) (h : FullResidues A) :
  ((res A 0).card:ℤ)+((res A 1).card:ℤ)+((res A 2).card:ℤ)+((res A 3).card:ℤ) =
    (A.card:ℤ) := by
  have heq : rs A = ({0,1,2,3}:Finset ℤ) := by
    apply Finset.Subset.antisymm (rs_subset A)
    intro r hr
    exact res_nonempty.mp (h r hr)
  have hs := res_card_sum A
  rw [heq] at hs
  norm_num at hs
  omega

theorem countT (n : ℤ) (hn : 0≤n) : ((T n).card:ℤ) = n-n/2 := by
  unfold T
  rw [Int.card_Icc_of_le (a:=n/2+1) (b:=n) (by omega)]
  omega

theorem countQ (n : ℤ) (hn : 0≤n) : ((Q n).card:ℤ) = n/2-n/4 := by
  unfold Q
  rw [Int.card_Icc_of_le (a:=n/4+1) (b:=n/2) (by omega)]
  omega

theorem count_tg (P : Finset ℤ) (n : ℤ) (hn : 0≤n) :
    tc P n + gc P n = n-n/2 := by
  have hc := Finset.card_sdiff_add_card_inter (T n) P
  rw [Finset.inter_comm] at hc
  have hT := countT n hn
  unfold tc gc
  omega

theorem quotient_card (D : Finset ℤ) (hD : ∀ z∈D, z%4=0) :
    (D.image (fun z=>z/4)).card=D.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  have hx' := hD x hx
  have hy' := hD y hy
  change x/4=y/4 at h
  omega

theorem q_holes (X : Finset ℤ) (n r s : ℤ) (hf : FourFree X)
    (hrs : (r+s)%4=0) (hr : (res (X∩T n) r).Nonempty)
    (hs : (res (X∩T n) s).Nonempty) :
    ((res (X∩T n) r).card:ℤ)+(res (X∩T n) s).card-1 ≤ ((Q n\X).card:ℤ) := by
  let A := res (X∩T n) r
  let B := res (X∩T n) s
  let D := addSet A B
  have hD : ∀ z∈D,z%4=0 := by
    intro z hz
    rcases mem_addSet.mp hz with ⟨x,hx,y,hy,hxy⟩
    have hxr := (Finset.mem_filter.mp hx).2
    have hys := (Finset.mem_filter.mp hy).2
    omega
  have hc := quotient_card D hD
  have hsub : D.image (fun z=>z/4) ⊆ Q n\X := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w,hw,hwz⟩
    rcases mem_addSet.mp hw with ⟨x,hx,y,hy,hxy⟩
    have hx' := Finset.mem_inter.mp (Finset.mem_filter.mp hx).1
    have hy' := Finset.mem_inter.mp (Finset.mem_filter.mp hy).1
    have hxt := Finset.mem_Icc.mp hx'.2
    have hyt := Finset.mem_Icc.mp hy'.2
    have hw' := hD w hw
    have hzq : z∈Q n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hznot : z∉X := fun hzX => hf z hzX x hx'.1 y hy'.1 (by omega)
    exact Finset.mem_sdiff.mpr ⟨hzq,hznot⟩
  have hcard := Finset.card_le_card hsub
  rw [hc] at hcard
  have he := elementary_add A B hr hs
  change (A.card:ℤ)+(B.card:ℤ)-1≤(D.card:ℤ) at he
  change (A.card:ℤ)+(B.card:ℤ)-1≤((Q n\X).card:ℤ)
  omega

theorem q_tradeoff (X : Finset ℤ) (n : ℤ) (hn : 0≤n)
    (hf : FourFree X) (hR : FullResidues (X∩T n)) :
    2*qc X n ≤ gc X n+4 := by
  have h0 := q_holes X n 0 0 hf (by decide) (hR 0 (by simp)) (hR 0 (by simp))
  have h2 := q_holes X n 2 2 hf (by decide) (hR 2 (by simp)) (hR 2 (by simp))
  have h13 := q_holes X n 1 3 hf (by decide) (hR 1 (by simp)) (hR 3 (by simp))
  have hsum := residue_sum4 (X∩T n) hR
  have hq := Finset.card_sdiff_add_card_inter (Q n) X
  rw [Finset.inter_comm] at hq
  have hQ := countQ n hn
  have hT := count_tg X n hn
  unfold qc gc tc at *
  omega

theorem big_residue (P N : Finset ℤ) (hP : FullResidues P) (hN : FullResidues N) :
  ∃ r∈({0,1,2,3}:Finset ℤ), 4*((res P r).card:ℤ)+4*((res N r).card:ℤ) ≥
    (P.card:ℤ)+(N.card:ℤ) := by
  by_contra! h
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  have h3 := h 3 (by simp)
  have hp := residue_sum4 P hP
  have hn := residue_sum4 N hN
  omega

theorem l_tradeoff (P N : Finset ℤ) (n : ℤ) (hn : 0≤n)
    (hf : FourFree (signed P N))
    (hPR : FullResidues (P∩T n)) (hNR : FullResidues (N∩T n)) :
    4*(lc P n+lc N n) ≤ gc P n+gc N n+8 := by
  obtain ⟨r,hr,hbig⟩ := big_residue (P∩T n) (N∩T n) hPR hNR
  let A := res (P∩T n) r
  let B := res (N∩T n) r
  let D := subSet A B
  let Z := D.image (fun z=>z/4)
  have hD : ∀ z∈D,z%4=0 := by
    intro z hz
    rcases mem_subSet.mp hz with ⟨x,hx,y,hy,hxy⟩
    have hxr := (Finset.mem_filter.mp hx).2
    have hyr := (Finset.mem_filter.mp hy).2
    omega
  have hzcard : Z.card=D.card := quotient_card D hD
  have hDlb := elementary_sub A B (hPR r hr) (hNR r hr)
  let U := P∩L n
  let V := (N∩L n).image (fun x=>-x)
  have hV : V.card=(N∩L n).card :=
    Finset.card_image_of_injective _ (by intro a b h; change -a = -b at h; omega)
  have hUV : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have hzl := Finset.mem_Icc.mp (Finset.mem_inter.mp hz).2
    rcases Finset.mem_image.mp hz' with ⟨w,hw,hwz⟩
    have hwl := Finset.mem_Icc.mp (Finset.mem_inter.mp hw).2
    omega
  have hZUV : Disjoint Z (U∪V) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rcases Finset.mem_image.mp hz with ⟨w,hw,hwz⟩
    have hw' := hD w hw
    rcases mem_subSet.mp hw with ⟨x,hx,y,hy,hxy⟩
    have hxP := (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1
    have hyN := (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).1
    have hzs : z∈signed P N := by
      rcases Finset.mem_union.mp hz' with hp|hn'
      · exact signed_pos (Finset.mem_inter.mp hp).1
      · rcases Finset.mem_image.mp hn' with ⟨a,ha,haeq⟩
        rw [←haeq]
        exact signed_neg (Finset.mem_inter.mp ha).1
    exact hf z hzs x (signed_pos hxP) (-y) (signed_neg hyN) (by omega)
  have hscaled : ∀ z∈Z∪(U∪V), -n≤8*z ∧ 8*z≤n := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · rcases Finset.mem_image.mp hz with ⟨w,hw,hwz⟩
      have hw' := hD w hw
      rcases mem_subSet.mp hw with ⟨x,hx,y,hy,hxy⟩
      have hxt := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
      have hyt := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).2
      omega
    · rcases Finset.mem_union.mp hz with hz|hz
      · have hzl := Finset.mem_Icc.mp (Finset.mem_inter.mp hz).2
        omega
      · rcases Finset.mem_image.mp hz with ⟨x,hx,hxz⟩
        have hxl := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
        omega
  have hcnt := card_scaled_interval (Z∪(U∪V)) (-n) n 8 (by decide) (by omega) hscaled
  rw [Finset.card_union_of_disjoint hZUV,Finset.card_union_of_disjoint hUV,hV,hzcard] at hcnt
  have hTP := count_tg P n hn
  have hTN := count_tg N n hn
  change 4*((U.card:ℤ)+((N∩L n).card:ℤ))≤gc P n+gc N n+8
  unfold tc gc at hTP hTN
  unfold gc
  change (A.card:ℤ)+(B.card:ℤ)-1≤(D.card:ℤ) at hDlb
  change 4*(A.card:ℤ)+4*(B.card:ℤ)≥((P∩T n).card:ℤ)+((N∩T n).card:ℤ) at hbig
  omega

#print axioms q_tradeoff
#print axioms l_tradeoff
end HegartyInitialCounts
