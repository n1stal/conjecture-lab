module
public import Circular
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace DouaiRankTwo
open Finset

/-- Exact finite directional representation of a complete smooth
two-dimensional fan. The finite set of one-dimensional cones is given
by primitive lattice generators. The maximal two-dimensional cones are
oriented pairs of such rays. Their determinants are one; no other ray
lies in an open maximal cone; and the circle of directions is covered
by rays and open sectors. No curvature relation is assumed. -/
structure CompleteSmoothFan where
  rays : Finset PrimitiveRay
  cones : Finset (PrimitiveRay × PrimitiveRay)
  three : 3≤rays.card
  cone_endpoints : ∀ k∈cones,k.1∈rays ∧ k.2∈rays
  cone_smooth : ∀ k∈cones,det k.1.val k.2.val=1
  cone_no_ray : ∀ k∈cones,∀ a∈rays,
    ¬CircularBetween (angleKey k.1.val) (angleKey k.2.val) (angleKey a.val)
  complete : ∀ t : ℝ,0≤t → t<4 →
    (∃ a∈rays,angleKey a.val=t) ∨
      ∃ k∈cones,CircularBetween (angleKey k.1.val) (angleKey k.2.val) t

theorem CompleteSmoothFan.adjacent_cone (F : CompleteSmoothFan)
    {u v : PrimitiveRay} (hu : u∈F.rays) (hv : v∈F.rays) (hne : u≠v)
    (hno : ∀ a∈F.rays,¬CircularBetween (angleKey u.val) (angleKey v.val) (angleKey a.val)) :
    (u,v)∈F.cones := by
  let s := angleKey u.val
  let t := angleKey v.val
  have hs := angle_bounds (primitive_ne_zero u.property)
  have ht := angle_bounds (primitive_ne_zero v.property)
  have hne' : s≠t := fun he=>hne (Subtype.ext (angleKey_injective u.property v.property he))
  have hex : ∃ z:ℝ,0≤z ∧ z<4 ∧ CircularBetween s t z := by
    rcases lt_or_gt_of_ne hne' with h|h
    · exact ⟨(s+t)/2,by linarith [hs.1,ht.1], by linarith [hs.2,ht.2],Or.inl ⟨h,by linarith,by linarith⟩⟩
    · exact ⟨(s+4)/2,by linarith [hs.1],by linarith [hs.2],Or.inr ⟨h,Or.inl (by linarith [hs.2])⟩⟩
  obtain ⟨z,hz0,hz4,hz⟩ := hex
  have hkeyne : ∀ a∈F.rays,angleKey a.val≠z := by
    intro a ha he
    exact hno a ha (he.symm ▸ hz)
  rcases F.complete z hz0 hz4 with hbad|hgood
  · obtain ⟨a,ha,h⟩ := hbad
    exact (hkeyne a ha h).elim
  · obtain ⟨k,hk,hsec⟩ := hgood
    have hends := F.cone_endpoints k hk
    have ha := angle_bounds (primitive_ne_zero k.1.property)
    have hb := angle_bounds (primitive_ne_zero k.2.property)
    have hpu := pred_bound hs ht ha hz (hno k.1 hends.1) (hkeyne k.1 hends.1)
    have hpa := pred_bound ha hb hs hsec (F.cone_no_ray k hk u hu) (hkeyne u hu)
    have hp := prev_injective ha hs (le_antisymm hpu hpa)
    have hsv := succ_bound hs ht hb hz (hno k.2 hends.2) (hkeyne k.2 hends.2)
    have hsb := succ_bound ha hb ht hsec (F.cone_no_ray k hk v hv) (hkeyne v hv)
    have hq := next_injective ht hb (le_antisymm hsv hsb)
    have h1 : k.1.val=u.val := angleKey_injective k.1.property u.property hp
    have h2 : k.2.val=v.val := angleKey_injective k.2.property v.property hq.symm
    have hpair : k=(u,v) := Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    simpa only [hpair] using hk

theorem CompleteSmoothFan.adjacent_det (F : CompleteSmoothFan)
    {u v : PrimitiveRay} (hu : u∈F.rays) (hv : v∈F.rays) (hne : u≠v)
    (hno : ∀ a∈F.rays,¬CircularBetween (angleKey u.val) (angleKey v.val) (angleKey a.val)) :
    det u.val v.val=1 :=
  F.cone_smooth (u,v) (F.adjacent_cone hu hv hne hno)

abbrev AngleLE (a b : PrimitiveRay) : Prop := angleKey a.val≤angleKey b.val

instance : IsTrans PrimitiveRay AngleLE := ⟨fun _ _ _ hab hbc=>le_trans hab hbc⟩
instance : Std.Antisymm AngleLE := ⟨fun a b hab hba=>
  Subtype.ext (angleKey_injective a.property b.property (le_antisymm hab hba))⟩
instance : Std.Total AngleLE := ⟨fun a b=>le_total (angleKey a.val) (angleKey b.val)⟩

/-- List of fan rays in strictly increasing angles. -/
noncomputable def CompleteSmoothFan.sorted (F : CompleteSmoothFan) : List PrimitiveRay := by
  classical
  exact F.rays.sort AngleLE

theorem CompleteSmoothFan.mem_sorted (F : CompleteSmoothFan) (a : PrimitiveRay) :
    a∈F.sorted ↔ a∈F.rays := by
  classical
  unfold CompleteSmoothFan.sorted
  exact Finset.mem_sort AngleLE

theorem CompleteSmoothFan.length_sorted (F : CompleteSmoothFan) :
    F.sorted.length=F.rays.card := by
  classical
  unfold CompleteSmoothFan.sorted
  exact Finset.length_sort (s:=F.rays) AngleLE

theorem CompleteSmoothFan.sorted_keys (F : CompleteSmoothFan) :
    F.sorted.Pairwise (fun a b:PrimitiveRay=>angleKey a.val<angleKey b.val) := by
  classical
  have h1 : F.sorted.Pairwise (fun a b:PrimitiveRay=>angleKey a.val≤angleKey b.val) := by
    unfold CompleteSmoothFan.sorted
    exact Finset.pairwise_sort _ AngleLE
  have h2 : F.sorted.Nodup := by
    unfold CompleteSmoothFan.sorted
    exact Finset.sort_nodup _ AngleLE
  exact (h1.and (List.nodup_iff_pairwise_ne.mp h2)).imp (by
    intro a b h
    exact lt_of_le_of_ne h.1 (fun he=>h.2 (Subtype.ext (angleKey_injective a.property b.property he))))

theorem ordered_nonwrap_adj {l : List PrimitiveRay} {i : Nat} {hi : i+1<l.length}
    (h : l.Pairwise (fun a b:PrimitiveRay=>angleKey a.val<angleKey b.val)) :
    ∀ z∈l,¬CircularBetween (angleKey (l[i]'(by omega)).val)
      (angleKey (l[i+1]'hi).val) (angleKey z.val) := by
  intro z hz
  obtain ⟨j,hj,hje⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hlt := List.pairwise_iff_getElem.mp h i (i+1) (by omega) hi (by omega)
  have hb : angleKey (l[j]'hj).val≤angleKey (l[i]'(by omega)).val ∨
      angleKey (l[i+1]'hi).val≤angleKey (l[j]'hj).val := by
    rcases lt_trichotomy j i with hj'|hj'|hj'
    · left; exact (List.pairwise_iff_getElem.mp h j i hj (by omega) hj').le
    · subst j; exact Or.inl le_rfl
    · rcases eq_or_lt_of_le (show i+1≤j by omega) with he|he
      · subst j; exact Or.inr le_rfl
      · right; exact (List.pairwise_iff_getElem.mp h (i+1) j hi hj he).le
  intro hc
  rcases hc with hc|hc <;> rcases hb with hb|hb <;> linarith

theorem ordered_close_adj {l : List PrimitiveRay} (hn : 2≤l.length)
    (h : l.Pairwise (fun a b:PrimitiveRay=>angleKey a.val<angleKey b.val)) :
    ∀ z∈l,¬CircularBetween (angleKey (l[l.length-1]'(by omega)).val)
      (angleKey (l[0]'(by omega)).val) (angleKey z.val) := by
  intro z hz
  obtain ⟨j,hj,hje⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hlt := List.pairwise_iff_getElem.mp h 0 (l.length-1) (by omega) (by omega) (by omega)
  have hlo : angleKey (l[0]'(by omega)).val≤angleKey (l[j]'hj).val := by
    by_cases h0 : j=0
    · subst j; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp h 0 j (by omega) hj (by omega)).le
  have hhi : angleKey (l[j]'hj).val≤angleKey (l[l.length-1]'(by omega)).val := by
    by_cases he:j=l.length-1
    · subst j; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp h j (l.length-1) hj (by omega) (by omega)).le
  intro hc
  rcases hc with hc|⟨hc,hc'|hc'⟩ <;> linarith

private theorem chain_with_close (u v : PrimitiveRay) (xs : List PrimitiveRay)
    (h : (v::xs).IsChain (fun a b:PrimitiveRay=>det a.val b.val=1))
    (hclose : det ((v::xs).getLastD v).val u.val=1) :
    SmoothPath v.val (xs.map Subtype.val) u.val := by
  induction xs generalizing v with
  | nil => exact SmoothPath.nil _ _ hclose
  | cons w ws ih =>
    have hh := List.isChain_cons_cons.mp h
    have he : (v::w::ws).getLastD v=(w::ws).getLastD w := by rfl
    rw [he] at hclose
    exact SmoothPath.cons _ _ _ _ hh.1 (ih w hh.2 hclose)

/-- Converts the finite sector-and-ray definition to a sorted one-winding
cyclic smooth ray list, deriving all adjacency determinants from coverage. -/
theorem CompleteSmoothFan.to_sorted_cycle (F : CompleteSmoothFan) :
    ∃ u : PrimitiveRay, ∃ xs : List PrimitiveRay,
      F.sorted=u::xs ∧ (u::xs).length=F.rays.card ∧
      SmoothPath u.val (xs.map Subtype.val) u.val ∧
      (u::xs).Pairwise (fun a b:PrimitiveRay=>angleKey a.val<angleKey b.val) := by
  have hlen := F.length_sorted
  have hmin : 2≤F.sorted.length := by rw [hlen]; have := F.three; omega
  have hkey := F.sorted_keys
  have hchain : F.sorted.IsChain (fun a b:PrimitiveRay=>det a.val b.val=1) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    apply F.adjacent_det
    · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
    · exact (F.mem_sorted _).mp (List.getElem_mem hi)
    · have hh := List.pairwise_iff_getElem.mp hkey i (i+1) (by omega) hi (by omega)
      exact fun he=>by rw [he] at hh; linarith
    · intro z hz
      exact ordered_nonwrap_adj (hi:=hi) hkey z ((F.mem_sorted _).mpr hz)
  have hclose : det (F.sorted[F.sorted.length-1]'(by omega)).val (F.sorted[0]'(by omega)).val=1 := by
    apply F.adjacent_det
    · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
    · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
    · have hh := List.pairwise_iff_getElem.mp hkey 0 (F.sorted.length-1) (by omega) (by omega) (by omega)
      exact fun he=>by rw [he] at hh; linarith
    · intro z hz
      exact ordered_close_adj hmin hkey z ((F.mem_sorted _).mpr hz)
  obtain ⟨u,xs,he⟩ := List.exists_cons_of_ne_nil (show F.sorted≠[] by intro hh;rw [hh] at hmin;simp at hmin)
  have lastD_index (v : PrimitiveRay) (l : List PrimitiveRay) :
      (v::l).getLastD v=(v::l)[(v::l).length-1]'(by simp) := by
    induction l generalizing v with
    | nil => rfl
    | cons w ws ih =>
      change (w::ws).getLastD w=(w::ws)[(w::ws).length-1]'(by simp)
      exact ih w
  have hlast := lastD_index u xs
  -- Rewrite the sorted list once for all certificates.
  rw [he] at hlen hkey hchain
  have hc : det ((u::xs).getLastD u).val u.val=1 := by
    have hh : det ((u::xs)[(u::xs).length-1]'(by simp)).val u.val=1 := by
      simpa [he] using hclose
    simpa only [hlast] using hh
  exact ⟨u,xs,he,hlen,chain_with_close u u xs hchain hc,hkey⟩

/-- The rank-two relation sum for every complete smooth finite fan,
given by primitive lattice rays and covering oriented unit sectors. -/
theorem complete_smooth_fan_identity (F : CompleteSmoothFan) :
    cycleCurvature (F.sorted.map Subtype.val)=3*(F.rays.card:ℤ)-12 := by
  obtain ⟨u,xs,he,hlen,hs,hk⟩ := F.to_sorted_cycle
  rw [he,List.map_cons,rank_two_sorted_identity u xs hs hk]
  simp at hlen
  exact congrArg (fun n:Nat=>(3*(n:ℤ)-12)) hlen

#print axioms CompleteSmoothFan.to_sorted_cycle
#print axioms complete_smooth_fan_identity
end DouaiRankTwo


