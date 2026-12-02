module
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DouaiRankTwo

abbrev Ray := ℤ × ℤ

def det (u v : Ray) : ℤ := u.1*v.2-u.2*v.1

def Nonnegative (u : Ray) : Prop := 0 ≤ u.1 ∧ 0 ≤ u.2

def east : Ray := (1,0)
def north : Ray := (0,1)
def middle : Ray := (1,1)

/-- Finite ordered unimodular chain in the nonnegative quadrant.
The list contains all intermediate rays, not the endpoints. -/
inductive Chain : Ray → List Ray → Ray → Prop
  | nil (u v : Ray) : Nonnegative u → Nonnegative v → det u v=1 → Chain u [] v
  | cons (u w v : Ray) (ws : List Ray) :
      Nonnegative u → det u w=1 → Chain w ws v → Chain u (w::ws) v

theorem Chain.first_nonneg {u v : Ray} {xs : List Ray} (h : Chain u xs v) :
    Nonnegative u := by cases h <;> assumption

theorem Chain.last_nonneg {u v : Ray} {xs : List Ray} (h : Chain u xs v) :
    Nonnegative v := by induction h <;> assumption

theorem adjacent_diagonal {u v : Ray} (hv : Nonnegative v) (hd : det u v=1)
    (he : v.1=v.2) : v=middle := by
  have hm : (u.1-u.2)*v.1=1 := by unfold det at hd; rw [← he] at hd; linarith [show (u.1-u.2)*v.1=u.1*v.1-u.2*v.1 by ring]
  obtain h|h := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm
  · exact Prod.ext h.2 (he.symm.trans h.2)
  · have hv0 := hv.1
    omega

/-- If adjacent primitive rays strictly straddle diagonal slope, the only
possible unit-determinant cone is the entire quadrant. -/
theorem strict_crossing {u v : Ray} (hu : Nonnegative u) (hv : Nonnegative v)
    (hd : det u v=1) (hl : u.2<u.1) (hr : v.1<v.2) :
    u=east ∧ v=north := by
  rcases hu with ⟨hux,huy⟩
  rcases hv with ⟨hvx,hvy⟩
  have ha : 1 ≤ u.1-u.2 := by omega
  have hb : 1 ≤ v.2-v.1 := by omega
  have hpos : 1 ≤ v.2 := by omega
  unfold det at hd
  have he : (u.1-u.2)*v.2+u.2*(v.2-v.1)=1 := by nlinarith
  have h1 := mul_nonneg (sub_nonneg.mpr ha) hvy
  have h2 := mul_nonneg huy (sub_nonneg.mpr hb)
  have hv2 : v.2=1 := by nlinarith
  have hu2 : u.2=0 := by
    rw [hv2] at he
    nlinarith [mul_nonneg huy (sub_nonneg.mpr hb)]
  have hv1 : v.1=0 := by omega
  have hu1 : u.1=1 := by rw [hu2,hv2,hv1] at hd; simpa using hd
  exact ⟨Prod.ext hu1 hu2,Prod.ext hv1 hv2⟩

theorem cannot_north {v : Ray} {xs : List Ray} (h : Chain north xs v) : False := by
  generalize he : north = u at h
  cases h with
  | nil u v hu hv hd =>
    have h1 := hv.1
    rw [← he] at hd
    simp [det,north] at hd
    omega
  | cons u w v ws hu hd ht =>
    have h1 := ht.first_nonneg.1
    rw [← he] at hd
    simp [det,north] at hd
    omega

theorem chain_avoids_diagonal {u v : Ray} {xs : List Ray}
    (h : Chain u xs v) (hl : u.2<u.1) (hr : v.1<v.2)
    (hmid : middle ∉ xs) :
    xs=[] ∧ u=east ∧ v=north := by
  induction h with
  | nil u v hu hv hd =>
    exact ⟨rfl,strict_crossing hu hv hd hl hr⟩
  | cons u w v ws hu hd ht ih =>
    have hwm : w≠middle := fun he => hmid (by simp [he])
    have htail : middle ∉ ws := fun hm => hmid (by simp [hm])
    have hwn := ht.first_nonneg
    rcases lt_trichotomy w.2 w.1 with hw | he | hw
    · obtain ⟨_,hwe,_⟩ := ih hw hr htail
      have h1 := hu.2
      simp [hwe,det,east] at hd
      omega
    · exact (hwm (adjacent_diagonal hwn hd he.symm)).elim
    · obtain ⟨_,hwn'⟩ := strict_crossing hu hwn hd hl hw
      rw [hwn'] at ht
      exact (cannot_north ht).elim

/-- Every nontrivial smooth refinement of a unimodular cone in rank two
contains the primitive mediant ray (1,1) in its standard coordinates. -/
theorem contains_mediant {xs : List Ray} (h : Chain east xs north) (hne : xs≠[]) :
    middle ∈ xs := by
  by_contra hc
  exact hne (chain_avoids_diagonal h (by decide) (by decide) hc).1

#print axioms contains_mediant
theorem Chain.split {u v a : Ray} {l r : List Ray}
    (h : Chain u (l++a::r) v) : Chain u l a ∧ Chain a r v := by
  induction l generalizing u with
  | nil =>
    cases h with
    | cons _ _ _ _ hu hd ht =>
      exact ⟨Chain.nil _ _ hu ht.first_nonneg hd, ht⟩
  | cons w l ih =>
    cases h with
    | cons _ _ _ _ hu hd ht =>
      obtain ⟨hl,hr⟩ := ih ht
      exact ⟨Chain.cons _ _ _ _ hu hd hl,hr⟩

theorem Chain.members_nonneg {u v : Ray} {xs : List Ray} (h : Chain u xs v) :
    ∀ a ∈ xs, Nonnegative a := by
  induction h with
  | nil u v hu hv hd => simp
  | cons u w v ws hu hd ht ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he|hm
    · subst a; exact ht.first_nonneg
    · exact ih _ hm

theorem adj_right {u v : Ray} (hu : Nonnegative u) (hv : Nonnegative v)
    (hd : det u v=1) (h : u.1≤u.2) : v.1<v.2 := by
  by_contra! hn
  unfold det at hd
  have h1 := mul_le_mul_of_nonneg_right h hv.2
  have h2 := mul_le_mul_of_nonneg_left hn hu.2
  linarith

theorem adj_left {u v : Ray} (hu : Nonnegative u) (hv : Nonnegative v)
    (hd : det u v=1) (h : v.2≤v.1) : u.2<u.1 := by
  by_contra! hn
  exact not_lt_of_ge h (adj_right hu hv hd hn)

theorem Chain.left_of_end {u v : Ray} {xs : List Ray} (h : Chain u xs v)
    (hv : v.2≤v.1) : u.2<u.1 ∧ ∀ a∈xs, a.2<a.1 := by
  induction h with
  | nil u v hu hv' hd =>
    exact ⟨adj_left hu hv' hd hv,by simp⟩
  | cons u w v ws hu hd ht ih =>
    obtain ⟨hw,hws⟩ := ih hv
    refine ⟨adj_left hu ht.first_nonneg hd hw.le,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with he|hm
    · subst a; exact hw
    · exact hws _ hm

theorem Chain.right_of_start {u v : Ray} {xs : List Ray} (h : Chain u xs v)
    (hu : u.1≤u.2) : v.1<v.2 ∧ ∀ a∈xs, a.1<a.2 := by
  induction h with
  | nil u v hu' hv hd =>
    exact ⟨adj_right hu' hv hd hu,by simp⟩
  | cons u w v ws hu' hd ht ih =>
    have hw := adj_right hu' ht.first_nonneg hd hu
    obtain ⟨hv,hws⟩ := ih hw.le
    refine ⟨hv,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with he|hm
    · subst a; exact hw
    · exact hws _ hm

theorem Chain.map {u v : Ray} {xs : List Ray} (h : Chain u xs v)
    (f : Ray → Ray)
    (hn0 : Nonnegative (f u)) (hn1 : Nonnegative (f v))
    (hnm : ∀ a ∈ xs, Nonnegative (f a))
    (hd : ∀ a b, det (f a) (f b)=det a b) :
    Chain (f u) (xs.map f) (f v) := by
  induction h with
  | nil u v hu hv he =>
    exact Chain.nil _ _ hn0 hn1 ((hd u v).trans he)
  | cons u w v ws hu he ht ih =>
    exact Chain.cons _ _ _ _ hn0 ((hd u w).trans he)
      (ih (hnm _ (by simp)) hn1 (fun a ha => hnm _ (by simp [ha])))

def unleft (a : Ray) : Ray := (a.1-a.2,a.2)
def left (a : Ray) : Ray := (a.1+a.2,a.2)
def unright (a : Ray) : Ray := (a.1,a.2-a.1)
def right (a : Ray) : Ray := (a.1,a.1+a.2)

theorem unleft_det (u v : Ray) : det (unleft u) (unleft v)=det u v := by
  unfold det unleft; ring

theorem unright_det (u v : Ray) : det (unright u) (unright v)=det u v := by
  unfold det unright; ring

theorem left_unleft (u : Ray) : left (unleft u)=u := by
  apply Prod.ext <;> simp [left,unleft]

theorem right_unright (u : Ray) : right (unright u)=u := by
  apply Prod.ext <;> simp [right,unright]

theorem Chain.unleft {xs : List Ray} (h : Chain east xs middle) :
    Chain east (xs.map unleft) north := by
  have he : middle.2≤middle.1 := by decide
  have hm := h.left_of_end he
  exact h.map DouaiRankTwo.unleft (by norm_num [Nonnegative,DouaiRankTwo.unleft,DouaiRankTwo.unright,east,middle,north]) (by norm_num [Nonnegative,DouaiRankTwo.unleft,DouaiRankTwo.unright,east,middle,north])
    (fun a ha => ⟨by
      change 0 ≤ a.1-a.2
      exact sub_nonneg.mpr (hm.2 a ha).le,
      (h.members_nonneg a ha).2⟩) unleft_det

theorem Chain.unright {xs : List Ray} (h : Chain middle xs north) :
    Chain east (xs.map unright) north := by
  have he : middle.1≤middle.2 := by decide
  have hm := h.right_of_start he
  exact h.map DouaiRankTwo.unright (by norm_num [Nonnegative,DouaiRankTwo.unleft,DouaiRankTwo.unright,east,middle,north]) (by norm_num [Nonnegative,DouaiRankTwo.unleft,DouaiRankTwo.unright,east,middle,north])
    (fun a ha => ⟨(h.members_nonneg a ha).1,by
      change 0 ≤ a.2-a.1
      exact sub_nonneg.mpr (hm.2 a ha).le⟩) unright_det

/-- Recursive mediant subdivision tree for the standard cone. At each
node insert the mediant, then refine each child cone independently. -/
inductive MediantTree : Type
  | leaf : MediantTree
  | branch : MediantTree → MediantTree → MediantTree

def MediantTree.rays : MediantTree → List Ray
  | .leaf => []
  | .branch l r => l.rays.map left ++ middle :: r.rays.map right

theorem Chain.generated (xs : List Ray) (h : Chain east xs north) :
    ∃ t : MediantTree, t.rays=xs := by
  by_cases hn : xs=[]
  · exact ⟨MediantTree.leaf,hn.symm⟩
  · obtain ⟨l,r,hr⟩ := List.append_of_mem (contains_mediant h hn)
    subst xs
    obtain ⟨hl,hr'⟩ := Chain.split h
    obtain ⟨tl,htl⟩ := Chain.generated (l.map DouaiRankTwo.unleft) hl.unleft
    obtain ⟨tr,htr⟩ := Chain.generated (r.map DouaiRankTwo.unright) hr'.unright
    refine ⟨MediantTree.branch tl tr,?_⟩
    simp [MediantTree.rays,htl,htr,List.map_map,Function.comp_def,left_unleft,right_unright]
termination_by xs.length
decreasing_by
  all_goals
    simp
    have hlen := congrArg List.length hr
    simp at hlen
    omega

#print axioms Chain.generated
end DouaiRankTwo


