module
public import FSSIntervals

@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

/-- Rotate a set of cycle positions. -/
noncomputable def turnSet {l : ℕ} (S : Finset (Fin l)) (d : ℕ) : Finset (Fin l) :=
  S.image (fun s=>cyc s d)

lemma mem_turnSet {l : ℕ} {S : Finset (Fin l)} {d : ℕ} {x : Fin l} :
    x∈turnSet S d ↔ ∃s∈S,cyc s d=x := by
  simp only [turnSet,Finset.mem_image]

lemma turnSet_card {l : ℕ} (S : Finset (Fin l)) (d : ℕ) :
    (turnSet S d).card=S.card := by
  exact Finset.card_image_of_injective _ (cyc_inj_start d)

/-- Expand by every forward rotation of at most d positions. -/
noncomputable def spreadSet {l : ℕ} (S : Finset (Fin l)) (d : ℕ) : Finset (Fin l) :=
  (Finset.range (d+1)).biUnion (fun j=>turnSet S j)

lemma mem_spreadSet {l : ℕ} {S : Finset (Fin l)} {d : ℕ} {x : Fin l} :
    x∈spreadSet S d ↔ ∃s∈S, ∃j≤d, cyc s j=x := by
  simp only [spreadSet,Finset.mem_biUnion,Finset.mem_range,mem_turnSet]
  constructor
  · rintro ⟨j,hj,s,hs,he⟩
    exact ⟨s,hs,j,by omega,he⟩
  · rintro ⟨s,hs,j,hj,he⟩
    exact ⟨j,by omega,s,hs,he⟩

lemma subset_spreadSet {l : ℕ} (S : Finset (Fin l)) (d : ℕ) : S⊆spreadSet S d := by
  intro s hs
  exact mem_spreadSet.mpr ⟨s,hs,0,Nat.zero_le _,cyc_zero s⟩

@[simp] lemma spreadSet_zero {l : ℕ} (S : Finset (Fin l)) : spreadSet S 0=S := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,j,hj,he⟩ := mem_spreadSet.mp hx
    have hj0 : j=0 := by omega
    have heq : s=x := by simpa [hj0] using he
    exact heq ▸ hs
  · intro hx
    exact subset_spreadSet S 0 hx

lemma spreadSet_add {l : ℕ} (S : Finset (Fin l)) (a b : ℕ) :
    spreadSet (spreadSet S a) b=spreadSet S (a+b) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,j,hj,rfl⟩ := mem_spreadSet.mp hx
    obtain ⟨s,hs,i,hi,rfl⟩ := mem_spreadSet.mp hu
    exact mem_spreadSet.mpr ⟨s,hs,i+j,by omega,(cyc_add s i j).symm⟩
  · intro hx
    obtain ⟨s,hs,k,hk,rfl⟩ := mem_spreadSet.mp hx
    by_cases h : k≤a
    · refine mem_spreadSet.mpr ⟨cyc s k,mem_spreadSet.mpr ⟨s,hs,k,h,rfl⟩,0,
        Nat.zero_le _,cyc_zero _⟩
    · refine mem_spreadSet.mpr ⟨cyc s a,mem_spreadSet.mpr ⟨s,hs,a,le_rfl,rfl⟩,k-a,
        by omega,?_⟩
      rw [cyc_add,show a+(k-a)=k by omega]

lemma spreadSet_one {l : ℕ} (S : Finset (Fin l)) :
    spreadSet S 1=S ∪ turnSet S 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,j,hj,he⟩ := mem_spreadSet.mp hx
    rcases Nat.eq_zero_or_pos j with rfl|hpos
    · have heq : s=x := by simpa using he
      exact Finset.mem_union_left _ (heq ▸ hs)
    · have hj1 : j=1 := by omega
      subst j
      exact Finset.mem_union_right _ (mem_turnSet.mpr ⟨s,hs,he⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · exact subset_spreadSet S 1 h
    · obtain ⟨s,hs,he⟩ := mem_turnSet.mp h
      exact mem_spreadSet.mpr ⟨s,hs,1,le_rfl,he⟩

lemma spreadSet_strict_growth {l : ℕ} (S : Finset (Fin l))
    (hs : S.Nonempty) (hp : S≠Finset.univ) : S.card+1 ≤ (spreadSet S 1).card := by
  classical
  have hsub := subset_spreadSet S 1
  by_contra hn
  have hEq : S=spreadSet S 1 := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hstep : ∀s∈S,cyc s 1∈S := by
    intro s hss
    rw [hEq,spreadSet_one]
    exact Finset.mem_union_right _ (mem_turnSet.mpr ⟨s,hss,rfl⟩)
  obtain ⟨s,hss⟩ := hs
  have hall : ∀j : ℕ,cyc s j∈S := by
    intro j
    induction j with
    | zero => simpa using hss
    | succ j ih =>
      simpa only [cyc_add,Nat.succ_eq_add_one] using hstep (cyc s j) ih
  apply hp
  apply Finset.eq_univ_of_forall
  intro x
  simpa only [cyc_cycDist] using hall (cycDist s x)

lemma spreadSet_card_growth {l : ℕ} (S : Finset (Fin l)) (d : ℕ)
    (hs : S.Nonempty) : min l (S.card+d)≤(spreadSet S d).card := by
  classical
  induction d with
  | zero => simp
  | succ d ih =>
    let R := spreadSet S d
    have hR : R.Nonempty := hs.mono (subset_spreadSet S d)
    have hnew : spreadSet S (d+1)=spreadSet R 1 := (spreadSet_add S d 1).symm
    rw [hnew]
    by_cases hfull : R=Finset.univ
    · have hc : l≤(spreadSet R 1).card := by
        have hh := Finset.card_le_card (subset_spreadSet R 1)
        simpa [hfull] using hh
      exact (min_le_left _ _).trans hc
    · have hg := spreadSet_strict_growth R hR hfull
      have hRc : R.card<l := by
        have hlow : R⊆(Finset.univ : Finset (Fin l)) := Finset.subset_univ _
        have hcard := Finset.card_le_card hlow
        simp only [Finset.card_univ,Fintype.card_fin] at hcard
        by_contra hn
        apply hfull
        exact Finset.eq_of_subset_of_card_le hlow (by simpa using (show l≤R.card from by omega))
      change min l (S.card+d)≤R.card at ih
      omega

/-- A nonempty cyclic set whose one-step expansion gains just one point is an interval. -/
lemma spreadSet_one_rigid {l : ℕ} {S : Finset (Fin l)} (hs : S.Nonempty)
    (hp : S≠Finset.univ) (hc : (spreadSet S 1).card=S.card+1) :
    ∃s : Fin l,S=run s S.card := by
  classical
  have hcard : (spreadSet S 1 \ S).card=1 := by
    rw [Finset.card_sdiff_of_subset (subset_spreadSet S 1),hc]
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hcard
  have hzmem : z∈spreadSet S 1 \ S := by rw [hz]; simp
  have hzn : z∉S := (Finset.mem_sdiff.mp hzmem).2
  have hex : ∃d : ℕ,d<l ∧ cyc z d∈S := by
    obtain ⟨u,hu⟩ := hs
    exact ⟨cycDist z u,cycDist_lt z u,by simpa only [cyc_cycDist] using hu⟩
  let d := Nat.find hex
  have hd := Nat.find_spec hex
  change d<l ∧ cyc z d∈S at hd
  have hdp : 0<d := by
    by_contra hn
    have he : d=0 := by omega
    exact hzn (by simpa [he] using hd.2)
  have htail : ∀j : ℕ,d+j<l → cyc z (d+j)∈S := by
    intro j
    induction j with
    | zero => intro _; simpa using hd.2
    | succ j ih =>
      intro hlt
      have hm := ih (by omega)
      have hstep : cyc z (d+j+1)∈spreadSet S 1 :=
        mem_spreadSet.mpr ⟨cyc z (d+j),hm,1,le_rfl,by rw [cyc_add]⟩
      by_contra hn
      have hbad : cyc z (d+j+1)∈spreadSet S 1 \ S := Finset.mem_sdiff.mpr ⟨hstep,hn⟩
      rw [hz] at hbad
      have he := Finset.mem_singleton.mp hbad
      have hzero : cyc z (d+j+1)=cyc z 0 := by simpa using he
      exact (cyc_lt_ne z (show 0<d+j+1 from by omega) (by omega)) hzero.symm
  have hrepr : S=run (cyc z d) (l-d) := by
    ext x
    constructor
    · intro hx
      let m := cycDist z x
      have hm : m<l := cycDist_lt z x
      have hmd : d≤m := Nat.find_min' hex ⟨hm,by simpa only [m,cyc_cycDist] using hx⟩
      refine mem_run.mpr ⟨m-d,by omega,?_⟩
      rw [cyc_add,show d+(m-d)=m by omega]
      exact cyc_cycDist z x
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_run.mp hx
      rw [cyc_add]
      exact htail j (by omega)
  have hlen : S.card=l-d := by rw [hrepr,run_card _ (by omega)]
  exact ⟨cyc z d,by simpa only [hlen] using hrepr⟩

end FSS1986
