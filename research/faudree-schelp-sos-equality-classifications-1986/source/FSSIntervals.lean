module
public import FSSBase
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace FSS1986
open Finset
open scoped Classical

/-- Cyclic distance in the increasing direction. -/
def cycDist {l : ℕ} (s t : Fin l) : ℕ := (t.val + l - s.val) % l

theorem cycDist_lt {l : ℕ} (s t : Fin l) : cycDist s t < l :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)

@[simp] theorem cyc_zero {l : ℕ} (s : Fin l) : cyc s 0 = s := by
  apply Fin.ext
  change (s.val + 0) % l = s.val
  simp [Nat.mod_eq_of_lt s.isLt]

theorem cyc_add {l : ℕ} (s : Fin l) (a b : ℕ) :
    cyc (cyc s a) b = cyc s (a+b) := by
  apply Fin.ext
  change ((s.val+a)%l+b)%l = (s.val+(a+b))%l
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem cyc_period {l : ℕ} (s : Fin l) (a : ℕ) : cyc s (l+a) = cyc s a := by
  apply Fin.ext
  change (s.val+(l+a))%l = (s.val+a)%l
  rw [show s.val+(l+a) = (s.val+a)+l by omega, Nat.add_mod_right]

@[simp] theorem cyc_full {l : ℕ} (s : Fin l) : cyc s l = s := by
  simpa only [Nat.add_zero,cyc_zero] using cyc_period s 0

theorem cyc_mod_arg {l : ℕ} (s : Fin l) (a : ℕ) : cyc s (a%l) = cyc s a := by
  apply Fin.ext
  exact Nat.add_mod_mod _ _ _

theorem cyc_val_of_lt {l : ℕ} (s : Fin l) {a : ℕ} (ha : a<l) :
    (cyc s a).val = if s.val+a<l then s.val+a else s.val+a-l := by
  have hs:=s.isLt
  change (s.val+a)%l = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : l≤s.val+a),Nat.mod_eq_of_lt (by omega)]

theorem cyc_inj_lt {l : ℕ} (s : Fin l) {a b : ℕ} (ha : a<l) (hb : b<l)
    (h : cyc s a=cyc s b) : a=b := by
  have hv := congrArg Fin.val h
  rw [cyc_val_of_lt s ha,cyc_val_of_lt s hb] at hv
  split_ifs at hv <;> omega

theorem cyc_injective_lt {l : ℕ} (s : Fin l) {a b : ℕ} (ha : a<l) (hb : b<l)
    (h : cyc s a=cyc s b) : a=b := cyc_inj_lt s ha hb h

theorem cyc_lt_ne {l : ℕ} (s : Fin l) {a b : ℕ} (hab : a<b) (hb : b<l) :
    cyc s a≠cyc s b := fun h => (Nat.ne_of_lt hab) (cyc_inj_lt s (hab.trans hb) hb h)

theorem cyc_inj_start {l : ℕ} (i : ℕ) : Function.Injective (fun s : Fin l => cyc s i) := by
  intro s t h
  have hs:=s.isLt
  have ht:=t.isLt
  have hi : i%l<l := Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)
  have hr : cyc s (i%l)=cyc t (i%l) := by simpa only [cyc_mod_arg] using h
  have hv := congrArg Fin.val hr
  rw [cyc_val_of_lt s hi,cyc_val_of_lt t hi] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

theorem cycDist_cases {l : ℕ} (s t : Fin l) :
    cycDist s t = if s.val≤t.val then t.val-s.val else l+t.val-s.val := by
  have hs:=s.isLt
  have ht:=t.isLt
  unfold cycDist
  split_ifs with h
  · have hle : l≤t.val+l-s.val := by omega
    rw [Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt (by omega)]
    omega
  · exact (Nat.mod_eq_of_lt (by omega : t.val+l-s.val<l)).trans (by omega)

@[simp] theorem cycDist_self {l : ℕ} (s : Fin l) : cycDist s s=0 := by
  simp [cycDist_cases]

@[simp] theorem cyc_cycDist {l : ℕ} (s t : Fin l) : cyc s (cycDist s t)=t := by
  have hs:=s.isLt
  have ht:=t.isLt
  apply Fin.ext
  change (s.val+cycDist s t)%l=t.val
  rw [cycDist_cases]
  split_ifs with h
  · rw [show s.val+(t.val-s.val)=t.val by omega,Nat.mod_eq_of_lt t.isLt]
  · rw [show s.val+(l+t.val-s.val)=t.val+l by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt t.isLt]

theorem cycDist_cyc {l : ℕ} (s : Fin l) {a : ℕ} (ha : a<l) : cycDist s (cyc s a)=a := by
  apply cyc_inj_lt s (cycDist_lt s (cyc s a)) ha
  simp only [cyc_cycDist]

theorem cycDist_eq_zero_iff {l : ℕ} (s t : Fin l) : cycDist s t=0 ↔ s=t := by
  constructor
  · intro h
    simpa only [h,cyc_zero] using (cyc_cycDist s t)
  · rintro rfl
    exact cycDist_self s

theorem cycDist_rot {l : ℕ} (s : Fin l) {d i : ℕ} (hd : d<l) (hi : i<l) :
    cycDist (cyc s d) (cyc s i) = if d≤i then i-d else l-d+i := by
  split_ifs with h
  · have hdi : i-d<l := by omega
    have he : cyc (cyc s d) (i-d)=cyc s i := by
      rw [cyc_add,show d+(i-d)=i by omega]
    rw [← he,cycDist_cyc _ hdi]
  · have hdi : l-d+i<l := by omega
    have he : cyc (cyc s d) (l-d+i)=cyc s i := by
      rw [cyc_add,show d+(l-d+i)=l+i by omega,cyc_period]
    rw [← he,cycDist_cyc _ hdi]

theorem cyc_next_prev {l : ℕ} (s : Fin l) : cyc (cyc s (l-1)) 1=s := by
  have hs:=s.isLt
  rw [cyc_add,show l-1+1=l by omega,cyc_full]

theorem cyc_prev_next {l : ℕ} (s : Fin l) : cyc (cyc s 1) (l-1)=s := by
  have hs:=s.isLt
  rw [cyc_add,show 1+(l-1)=l by omega,cyc_full]

theorem mem_run {l : ℕ} {s x : Fin l} {k : ℕ} :
    x ∈ run s k ↔ ∃ i<k, cyc s i=x := by
  classical
  simp only [run,Finset.mem_image,Finset.mem_range]

theorem run_card {l : ℕ} (s : Fin l) {k : ℕ} (hk : k≤l) : (run s k).card=k := by
  classical
  unfold run
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro a ha b hb hab
    exact cyc_inj_lt s ((Finset.mem_range.mp ha).trans_le hk)
      ((Finset.mem_range.mp hb).trans_le hk) hab

theorem run_mem_dist {l : ℕ} {s x : Fin l} {k : ℕ} (hk : k≤l) :
    x∈run s k ↔ cycDist s x<k := by
  rw [mem_run]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa only [cycDist_cyc s (hi.trans_le hk)] using hi
  · intro h
    exact ⟨cycDist s x,h,cyc_cycDist s x⟩

theorem run_self_mem {l : ℕ} (s : Fin l) {k : ℕ} (hk : 0<k) : s∈run s k :=
  mem_run.mpr ⟨0,hk,cyc_zero s⟩

theorem run_all {l : ℕ} (s : Fin l) : run s l=univ := by
  ext x
  simp only [run_mem_dist (le_rfl : l≤l),Finset.mem_univ]
  exact iff_true_intro (cycDist_lt s x)

theorem run_succ {l : ℕ} (s : Fin l) (k : ℕ) :
    run s (k+1) = insert s (run (cyc s 1) k) := by
  classical
  ext x
  simp only [mem_run,Finset.mem_insert]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl|h
    · exact Or.inl (cyc_zero s)
    · right
      exact ⟨i-1,by omega,by rw [cyc_add,show 1+(i-1)=i by omega]⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨0,by omega,cyc_zero _⟩
    · exact ⟨1+i,by omega,(cyc_add s 1 i).symm⟩

theorem run_last_insert {l : ℕ} (s : Fin l) (k : ℕ) :
    run s (k+1) = insert (cyc s k) (run s k) := by
  classical
  ext x
  simp only [mem_run,Finset.mem_insert]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i=k
    · exact Or.inl (congrArg (cyc s) h)
    · exact Or.inr ⟨i,by omega,rfl⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨k,by omega,rfl⟩
    · exact ⟨i,by omega,rfl⟩

theorem run_mono_length {l : ℕ} (s : Fin l) {k j : ℕ} (h : k≤j) :
    run s k ⊆ run s j := by
  intro x hx
  obtain ⟨i,hi,he⟩ := mem_run.mp hx
  exact mem_run.mpr ⟨i,hi.trans_le h,he⟩

theorem run_compl {l : ℕ} (s : Fin l) {k : ℕ} (hk : k≤l) :
    univ \ run s k = run (cyc s k) (l-k) := by
  classical
  rcases lt_or_eq_of_le hk with hlt|rfl
  · ext x
    have hi := cycDist_lt s x
    have hrot := cycDist_rot s hlt hi
    rw [cyc_cycDist] at hrot
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,
      run_mem_dist hk,run_mem_dist (by omega : l-k≤l),hrot]
    split_ifs <;> omega
  · rw [run_all]
    simp [run,Finset.range_zero]

theorem run_sdiff_card {l : ℕ} (s t : Fin l) {k : ℕ} (hk : k≤l) :
    (run s k \ run t k).card =
      min (min (cycDist s t) (l-cycDist s t)) (min k (l-k)) := by
  classical
  let d:=cycDist s t
  have hd : d<l := cycDist_lt s t
  have ht : cyc s d=t := cyc_cycDist s t
  have hre : run s k \ run t k = (Ico (k+d-l) (min k d)).image (cyc s) := by
    ext x
    have hi:=cycDist_lt s x
    have hrot := cycDist_rot s hd hi
    rw [ht,cyc_cycDist] at hrot
    simp only [Finset.mem_sdiff,run_mem_dist hk,Finset.mem_image,Finset.mem_Ico]
    constructor
    · rintro ⟨h1,h2⟩
      have h2' : ¬ (if d≤cycDist s x then cycDist s x-d else l-d+cycDist s x)<k := by
        rw [← hrot]
        exact h2
      refine ⟨cycDist s x, ?_,cyc_cycDist s x⟩
      split_ifs at h2' <;> omega
    · rintro ⟨i,hi',hix⟩
      have hilt : i<l := by omega
      have heq : cycDist s x=i := by rw [← hix,cycDist_cyc s hilt]
      rw [heq,hrot,heq]
      split_ifs <;> omega
  rw [hre,Finset.card_image_of_injOn]
  · rw [Nat.card_Ico]
    change min k d-(k+d-l)=min (min d (l-d)) (min k (l-k))
    omega
  · intro a ha b hb he
    have ha' := Finset.mem_Ico.mp ha
    have hb' := Finset.mem_Ico.mp hb
    exact cyc_inj_lt s (by omega) (by omega) he

theorem run_inter_card {l : ℕ} (s t : Fin l) {k : ℕ} (hk : k≤l) :
    (run s k ∩ run t k).card = k-
      min (min (cycDist s t) (l-cycDist s t)) (min k (l-k)) := by
  have h := Finset.card_sdiff_add_card_inter (run s k) (run t k)
  rw [run_sdiff_card s t hk,run_card s hk] at h
  omega

theorem run_inj_start {l : ℕ} {s t : Fin l} {k : ℕ} (hk : 0<k) (hkl : k<l)
    (h : run s k=run t k) : s=t := by
  have hd:=cycDist_lt s t
  have hzero:=run_sdiff_card s t hkl.le
  rw [h,Finset.sdiff_self,Finset.card_empty] at hzero
  have he : cycDist s t=0 := by omega
  exact (cycDist_eq_zero_iff s t).mp he

theorem run_near {l : ℕ} {s t : Fin l} {k : ℕ} (hk : 2≤k) (hkl : k+2≤l)
    (hne : s≠t) (h : k-1≤(run s k ∩ run t k).card) :
    t=cyc s 1 ∨ s=cyc t 1 := by
  rw [run_inter_card s t (by omega : k≤l)] at h
  have hd := cycDist_lt s t
  have hp : cycDist s t≠0 := fun hz => hne ((cycDist_eq_zero_iff s t).mp hz)
  have hh : cycDist s t=1 ∨ cycDist s t=l-1 := by omega
  rcases hh with h1|h2
  · exact Or.inl (by simpa only [h1] using (cyc_cycDist s t).symm)
  · right
    have he : t=cyc s (l-1) := by simpa only [h2] using (cyc_cycDist s t).symm
    rw [he,cyc_next_prev]

theorem run_shift_inter {l : ℕ} (s : Fin l) {k : ℕ} (hk:0<k) (hkl:k<l) :
    run s k ∩ run (cyc s 1) k = run (cyc s 1) (k-1) := by
  classical
  ext x
  have hi:=cycDist_lt s x
  have hrot := cycDist_rot s (by omega : 1<l) hi
  rw [cyc_cycDist] at hrot
  simp only [Finset.mem_inter, run_mem_dist hkl.le,
    run_mem_dist (by omega : k-1≤l),hrot]
  split_ifs <;> omega

theorem run_shift_sdiff {l : ℕ} (s : Fin l) {k : ℕ} (hk:0<k) (hkl:k<l) :
    run s k \ run (cyc s 1) k = {s} := by
  classical
  have hc := run_sdiff_card s (cyc s 1) hkl.le
  rw [cycDist_cyc s (by omega : 1<l)] at hc
  have hc' : (run s k \ run (cyc s 1) k).card=1 := by omega
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have he : x=s:=Finset.mem_singleton.mp hx
    subst x
    refine Finset.mem_sdiff.mpr ⟨run_self_mem s hk,?_⟩
    rw [run_mem_dist hkl.le]
    have hrot := cycDist_rot s (by omega : 1<l) (by omega : 0<l)
    rw [cyc_zero] at hrot
    have hz : ¬ (1:ℕ)≤0 := by omega
    simp only [hz,ite_false,Nat.add_zero] at hrot
    omega
  · simp [hc']

theorem run_shift_sdiff_rev {l : ℕ} (s : Fin l) {k : ℕ} (hk:0<k) (hkl:k<l) :
    run (cyc s 1) k \ run s k = {cyc s k} := by
  classical
  have h : (run s k \ run (cyc s 1) k).card = (run (cyc s 1) k \ run s k).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr (by rw [run_card s hkl.le,run_card (cyc s 1) hkl.le])
  have hc : (run (cyc s 1) k \ run s k).card=1 := by
    rw [← h,run_shift_sdiff s hk hkl,Finset.card_singleton]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have he : x=cyc s k:=Finset.mem_singleton.mp hx
    subst x
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · exact mem_run.mpr ⟨k-1,by omega,by rw [cyc_add,show 1+(k-1)=k by omega]⟩
    · rw [run_mem_dist hkl.le,cycDist_cyc s hkl]
      omega
  · simp [hc]

/-- At most two distinct k-runs can contain a given (k−1)-set. For k<l
this statement also bounds the number of starts. -/
theorem near_run_starts_card_le_two {l k : ℕ} (hk : 2≤k) (hkl : k<l)
    (T : Finset (Fin l)) (hT : T.card=k-1) :
    (univ.filter (fun s : Fin l => T⊆run s k)).card≤2 := by
  classical
  let U:=univ.filter (fun s : Fin l => T⊆run s k)
  change U.card≤2
  by_cases hborder : k+1=l
  · have hinj := Finset.card_image_of_injective U (cyc_inj_start (l:=l) k)
    have hsub : U.image (fun s=>cyc s k) ⊆ univ \ T := by
      intro x hx
      obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hx
      have hTs : T⊆run s k := (Finset.mem_filter.mp hs).2
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro ht
      have hr := (run_mem_dist hkl.le).mp (hTs ht)
      rw [cycDist_cyc s hkl] at hr
      omega
    have hc := Finset.card_le_card hsub
    rw [hinj,Finset.card_sdiff_of_subset (Finset.subset_univ T),Finset.card_univ,
      Fintype.card_fin,hT] at hc
    omega
  · have hdeep : k+2≤l := by omega
    by_cases hne : U.Nonempty
    · obtain ⟨s,hs⟩:=hne
      have hTs : T⊆run s k := (Finset.mem_filter.mp hs).2
      let p:=cyc s (l-1)
      let q:=cyc s 1
      have hp : cyc p 1=s := cyc_next_prev s
      have hq : cyc p 2=q := by
        rw [show 2=1+1 by omega,← cyc_add,hp]
      have hcover : U⊆{s,p,q} := by
        intro t ht
        have hTt : T⊆run t k := (Finset.mem_filter.mp ht).2
        by_cases hst : s=t
        · simp [hst]
        · have hcard : k-1≤(run s k ∩run t k).card := by
            rw [← hT]
            exact Finset.card_le_card (fun x hx=>Finset.mem_inter.mpr ⟨hTs hx,hTt hx⟩)
          rcases run_near hk hdeep hst hcard with h1|h2
          · simp [q,h1]
          · have he : t=p := by
              have he' := congrArg (fun v : Fin l =>cyc v (l-1)) h2
              rw [cyc_prev_next] at he'
              exact he'.symm
            simp [he]
      have hnotboth : ¬ (p∈U ∧ q∈U) := by
        rintro ⟨hpu,hqu⟩
        have hTp : T⊆run p k := (Finset.mem_filter.mp hpu).2
        have hTq : T⊆run q k := (Finset.mem_filter.mp hqu).2
        have hcard := Finset.card_le_card (show T⊆run p k∩run q k from
          fun x hx=>Finset.mem_inter.mpr ⟨hTp hx,hTq hx⟩)
        rw [hT,run_inter_card p q hkl.le,← hq,
          cycDist_cyc p (by omega : 2<l)] at hcard
        omega
      by_cases hpu : p∈U
      · have hqu : q∉U := fun h=>hnotboth ⟨hpu,h⟩
        have hsub : U⊆{s,p} := by
          intro t ht
          have h:=hcover ht
          simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
          rcases h with rfl|rfl|rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hqu ht).elim
        exact (Finset.card_le_card hsub).trans (by
          simpa only [Finset.card_singleton] using (Finset.card_insert_le s {p} ))
      · have hsub : U⊆{s,q} := by
          intro t ht
          have h:=hcover ht
          simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
          rcases h with rfl|rfl|rfl
          · exact Or.inl rfl
          · exact (hpu ht).elim
          · exact Or.inr rfl
        exact (Finset.card_le_card hsub).trans (by
          simpa only [Finset.card_singleton] using (Finset.card_insert_le s {q} ))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

theorem near_runs_card_le_two {l k : ℕ} (hk : 2≤k) (hkl:k≤l)
    (T : Finset (Fin l)) (hT:T.card=k-1) :
    ((univ.filter (fun s : Fin l => T⊆run s k)).image (fun s=>run s k)).card≤2 := by
  classical
  rcases lt_or_eq_of_le hkl with hlt|rfl
  · exact Finset.card_image_le.trans (near_run_starts_card_le_two hk hlt T hT)
  · have hsub : ((univ.filter (fun s : Fin k=>T⊆run s k)).image (fun s=>run s k))
        ⊆ {univ} := by
      intro A hA
      obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hA
      exact Finset.mem_singleton.mpr (run_all s)
    exact (Finset.card_le_card hsub).trans (by simp)

end FSS1986
