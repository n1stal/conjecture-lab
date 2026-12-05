module
public import FSSFactorReconstruct
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

noncomputable def coreRun {q : ℕ} (s : Fin q) (k : ℕ) : Finset (Fin q) :=
  run (cyc s 1) (k-1)

def prevIdx {q : ℕ} (s : Fin q) : Fin q := cyc s (q-1)

def FlipAllowed {q : ℕ} (s : Fin q) (k : ℕ) (i j : Fin q) : Prop :=
  (i=cyc s k ∧ j=s) ∨ (i=prevIdx s ∧ j=cyc s (k-1))

theorem flip_allowed_iff {q k : ℕ} (s i j : Fin q) :
    ((i=cyc s k ∧ j=s) ∨ (cyc i 1=s ∧ j=cyc s (k-1))) ↔
      FlipAllowed s k i j := by
  unfold FlipAllowed prevIdx
  constructor
  · rintro (h|⟨hi,hj⟩)
    · exact Or.inl h
    · right
      exact ⟨(cyc_inj_start (l:=q) 1) (hi.trans (cyc_next_prev s).symm),hj⟩
  · rintro (h|⟨hi,hj⟩)
    · exact Or.inl h
    · right
      exact ⟨by rw [hi,cyc_next_prev],hj⟩

theorem coreRun_mem {q k : ℕ} (hk : 0<k) {s j : Fin q} :
    j∈coreRun s k ↔ ∃ a, 1≤a ∧ a<k ∧ cyc s a=j := by
  rw [coreRun,mem_run]
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨1+a,by omega,by omega,?_⟩
    simpa only [cyc_add] using he
  · rintro ⟨a,ha,hlt,he⟩
    refine ⟨a-1,by omega,?_⟩
    rwa [cyc_add,show 1+(a-1)=a by omega]

theorem coreRun_left {q k : ℕ} (hk : 0<k) (s : Fin q) :
    run s k=insert s (coreRun s k) := by
  simpa [coreRun,show k-1+1=k by omega] using run_succ s (k-1)

theorem coreRun_right {q k : ℕ} (hk : 0<k) (hkl:k<q) (s : Fin q) :
    run (cyc s 1) k=insert (cyc s k) (coreRun s k) := by
  classical
  have hI := run_shift_inter s hk hkl
  have hD := run_shift_sdiff_rev s hk hkl
  ext j
  constructor
  · intro hj
    by_cases hi : j∈run s k
    · exact mem_insert_of_mem (show j∈coreRun s k by
        rw [coreRun,←hI]; exact mem_inter.mpr ⟨hi,hj⟩)
    · have hm : j∈run (cyc s 1) k \ run s k := mem_sdiff.mpr ⟨hj,hi⟩
      rw [hD,mem_singleton] at hm
      exact mem_insert.mpr (Or.inl hm)
  · intro hj
    rcases mem_insert.mp hj with h|h
    · have hm : j∈run (cyc s 1) k \ run s k := by rw [hD,mem_singleton]; exact h
      exact (mem_sdiff.mp hm).1
    · rw [coreRun,←hI] at h
      exact (mem_inter.mp h).2

theorem coreRun_endpoints_out {q k : ℕ} (hk : 0<k) (hkl:k<q) (s : Fin q) :
    s∉coreRun s k ∧ cyc s k∉coreRun s k ∧ s≠cyc s k := by
  constructor
  · intro h
    obtain ⟨a,ha,hak,he⟩ := (coreRun_mem hk).mp h
    have he' : cyc s a=cyc s 0 := by simpa using he
    have := cyc_inj_lt s (hak.trans hkl) (by omega : 0<q) he'
    omega
  constructor
  · intro h
    obtain ⟨a,ha,hak,he⟩ := (coreRun_mem hk).mp h
    have := cyc_inj_lt s (hak.trans hkl) hkl he
    omega
  · exact fun he => (cyc_lt_ne s (a:=0) hk hkl) (by simpa using he)

theorem flip_under_both_impossible {q k : ℕ} (hq:5≤q) (hk:2≤k)
    (hkl:k+2≤q) (s i j : Fin q)
    (h0 : FlipAllowed s k i j) (h1:FlipAllowed (cyc s 1) k i j) : False := by
  unfold FlipAllowed prevIdx at h0 h1
  simp only [cyc_add,show 1+(q-1)=q by omega,cyc_full,
    show 1+(k-1)=k by omega] at h1
  rcases h0 with ⟨hi,hj⟩|⟨hi,hj⟩ <;>
    rcases h1 with ⟨hi',hj'⟩|⟨hi',hj'⟩
  · have he : cyc s 0=cyc s 1 := by
      simpa only [cyc_zero] using hj.symm.trans hj'
    have := cyc_inj_lt s (by omega : 0<q) (by omega : 1<q) he
    omega
  · have he : cyc s k=cyc s 0 := by
      simpa only [cyc_zero] using hi.symm.trans hi'
    have := cyc_inj_lt s (by omega : k<q) (by omega : 0<q) he
    omega
  · have he : cyc s (q-1)=cyc s (1+k) := hi.symm.trans hi'
    have he' := cyc_inj_lt s (by omega : q-1<q) (by omega : 1+k<q) he
    have hh : cyc s (k-1)=cyc s 1 := hj.symm.trans hj'
    have hh' := cyc_inj_lt s (by omega : k-1<q) (by omega : 1<q) hh
    omega
  · have he : cyc s (q-1)=cyc s 0 := by
      simpa only [cyc_zero] using hi.symm.trans hi'
    have := cyc_inj_lt s (by omega : q-1<q) (by omega : 0<q) he
    omega

theorem flip_core_endpoint_impossible {q k : ℕ} (hq:5≤q) (hk:2≤k)
    (hkl:k+2≤q) (s i j : Fin q)
    (hi : i=s ∨ i=cyc s k) (hj : j∈coreRun s k)
    (h : FlipAllowed s k i j ∨ FlipAllowed (cyc s 1) k i j) : False := by
  obtain ⟨ha,hb,hab⟩:=coreRun_endpoints_out (by omega : 0<k) (by omega : k<q) s
  rcases h with h|h
  · rcases h with ⟨_,rfl⟩|⟨hp,_⟩
    · exact ha hj
    · rcases hi with hi|hi
      · have he : cyc s 0=cyc s (q-1) := by simpa [prevIdx,hi] using hp
        have := cyc_inj_lt s (by omega : 0<q) (by omega : q-1<q) he
        omega
      · have he : cyc s k=cyc s (q-1) := by simpa [prevIdx,hi] using hp
        have := cyc_inj_lt s (by omega : k<q) (by omega : q-1<q) he
        omega
  · rcases h with ⟨hp,_⟩|⟨_,hEnd⟩
    · rw [cyc_add] at hp
      rcases hi with hi|hi
      · have he : cyc s 0=cyc s (1+k) := by simpa [hi] using hp
        have := cyc_inj_lt s (by omega : 0<q) (by omega : 1+k<q) he
        omega
      · have he : cyc s k=cyc s (1+k) := by simpa [hi] using hp
        have := cyc_inj_lt s (by omega : k<q) (by omega : 1+k<q) he
        omega
    · rw [cyc_add,show 1+(k-1)=k by omega] at hEnd
      exact hb (by simpa [hEnd] using hj)

theorem run_start_of_prev_absent {q k : ℕ} {s j : Fin q}
    (hj : j∈run s k) (hp : prevIdx j∉run s k) : s=j := by
  obtain ⟨a,ha,he⟩:=mem_run.mp hj
  by_cases hz : a=0
  · simpa [hz] using he
  · have hprev : cyc (cyc s (a-1)) 1=j := by
      rw [cyc_add,show a-1+1=a by omega,he]
    have hh : prevIdx j=cyc s (a-1) := by
      rw [prevIdx,←hprev,cyc_prev_next]
    exact (hp (mem_run.mpr ⟨a-1,by omega,hh.symm⟩)).elim

/-- Swapping both endpoints simultaneously cannot leave a k-interval,
except the separately treated four-cycle k=2. -/
theorem no_double_boundary_run {q k : ℕ} (hq:5≤q) (hk:2≤k)
    (hkl:k+2≤q) (s : Fin q) :
    ¬ ∃t:Fin q,run t k⊆insert (prevIdx s)
      (insert (cyc s k) (((run s k).erase s).erase (cyc s (k-1)))) := by
  classical
  let p:=prevIdx s
  let b:=cyc s k
  let e:=cyc s (k-1)
  let J:=run s k
  let I:=((J.erase s).erase e)
  let E:=insert p (insert b I)
  have hse : s≠e := fun h => (cyc_lt_ne s (a:=0) (by omega) (by omega : k-1<q))
    (by simpa [e] using h)
  have hsJ : s∈J := run_self_mem _ (by omega)
  have heJ : e∈J := mem_run.mpr ⟨k-1,by omega,rfl⟩
  have hbJ : b∉J := by
    change cyc s k∉run s k
    rw [run_mem_dist (by omega : k≤q),cycDist_cyc s (by omega : k<q)]
    omega
  have hpJ : p∉J := by
    change prevIdx s∉run s k
    rw [run_mem_dist (by omega : k≤q),prevIdx,cycDist_cyc s (by omega : q-1<q)]
    omega
  have hpb : p≠b := fun h => (cyc_lt_ne s (a:=k) (by omega) (by omega : q-1<q))
    (by simpa [p,b,prevIdx] using h.symm)
  have hIcard : I.card=k-2 := by
    change ((J.erase s).erase e).card=k-2
    rw [card_erase_of_mem (mem_erase.mpr ⟨hse.symm,heJ⟩),card_erase_of_mem hsJ]
    change (run s k).card-1-1=k-2
    rw [run_card s (by omega : k≤q)]
    omega
  have hIb : b∉I := fun h=>hbJ (mem_erase.mp (mem_erase.mp h).2).2
  have hIp : p∉I := fun h=>hpJ (mem_erase.mp (mem_erase.mp h).2).2
  have hEcard : E.card=k := by
    change (insert p (insert b I)).card=k
    rw [card_insert_of_notMem (by simp [hpb,hIp]),card_insert_of_notMem hIb,hIcard]
    omega
  intro h
  obtain ⟨t,hsub⟩:=h
  have hR : run t k=E := eq_of_subset_of_card_le hsub
    (by rw [hEcard,run_card t (by omega : k≤q)])
  have hsE : s∉E := by
    have hpne : s≠p := fun h=>hpJ (by simpa [h] using hsJ)
    have hbne : s≠b := fun h=>hbJ (by simpa [h] using hsJ)
    simp [E,I,hpne,hbne]
  have heE : e∉E := by
    have hpne : e≠p := fun h=>hpJ (by simpa [h] using heJ)
    have hbne : e≠b := fun h=>hbJ (by simpa [h] using heJ)
    simp [E,I,hpne,hbne]
  by_cases htwo : k=2
  · have hIempty : I=∅ := card_eq_zero.mp (by omega)
    have hR' : run t k={p,b} := by simpa [E,hIempty] using hR
    have hbR : b∈run t k := by rw [hR']; simp
    have hprev : prevIdx b=e := by
      have hh : cyc e 1=b := by
        change cyc (cyc s (k-1)) 1=cyc s k
        rw [cyc_add,show k-1+1=k by omega]
      rw [prevIdx,←hh,cyc_prev_next]
    have ht : t=b := run_start_of_prev_absent hbR (by rw [hprev,hR]; exact heE)
    have hc : cyc b 1∈run t k := by rw [ht]; exact mem_run.mpr ⟨1,by omega,rfl⟩
    rw [hR'] at hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with hc|hc
    · change cyc (cyc s k) 1=cyc s (q-1) at hc
      rw [cyc_add] at hc
      have := cyc_inj_lt s (by omega : k+1<q) (by omega : q-1<q) hc
      omega
    · change cyc (cyc s k) 1=cyc s k at hc
      rw [cyc_add] at hc
      have := cyc_inj_lt s (by omega : k+1<q) (by omega : k<q) hc
      omega
  · let hidx:=cyc s 1
    have hidxJ : hidx∈J := mem_run.mpr ⟨1,by omega,rfl⟩
    have hidxs : hidx≠s := fun heq=>
      (cyc_lt_ne s (a:=0) (by omega) (by omega : 1<q)) (by simpa [hidx] using heq.symm)
    have hidxe : hidx≠e := cyc_lt_ne s (a:=1) (b:=k-1) (by omega) (by omega)
    have hidxI : hidx∈I := mem_erase.mpr ⟨hidxe,mem_erase.mpr ⟨hidxs,hidxJ⟩⟩
    have hidxR : hidx∈run t k := by rw [hR]; simp [E,hidxI]
    have ht : t=hidx := run_start_of_prev_absent hidxR (by
      change prevIdx (cyc s 1)∉run t k
      rw [prevIdx,cyc_prev_next,hR]; exact hsE)
    have heR : e∈run t k := by
      rw [ht]
      refine mem_run.mpr ⟨k-2,by omega,?_⟩
      change cyc (cyc s 1) (k-2)=cyc s (k-1)
      rw [cyc_add,show 1+(k-2)=k-1 by omega]
    exact heE (by simpa [hR] using heR)

end FSS1986
