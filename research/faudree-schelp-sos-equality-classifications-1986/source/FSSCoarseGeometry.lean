module
public import FSSIntervals
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

/-- The exact residue grouping from FSS Theorem 1:
m copies of a k-cycle, followed by r distinct tail positions. -/
def coarseIndex (k m r : ℕ) (hk:0<k) (v:Fin (m*k+r)) : Fin (k+r) :=
  if h : v.val<m*k then
    ⟨v.val%k,(Nat.mod_lt _ hk).trans_le (by omega)⟩
  else ⟨k+(v.val-m*k),by omega⟩

abbrev CoarseV (k m r : ℕ) (hk:0<k) (i:Fin (k+r)) :=
  {v:Fin (m*k+r) // coarseIndex k m r hk v=i}

theorem coarse_mul_ge {k m : ℕ} (hm:0<m) : k≤m*k := by
  simpa using Nat.mul_le_mul_right k (show 1≤m by omega)

def lastBase (k m : ℕ) : ℕ := (m-1)*k

theorem lastBase_add {k m : ℕ} (hm:0<m) : lastBase k m+k=m*k := by
  unfold lastBase
  rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (coarse_mul_ge (k:=k) hm)]

theorem coarse_initial {k m r : ℕ} {hk:0<k} {v:Fin (m*k+r)}
    (h:v.val<m*k) : (coarseIndex k m r hk v).val=v.val%k := by
  simp [coarseIndex,h]

theorem coarse_tail {k m r : ℕ} {hk:0<k} {v:Fin (m*k+r)}
    (h:m*k≤v.val) : (coarseIndex k m r hk v).val=k+(v.val-m*k) := by
  simp [coarseIndex,not_lt_of_ge h]

theorem coarse_last {k m r : ℕ} {hk:0<k} (hm:0<m) {v:Fin (m*k+r)}
    (h:lastBase k m≤v.val) :
    (coarseIndex k m r hk v).val=v.val-lastBase k m := by
  have hB:=lastBase_add (k:=k) hm
  by_cases hv : v.val<m*k
  · rw [coarse_initial hv]
    have he : v.val=(v.val-lastBase k m)+(m-1)*k := by
      simp only [lastBase] at h hB ⊢
      omega
    calc
      v.val%k = ((v.val-lastBase k m)+(m-1)*k)%k := congrArg (fun n : ℕ => n%k) he
      _ = v.val-lastBase k m := by
        rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : v.val-lastBase k m<k)]
  · rw [coarse_tail (by omega : m*k≤v.val)]
    omega

noncomputable def coarseHead (k m r : ℕ) (hk:0<k) (hm:0<m)
    (i:Fin (k+r)) : CoarseV k m r hk i := by
  classical
  by_cases hi : i.val<k
  · let v:Fin (m*k+r):=⟨i.val,by have :=coarse_mul_ge (k:=k) hm; omega⟩
    refine ⟨v,?_⟩
    apply Fin.ext
    rw [coarse_initial (by change i.val<m*k; have:=coarse_mul_ge (k:=k) hm; omega)]
    change i.val%k=i.val
    exact Nat.mod_eq_of_lt hi
  · let v:Fin (m*k+r):=⟨m*k+(i.val-k),by omega⟩
    refine ⟨v,?_⟩
    apply Fin.ext
    rw [coarse_tail (by change m*k≤m*k+(i.val-k); omega)]
    change k+(m*k+(i.val-k)-m*k)=i.val
    omega

def coarseEquiv (k m r : ℕ) (hk:0<k) :
    (Fin (m*k+r)→Bool) ≃ Word (CoarseV k m r hk) where
  toFun w := fun _ v=>w v.1
  invFun w := fun v=>w (coarseIndex k m r hk v) ⟨v,rfl⟩
  left_inv := by intro w; rfl
  right_inv := by
    intro w
    funext i v
    rcases v with ⟨v,hv⟩
    subst i
    rfl

/-- Every start in the last full period or tail is a literal arithmetic
rotation of the shorter q-cycle. -/
theorem coarse_last_rotation {k m r : ℕ} {hk:0<k} (hm:0<m)
    {s:Fin (m*k+r)} (hs:lastBase k m≤s.val) {a:ℕ} (ha:a<k) :
    coarseIndex k m r hk (cyc s a)=cyc (coarseIndex k m r hk s) a := by
  have hB:=lastBase_add (k:=k) hm
  have hmk:=coarse_mul_ge (k:=k) hm
  have hc:=coarse_last (hk:=hk) hm hs
  apply Fin.ext
  change (coarseIndex k m r hk (cyc s a)).val=
    ((coarseIndex k m r hk s).val+a)%(k+r)
  rw [hc]
  by_cases hwrap : s.val+a<m*k+r
  · have hv : (cyc s a).val=s.val+a := by
      change (s.val+a)%(m*k+r)=s.val+a
      exact Nat.mod_eq_of_lt hwrap
    rw [coarse_last (hk:=hk) hm (by omega : lastBase k m≤(cyc s a).val),hv,
      Nat.mod_eq_of_lt (by omega : s.val-lastBase k m+a<k+r)]
    omega
  · have hv : (cyc s a).val=s.val+a-(m*k+r) := by
      change (s.val+a)%(m*k+r)=_
      rw [Nat.mod_eq_sub_mod (by omega : m*k+r≤s.val+a),
        Nat.mod_eq_of_lt (by omega : s.val+a-(m*k+r)<m*k+r)]
    rw [coarse_initial (by omega : (cyc s a).val<m*k),hv,
      Nat.mod_eq_of_lt (by omega : s.val+a-(m*k+r)<k),
      Nat.mod_eq_sub_mod (by omega : k+r≤s.val-lastBase k m+a),
      Nat.mod_eq_of_lt (by omega : s.val-lastBase k m+a-(k+r)<k+r)]
    omega

theorem coarse_last_run_image {k m r : ℕ} {hk:0<k} (hm:0<m)
    {s:Fin (m*k+r)} (hs:lastBase k m≤s.val) :
    (run s k).image (coarseIndex k m r hk)=run (coarseIndex k m r hk s) k := by
  classical
  ext i
  simp only [mem_image,mem_run]
  constructor
  · rintro ⟨v,⟨a,ha,hev⟩,he⟩
    refine ⟨a,ha,?_⟩
    simpa [←hev,coarse_last_rotation hm hs ha] using he
  · rintro ⟨a,ha,he⟩
    exact ⟨cyc s a,⟨a,ha,rfl⟩,(coarse_last_rotation hm hs ha).trans he⟩

def zeroCoarse {k r : ℕ} (hk:0<k) : Fin (k+r) := ⟨0,by omega⟩

theorem mem_zero_run {k r : ℕ} {hk:0<k} {i:Fin (k+r)} :
    i∈run (zeroCoarse hk) k ↔ i.val<k := by
  rw [mem_run]
  constructor
  · rintro ⟨a,ha,rfl⟩
    change (0+a)%(k+r)<k
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega : a<k+r)]
    exact ha
  · intro hi
    refine ⟨i.val,hi,?_⟩
    apply Fin.ext
    change (0+i.val)%(k+r)=i.val
    simp [Nat.mod_eq_of_lt i.isLt]

/-- A start before the last full period sees all k residue classes and no tail. -/
theorem coarse_early_run_image {k m r : ℕ} {hk:0<k} (hm:0<m)
    {s:Fin (m*k+r)} (hs:s.val<lastBase k m) :
    (run s k).image (coarseIndex k m r hk)=run (zeroCoarse hk) k := by
  classical
  have hB:=lastBase_add (k:=k) hm
  have hmk:=coarse_mul_ge (k:=k) hm
  have hval : ∀ a<k,(cyc s a).val=s.val+a := by
    intro a ha
    change (s.val+a)%(m*k+r)=s.val+a
    exact Nat.mod_eq_of_lt (by omega)
  ext i
  rw [mem_zero_run]
  constructor
  · rintro hi
    obtain ⟨v,hv,he⟩:=mem_image.mp hi
    obtain ⟨a,ha,rfl⟩:=mem_run.mp hv
    rw [←he,coarse_initial (by rw [hval a ha]; omega),hval a ha]
    exact Nat.mod_lt _ hk
  · intro hi
    let p:Fin k:=⟨s.val%k,Nat.mod_lt _ hk⟩
    let j:Fin k:=⟨i.val,hi⟩
    let a:=cycDist p j
    have ha : a<k := cycDist_lt p j
    refine mem_image.mpr ⟨cyc s a,mem_run.mpr ⟨a,ha,rfl⟩,?_⟩
    apply Fin.ext
    rw [coarse_initial (by rw [hval a ha]; omega),hval a ha]
    have he := congrArg Fin.val (cyc_cycDist p j)
    change ((s.val%k)+a)%k=i.val at he
    rwa [Nat.mod_add_mod] at he

theorem coarse_run_image {k m r : ℕ} {hk:0<k} (hm:0<m)
    (s:Fin (m*k+r)) :
    ∃i:Fin (k+r),(run s k).image (coarseIndex k m r hk)=run i k := by
  by_cases h:s.val<lastBase k m
  · exact ⟨zeroCoarse hk,coarse_early_run_image hm h⟩
  · exact ⟨coarseIndex k m r hk s,coarse_last_run_image hm (by omega)⟩

noncomputable def coarseFamily {k m r : ℕ} (hk:0<k)
    (A:Finset (Fin (m*k+r)→Bool)) : Finset (Word (CoarseV k m r hk)) :=
  A.map (coarseEquiv k m r hk).toEmbedding

theorem coarse_family_agree {k m r : ℕ} {hk:0<k} (hm:0<m)
    {A:Finset (Fin (m*k+r)→Bool)} (hA:CubeAgree k A) :
    CyclicAgree k (coarseFamily hk A) := by
  classical
  intro w hw u hu
  obtain ⟨x,hx,rfl⟩:=mem_map.mp hw
  obtain ⟨y,hy,rfl⟩:=mem_map.mp hu
  obtain ⟨s,hs⟩:=hA x hx y hy
  obtain ⟨i,hi⟩:=coarse_run_image (hk:=hk) hm s
  refine ⟨i,?_⟩
  intro j hj
  rw [←hi] at hj
  obtain ⟨v,hv,he⟩:=mem_image.mp hj
  exact ⟨⟨v,he⟩,hs v hv⟩

theorem coarse_family_max {k m r : ℕ} {hk:0<k} (hm:0<m)
    {A:Finset (Fin (m*k+r)→Bool)} (hA:CubeAgree k A)
    (hc:A.card=2^(m*k+r-k)) :
    CyclicMax k (coarseFamily hk A) := by
  classical
  refine ⟨coarse_family_agree hm hA,?_⟩
  rw [coarseFamily,card_map,hc,←pow_add,Nat.sub_add_cancel
      (by have:=coarse_mul_ge (k:=k) hm; omega : k≤m*k+r),
    ←Fintype.card_congr (coarseEquiv k m r hk),Fintype.card_pi_const]
  simp

end FSS1986
