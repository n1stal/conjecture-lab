module
public import FSSFaceGeometry
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

/-- Actual selected endpoint's preferred bit when all labels are in s,s+1. -/
noncomputable def selectedBit {q : ℕ} {Q : Fin q→Type*} (k : ℕ) (s : Fin q)
    (L : (∀i,Q i)→Fin q) (c : (∀i,Q i)→Fin q→Bool) (x : ∀i,Q i) : Bool :=
  if L x=s then c x s else c x (cyc s k)

theorem reconstruct_middle_from_deps {q k : ℕ} {V : Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head : ∀i,V i)
    (hk:0<k) (hkl:k<q) {F : Finset (Word V)} (s : Fin q)
    (L : Input V head→Fin q) (c : Input V head→Fin q→Bool)
    (hf : FaceSystem head k F L c)
    (hL : ∀x,L x=s∨L x=cyc s 1)
    (hCore : ∀j∈coreRun s k,∀x y,x j=y j→c x j=c y j)
    (hLabel : ∀x y,x s=y s→x (cyc s k)=y (cyc s k)→L x=L y)
    (hBit : ∀x y,x s=y s→x (cyc s k)=y (cyc s k)→
      selectedBit k s L c x=selectedBit k s L c y) :
    MiddleShape k F := by
  classical
  obtain ⟨ha,hb,hab⟩:=coreRun_endpoints_out hk hkl s
  let pick : Input V head→Bool := fun x=>decide (L x=s)
  have hPick : ∀x y : Input V head,x s=y s→x (cyc s k)=y (cyc s k)→pick x=pick y := by
    intro x y hx hy
    simp [pick,hLabel x y hx hy]
  have hForm : ∀x z,z∈slice head F x ↔
      (∀j∈coreRun s k,z j=c x j) ∧
      z (if pick x then s else cyc s k)= selectedBit k s L c x := by
    intro x z
    rw [hf x z]
    rcases hL x with hh|hh
    · rw [hh,coreRun_left hk s]
      simp [pick,selectedBit,hh] <;> tauto
    · have he : L x≠s := fun h=>
        (cyc_lt_ne s (a:=0) (b:=1) (by omega) (by omega)) (by simpa [hh] using h.symm)
      rw [hh,coreRun_right hk hkl s]
      simp [pick,selectedBit,he] <;> tauto
  obtain ⟨H,G,hH,hG,hMem⟩:=reconstruct_factor head F (coreRun s k) hab ha hb
    c pick (selectedBit k s L c) hCore hPick hBit hForm
  exact ⟨s,H,G,hH,hG,hMem⟩

private theorem label_depends_end_pair {q k : ℕ} {Q : Fin q→Type*}
    (hq:5≤q) (L : (∀i,Q i)→Fin q) (hR:LabelRule k L)
    (s : Fin q) (hL:∀x,L x=s∨L x=cyc s 1) :
    ∀i, i≠s → i≠cyc s k → ∀x y,SameOff x y i→L x=L y := by
  intro i hia hib x y hxy
  rcases hL x with hx|hx <;> rcases hL y with hy|hy
  · exact hx.trans hy.symm
  · rcases hR x y i hxy with h|h|h
    · have he : cyc s 1=cyc s 0 := by simpa [hx,hy] using h
      exact (cyc_lt_ne s (a:=0) (by omega) (by omega : 1<q) he.symm).elim
    · rcases h.2 with hi|hi
      · exact (hia (hi.trans hx)).elim
      · exact (hib (by simpa [hx] using hi)).elim
    · have he : cyc s 0=cyc s 2 := by simpa [hx,hy,cyc_add] using h.1
      exact (cyc_lt_ne s (a:=0) (by omega) (by omega : 2<q) he).elim
  · rcases hR x y i hxy with h|h|h
    · have he : cyc s 0=cyc s 1 := by simpa [hx,hy] using h
      exact (cyc_lt_ne s (a:=0) (by omega) (by omega : 1<q) he).elim
    · have he : cyc s 0=cyc s 2 := by simpa [hx,hy,cyc_add] using h.1
      exact (cyc_lt_ne s (a:=0) (by omega) (by omega : 2<q) he).elim
    · rcases h.2 with hi|hi
      · exact (hia (hi.trans hy)).elim
      · exact (hib (by simpa [hy] using hi)).elim
  · exact hx.trans hy.symm

theorem face_factor_two {q k : ℕ} {V : Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head : ∀i,V i)
    (hq:5≤q) (hk:2≤k) (hkl:k+2≤q) {F : Finset (Word V)}
    (s : Fin q) (L : Input V head→Fin q) (c : Input V head→Fin q→Bool)
    (hf : FaceSystem head k F L c) (hR : FaceRules k L c)
    (hL : ∀x,L x=s∨L x=cyc s 1)
    (h0 : ∃x,L x=s) (h1:∃x,L x=cyc s 1) :
    MiddleShape k F := by
  classical
  let E : Finset (Fin q):={s,cyc s k}
  let T:=coreRun s k
  obtain ⟨haT,hbT,hab⟩:=coreRun_endpoints_out (by omega : 0<k) (by omega : k<q) s
  have hCore_in : ∀x j,j∈T→j∈run (L x) k := by
    intro x j hj
    rcases hL x with h|h
    · rw [h,coreRun_left (by omega : 0<k)]
      exact mem_insert_of_mem hj
    · rw [h,coreRun_right (by omega : 0<k) (by omega : k<q)]
      exact mem_insert_of_mem hj
  have hLabelLocal : ∀ i∉E,∀x y,SameOff x y i→L x=L y := by
    intro i hi x y hxy
    have hi' : i≠s∧i≠cyc s k := by simpa [E] using hi
    exact label_depends_end_pair hq L hR.label s hL i hi'.1 hi'.2 x y hxy
  have hLabel : ∀x y : Input V head,x s=y s→x (cyc s k)=y (cyc s k)→L x=L y := by
    intro x y ha hb
    apply depends_only L E hLabelLocal
    intro i hi
    simp [E] at hi
    rcases hi with rfl|rfl
    · exact ha
    · exact hb
  have hCoreEnds : ∀j∈T,∀i∈E,∀x y,SameOff x y i→c x j=c y j := by
    intro j hj i hi x y hxy
    have hi' : i=s∨i=cyc s k := by simpa [E] using hi
    have hji : j≠i := by
      intro he
      rcases hi' with hi'|hi'
      · exact haT (by simpa [he,hi'] using hj)
      · exact hbT (by simpa [he,hi'] using hj)
    by_cases he : L x=L y
    · by_contra hflip
      have hA := (flip_allowed_iff (L x) i j).mp
        (hR.same x y i hxy he j (hCore_in x j hj) hji hflip)
      have hh : FlipAllowed s k i j∨FlipAllowed (cyc s 1) k i j := by
        rcases hL x with h|h
        · exact Or.inl (by simpa [h] using hA)
        · exact Or.inr (by simpa [h] using hA)
      exact flip_core_endpoint_impossible hq hk hkl s i j hi' hj hh
    · exact hR.common x y i hxy he j (mem_inter.mpr
        ⟨hCore_in x j hj,hCore_in y j hj⟩)
  have hCorePatch : ∀j∈T,∀x z : Input V head,c (patch x z E) j=c x j := by
    intro j hj x z
    apply patch_preserves (fun u=>c u j=c x j) x z E rfl
    intro i hi u v huv hu
    rw [←hCoreEnds j hj i hi u v huv,hu]
  have hCore : ∀j∈T,∀x y : Input V head,x j=y j→c x j=c y j := by
    intro j hj x y hjxy
    apply depends_only (fun u=>c u j) {j}
    · intro i hi u v huv
      have hji : j≠i := by simpa [eq_comm] using hi
      by_cases hiE : i∈E
      · exact hCoreEnds j hj i hiE u v huv
      by_contra hflip
      have hSame := hLabelLocal i hiE u v huv
      have hA := (flip_allowed_iff (L u) i j).mp
        (hR.same u v i huv hSame j (hCore_in u j hj) hji hflip)
      rcases hL u with hu|hu
      · obtain ⟨z,hz⟩:=h1
        let u':=patch u z E
        let v':=patch v z E
        have hau : u' s=z s := by simp [u',patch,E]
        have hbu : u' (cyc s k)=z (cyc s k) := by simp [u',patch,E]
        have hav : v' s=z s := by simp [v',patch,E]
        have hbv : v' (cyc s k)=z (cyc s k) := by simp [v',patch,E]
        have hlu : L u'=cyc s 1 := (hLabel u' z hau hbu).trans hz
        have hlv : L v'=cyc s 1 := (hLabel v' z hav hbv).trans hz
        have hflip' : c u' j≠c v' j := by simpa [u',v',hCorePatch j hj] using hflip
        have hB := (flip_allowed_iff (L u') i j).mp
          (hR.same u' v' i (patch_sameOff huv z E) (hlu.trans hlv.symm)
            j (hCore_in u' j hj) hji hflip')
        exact flip_under_both_impossible hq hk hkl s i j
          (by simpa [hu] using hA) (by simpa [hlu] using hB)
      · obtain ⟨z,hz⟩:=h0
        let u':=patch u z E
        let v':=patch v z E
        have hau : u' s=z s := by simp [u',patch,E]
        have hbu : u' (cyc s k)=z (cyc s k) := by simp [u',patch,E]
        have hav : v' s=z s := by simp [v',patch,E]
        have hbv : v' (cyc s k)=z (cyc s k) := by simp [v',patch,E]
        have hlu : L u'=s := (hLabel u' z hau hbu).trans hz
        have hlv : L v'=s := (hLabel v' z hav hbv).trans hz
        have hflip' : c u' j≠c v' j := by simpa [u',v',hCorePatch j hj] using hflip
        have hB := (flip_allowed_iff (L u') i j).mp
          (hR.same u' v' i (patch_sameOff huv z E) (hlu.trans hlv.symm)
            j (hCore_in u' j hj) hji hflip')
        exact flip_under_both_impossible hq hk hkl s i j
          (by simpa [hlu] using hB) (by simpa [hu] using hA)
    · intro i hi
      have he : i=j:=mem_singleton.mp hi
      subst i
      exact hjxy
  have hBitLocal : ∀i∉E,∀x y : Input V head,SameOff x y i →
      selectedBit k s L c x=selectedBit k s L c y := by
    intro i hi x y hxy
    have hi' : i≠s∧i≠cyc s k := by simpa [E] using hi
    have he := hLabelLocal i hi x y hxy
    rcases hL x with hx|hx
    · have hy : L y=s:=he.symm.trans hx
      simp [selectedBit,hx,hy]
      by_contra hflip
      have hj : s∈run (L x) k := by rw [hx]; exact run_self_mem _ (by omega)
      have hA := (flip_allowed_iff (L x) i s).mp
        (hR.same x y i hxy he s hj hi'.1.symm hflip)
      rw [hx] at hA
      rcases hA with hA|hA
      · exact hi'.2 hA.1
      · have hh : cyc s 0=cyc s (k-1) := by simpa using hA.2
        exact (cyc_lt_ne s (a:=0) (by omega) (by omega : k-1<q)) hh
    · have hy : L y=cyc s 1:=he.symm.trans hx
      have hxs : L x≠s := fun h=>
        (cyc_lt_ne s (a:=0) (by omega) (by omega : 1<q))
        (by simpa [hx] using h.symm)
      have hys : L y≠s := by simpa [he] using hxs
      simp [selectedBit,hxs,hys]
      by_contra hflip
      have hj : cyc s k∈run (L x) k := by
        rw [hx,coreRun_right (by omega : 0<k) (by omega : k<q)]
        exact mem_insert_self _ _
      have hA := (flip_allowed_iff (L x) i (cyc s k)).mp
        (hR.same x y i hxy he _ hj hi'.2.symm hflip)
      rw [hx] at hA
      rcases hA with hA|hA
      · exact (cyc_lt_ne s (a:=1) (by omega) (by omega : k<q)) hA.2.symm
      · have hp : prevIdx (cyc s 1)=s := cyc_prev_next s
        exact hi'.1 (hA.1.trans hp)
  have hBit : ∀x y : Input V head,x s=y s→x (cyc s k)=y (cyc s k)→
      selectedBit k s L c x=selectedBit k s L c y := by
    intro x y ha hb
    apply depends_only (selectedBit k s L c) E hBitLocal
    intro i hi
    simp [E] at hi
    rcases hi with rfl|rfl
    · exact ha
    · exact hb
  exact reconstruct_middle_from_deps head (by omega) (by omega)
    s L c hf hL hCore hLabel hBit

end FSS1986
