module
public import FSSFaceFactorTwo
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

theorem face_factor_constant {q k : ℕ} {V : Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head : ∀i,V i)
    (hq:5≤q) (hk:2≤k) (hkl:k+2≤q) {F : Finset (Word V)} (hF:CyclicAgree k F)
    (s : Fin q) (L : Input V head→Fin q) (c : Input V head→Fin q→Bool)
    (hf : FaceSystem head k F L c) (hR : FaceRules k L c)
    (hL : ∀x,L x=s) : MiddleShape k F := by
  classical
  let b:=cyc s k
  let p:=prevIdx s
  let e:=cyc s (k-1)
  let P : Finset (Fin q):={s,b}
  let Q : Finset (Fin q):={e,p}
  have hse : s≠e := fun h=> (cyc_lt_ne s (a:=0) (by omega) (by omega : k-1<q))
    (by simpa [e] using h)
  have hsb : s≠b := fun h=> (cyc_lt_ne s (a:=0) (by omega) (by omega : k<q))
    (by simpa [b] using h)
  have hsp : s≠p := fun h=> (cyc_lt_ne s (a:=0) (by omega) (by omega : q-1<q))
    (by simpa [p,prevIdx] using h)
  have heb : e≠b := cyc_lt_ne s (a:=k-1) (b:=k) (by omega) (by omega)
  have hep : e≠p := cyc_lt_ne s (a:=k-1) (b:=q-1) (by omega) (by omega)
  have hbp : b≠p := cyc_lt_ne s (a:=k) (b:=q-1) (by omega) (by omega)
  have hApply : ∀x y i,SameOff x y i→∀j∈run s k,j≠i→c x j≠c y j→
      FlipAllowed s k i j := by
    intro x y i hxy j hj hji hflip
    apply (flip_allowed_iff s i j).mp
    have hh := hR.same x y i hxy ((hL x).trans (hL y).symm) j
      (by simpa [hL x] using hj) hji hflip
    simpa [hL x] using hh
  have hsRun : s∈run s k := run_self_mem _ (by omega)
  have heRun : e∈run s k := mem_run.mpr ⟨k-1,by omega,rfl⟩
  have hLeftDep : ∀x y : Input V head,x s=y s→x b=y b→c x s=c y s := by
    intro x y hx hy
    apply depends_only (fun u=>c u s) P
    · intro i hi u v huv
      have hnot : i≠s∧i≠b := by simpa [P] using hi
      by_contra hh
      rcases hApply u v i huv s hsRun hnot.1.symm hh with h|h
      · exact hnot.2 h.1
      · exact hse h.2
    · intro i hi
      rcases (by simpa [P] using hi : i=s∨i=b) with rfl|rfl
      · exact hx
      · exact hy
  have hRightDep : ∀x y : Input V head,x e=y e→x p=y p→c x e=c y e := by
    intro x y hx hy
    apply depends_only (fun u=>c u e) Q
    · intro i hi u v huv
      have hnot : i≠e∧i≠p := by simpa [Q] using hi
      by_contra hh
      rcases hApply u v i huv e heRun hnot.1.symm hh with h|h
      · exact hse h.2.symm
      · exact hnot.2 h.1
    · intro i hi
      rcases (by simpa [Q] using hi : i=e∨i=p) with rfl|rfl
      · exact hx
      · exact hy
  let crossR : Prop := ∃x y : Input V head,SameOff x y b ∧ c x s≠c y s
  let crossL : Prop := ∃x y : Input V head,SameOff x y p ∧ c x e≠c y e
  have hNotBoth : ¬(crossR∧crossL) := by
    rintro ⟨⟨x,y,hxy,hflip⟩,⟨u,v,huv,hflip'⟩⟩
    let z:=patch x u Q
    let w:=patch y v Q
    have hzs : z s=x s := by simp [z,patch,Q,hse,hsp]
    have hzb : z b=x b := by simp [z,patch,Q,heb.symm,hbp]
    have hws : w s=y s := by simp [w,patch,Q,hse,hsp]
    have hwb : w b=y b := by simp [w,patch,Q,heb.symm,hbp]
    have hze : z e=u e := by simp [z,patch,Q]
    have hzp : z p=u p := by simp [z,patch,Q]
    have hwe : w e=v e := by simp [w,patch,Q]
    have hwp : w p=v p := by simp [w,patch,Q]
    have hza := hLeftDep z x hzs hzb
    have hwa := hLeftDep w y hws hwb
    have hze' := hRightDep z u hze hzp
    have hwe' := hRightDep w v hwe hwp
    have haBad : c z s≠c w s := by simpa [hza,hwa] using hflip
    have heBad : c z e≠c w e := by simpa [hze',hwe'] using hflip'
    have hD : ∀j∉({p,b}:Finset (Fin q)),z j=w j := by
      intro j hj
      have hj' : j≠p∧j≠b := by simpa using hj
      by_cases hjQ : j∈Q
      · have hh:=huv j hj'.1
        simpa [z,w,patch,hjQ] using hh
      · have hh:=hxy j hj'.2
        simpa [z,w,patch,hjQ] using hh
    obtain ⟨t,ht⟩:=face_worst_run head hF L c hf z w {p,b} hD
    apply no_double_boundary_run hq hk hkl s
    refine ⟨t,ht.trans ?_⟩
    intro j hj
    rcases mem_union.mp hj with hj|hj
    · simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl <;> simp [p,b,e]
    · have hm:=mem_filter.mp hj
      have hjs : j∈run s k := by simpa [hL z] using (mem_inter.mp hm.1).1
      have hja : j≠s := fun h=>haBad (by simpa [h] using hm.2)
      have hje : j≠e := fun h=>heBad (by simpa [h] using hm.2)
      have hmem : j∈((run s k).erase s).erase e :=
        mem_erase.mpr ⟨hje,mem_erase.mpr ⟨hja,hjs⟩⟩
      exact mem_insert_of_mem (mem_insert_of_mem hmem)
  by_cases hcrossL : crossL
  · have hNoR : ¬crossR := fun hh=>hNotBoth ⟨hh,hcrossL⟩
    have hpNext : cyc p 1=s := cyc_next_prev s
    have hpK : cyc p k=e := by
      change cyc (prevIdx s) k=cyc s (k-1)
      rw [prevIdx,cyc_add,show q-1+k=q+(k-1) by omega,cyc_period]
    have hCore : ∀j∈coreRun p k,∀x y : Input V head,x j=y j→c x j=c y j := by
      intro j hj x y hxy
      have hjRun : j∈run s k := by
        rw [←hpNext,coreRun_right (by omega : 0<k) (by omega : k<q)]
        exact mem_insert_of_mem hj
      have hje : j≠e := by
        intro h
        have hh := (coreRun_endpoints_out (by omega : 0<k) (by omega : k<q) p).2.1
        exact hh (by simpa [hpK,h] using hj)
      apply depends_only (fun u=>c u j) {j}
      · intro i hi u v huv
        have hji : j≠i := by simpa [eq_comm] using hi
        by_contra hflip
        rcases hApply u v i huv j hjRun hji hflip with h|h
        · exact hNoR ⟨u,v,by simpa [b,h.1] using huv,by simpa [h.2] using hflip⟩
        · exact hje h.2
      · intro i hi
        have he : i=j:=mem_singleton.mp hi
        subst i
        exact hxy
    have hLabel : ∀x y : Input V head,x p=y p→x (cyc p k)=y (cyc p k)→L x=L y :=
      fun x y _ _=>(hL x).trans (hL y).symm
    have hBit : ∀x y : Input V head,x p=y p→x (cyc p k)=y (cyc p k)→
        selectedBit k p L c x=selectedBit k p L c y := by
      intro x y ha hb
      rw [hpK] at hb
      have h := hRightDep x y hb ha
      simpa [selectedBit,hL x,hL y,hsp,hpK] using h
    exact reconstruct_middle_from_deps head (by omega) (by omega)
      p L c hf (fun x=>Or.inr ((hL x).trans hpNext.symm)) hCore hLabel hBit
  · have hCore : ∀j∈coreRun s k,∀x y : Input V head,x j=y j→c x j=c y j := by
      intro j hj x y hxy
      have hjRun : j∈run s k := by rw [coreRun_left (by omega : 0<k)]; exact mem_insert_of_mem hj
      have hjs : j≠s := fun h=>
        (coreRun_endpoints_out (by omega : 0<k) (by omega : k<q) s).1
          (by simpa [h] using hj)
      apply depends_only (fun u=>c u j) {j}
      · intro i hi u v huv
        have hji : j≠i := by simpa [eq_comm] using hi
        by_contra hflip
        rcases hApply u v i huv j hjRun hji hflip with h|h
        · exact hjs h.2
        · exact hcrossL ⟨u,v,by simpa [p,h.1] using huv,by simpa [e,h.2] using hflip⟩
      · intro i hi
        have he : i=j:=mem_singleton.mp hi
        subst i
        exact hxy
    have hLabel : ∀x y : Input V head,x s=y s→x (cyc s k)=y (cyc s k)→L x=L y :=
      fun x y _ _=>(hL x).trans (hL y).symm
    have hBit : ∀x y : Input V head,x s=y s→x (cyc s k)=y (cyc s k)→
        selectedBit k s L c x=selectedBit k s L c y := by
      intro x y ha hb
      have h := hLeftDep x y ha hb
      simpa [selectedBit,hL x,hL y] using h
    exact reconstruct_middle_from_deps head (by omega) (by omega)
      s L c hf (fun x=>Or.inl (hL x)) hCore hLabel hBit

/-- Complete interval-face factorization; requires no prior extremal theorem. -/
theorem face_system_middle {q k : ℕ} {V : Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head : ∀i,V i)
    (hq:5≤q) (hk:2≤k) (hkl:k+2≤q) {F : Finset (Word V)} (hF:CyclicAgree k F)
    (L : Input V head→Fin q) (c : Input V head→Fin q→Bool)
    (hf : FaceSystem head k F L c) : MiddleShape k F := by
  classical
  have hR:=faces_rules head hk hkl hF L c hf
  obtain ⟨s,hs⟩:=label_pair_range hq hk hkl L hR.label (fun _ _=>false)
  by_cases h0 : ∃x,L x=s
  · by_cases h1 : ∃x,L x=cyc s 1
    · exact face_factor_two head hq hk hkl s L c hf hR hs h0 h1
    · exact face_factor_constant head hq hk hkl hF s L c hf hR
        (fun x=>(hs x).resolve_right (fun h=>h1 ⟨x,h⟩))
  · exact face_factor_constant head hq hk hkl hF (cyc s 1) L c hf hR
      (fun x=>(hs x).resolve_left (fun h=>h0 ⟨x,h⟩))

end FSS1986
