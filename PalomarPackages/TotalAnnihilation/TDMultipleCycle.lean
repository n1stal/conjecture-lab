module
public import TDFourCycle

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V:Type*} [LinearOrder V]

def cycNext {n:ℕ}(i:Fin n):Fin n:=⟨(i.val+1)%n,Nat.mod_lt _ (by have:=i.isLt;omega)⟩
def cycPrev {n:ℕ}(i:Fin n):Fin n:=⟨(i.val+n-1)%n,Nat.mod_lt _ (by have:=i.isLt;omega)⟩

theorem cycNext_val {n:ℕ}(i:Fin n):(cycNext i).val=if i.val+1=n then 0 else i.val+1:=by
  unfold cycNext
  simp only
  by_cases h:i.val+1=n
  · simp[h]
  · have hh:i.val+1<n:=by have:=i.isLt;omega
    rw[ite_eq_right h,Nat.mod_eq_of_lt hh]

theorem cycPrev_val {n:ℕ}(i:Fin n):(cycPrev i).val=if i.val=0 then n-1 else i.val-1:=by
  unfold cycPrev
  simp only
  have hN:0<n:=by have:=i.isLt;omega
  by_cases h:i.val=0
  · rw[h,zero_add,ite_eq_left rfl,Nat.mod_eq_of_lt (by omega)]
  · rw[ite_eq_right h]
    have hEq:i.val+n-1=n+(i.val-1):=by omega
    rw[hEq,Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by have:=i.isLt;omega)

theorem cyc_prev_next {n:ℕ}(i:Fin n):cycPrev (cycNext i)=i:=by
  apply Fin.ext
  simp_rw[cycPrev_val,cycNext_val]
  have hi:=i.isLt
  split_ifs <;> first | contradiction | omega

theorem cyc_next_prev {n:ℕ}(i:Fin n):cycNext (cycPrev i)=i:=by
  apply Fin.ext
  simp_rw[cycNext_val,cycPrev_val]
  have hi:=i.isLt
  split_ifs <;> omega

theorem cyc_next_ne_prev {n:ℕ}(hn:3≤n)(i:Fin n):cycNext i≠cycPrev i:=by
  intro he
  have hh:=congrArg Fin.val he
  simp_rw[cycNext_val,cycPrev_val] at hh
  have hi:=i.isLt
  split_ifs at hh <;> omega

theorem cyc_color_gap {n:ℕ}(hn:4≤n)(h4:4∣n)(i:Fin n):
    depthColor false (cycNext i).val≠depthColor false (cycPrev i).val:=by
  have hp:=i.isLt
  simp_rw[cycNext_val,cycPrev_val]
  unfold depthColor
  simp only[Bool.false_eq_true,ite_false,add_zero,ne_eq,decide_eq_decide]
  obtain ⟨k,hk⟩:=h4
  split_ifs <;> omega

def ContainsFourMultipleCycle (E:Finset (V×V)):Prop:=
  ∃n:ℕ,4≤n∧4∣n∧∃f:Fin n→V,Function.Injective f∧∀i,Adj E (f i) (f (cycNext i))

theorem protected_from_multiple_cycle {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)
    (h:ContainsFourMultipleCycle E):Nonempty (ProtectedCycle S E) :=by
  classical
  obtain ⟨n,hn,h4,f,hf,hAdj⟩:=h
  let C:Finset V:=univ.image f
  let P:Finset (V×V):=univ.image (fun i:Fin n=>edgeOf (f i) (f (cycNext i)))
  have hCsub:C⊆S:=by
    intro x hx
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact (adj_mem hG (hAdj i)).1
  have hPsub:P⊆E:=by
    intro e he
    obtain ⟨i,_,rfl⟩:=mem_image.mp he
    exact (adj_iff_edge hG _ _).1 (hAdj i)
  have hCmem(i:Fin n):f i∈C:=mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hPvalid:GraphValid C P:=by
    intro e he
    obtain ⟨i,_,rfl⟩:=mem_image.mp he
    have he:edgeOf (f i) (f (cycNext i))∈E:=(adj_iff_edge hG _ _).1 (hAdj i)
    have hlt: (edgeOf (f i) (f (cycNext i))).1<(edgeOf (f i) (f (cycNext i))).2:=(hG _ he).2.2
    rcases (edgeOf_endpoints (u:=f i) (v:=f (cycNext i))) with hh|hh <;> rw[hh.1,hh.2] at hlt ⊢
    · exact ⟨hCmem i,hCmem _,hlt⟩
    · exact ⟨hCmem _,hCmem i,hlt⟩
  have hPAdj(i j:Fin n):Adj P (f i) (f j)↔j=cycNext i∨i=cycNext j:=by
    rw[adj_iff_edge hPvalid]
    constructor
    · intro he
      obtain ⟨k,_,hk⟩:=mem_image.mp he
      rcases edgeOf_same hk with hh|hh
      · have hki:=hf hh.1
        have hj:=hf hh.2
        exact Or.inl (by rw[←hki,←hj])
      · have hkj:=hf hh.1
        have hi:=hf hh.2
        exact Or.inr (by rw[←hkj,←hi])
    · rintro (rfl|rfl)
      · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨j,mem_univ _,edgeOf_symm _ _⟩
  have hPcard:P.card=n:=by
    unfold P
    rw[card_image_of_injOn]
    · simp
    · intro i hi j hj he
      rcases edgeOf_same he with hh|hh
      · exact hf hh.1
      · have h1:=hf hh.1
        have h2:=hf hh.2
        have h3:cycPrev i=j:=by rw[h1,cyc_prev_next]
        exact False.elim (cyc_next_ne_prev (by omega) i (h2.trans h3.symm))
  have hCcard:C.card=n:=by unfold C;rw[card_image_of_injective _ hf];simp
  let z:Fin n:=⟨0,by omega⟩
  have hReach(i:Fin n):Relation.ReflTransGen (Adj P) (f z) (f i):=by
    have H:∀k:ℕ,∀i:Fin n,i.val=k→Relation.ReflTransGen (Adj P) (f z) (f i):=by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro i hi
        by_cases hk:k=0
        · have hEq:i=z:=Fin.ext (hi.trans hk)
          rw[hEq]
        · have hlt:k<n:=hi ▸ i.isLt
          let j:Fin n:=⟨k-1,by omega⟩
          have hj:cycNext j=i:=by
            apply Fin.ext
            rw[cycNext_val]
            have he:j.val+1=k:=by change k-1+1=k;omega
            rw[he,ite_eq_right (by omega),hi]
          have hpath:=ih (k-1) (by omega) j rfl
          exact hpath.tail ((hPAdj j i).2 (Or.inl hj.symm))
    exact H _ i rfl
  have hConn:Connected C P:=by
    intro u hu v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    obtain ⟨j,_,rfl⟩:=mem_image.mp hv
    exact (reach_symm (hReach i)).trans (hReach j)
  have hprev(i j:Fin n):i=cycNext j↔j=cycPrev i:=by
    constructor
    · intro he;rw[he,cyc_prev_next]
    · intro he;rw[he,cyc_next_prev]
  have hNbr(i:Fin n):nbr C P (f i)={f (cycNext i),f (cycPrev i)}:=by
    ext x
    rw[nbr_mem hPvalid]
    constructor
    · intro ha
      obtain ⟨j,_,rfl⟩:=mem_image.mp (adj_mem hPvalid ha).2.1
      have hh: j=cycNext i∨i=cycNext j:=(hPAdj i j).1 ha
      rcases hh with rfl|hh
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton.mpr (congrArg f ((hprev i j).1 hh)))
    · intro hx
      rcases mem_insert.mp hx with rfl|hx
      · exact (hPAdj _ _).2 (Or.inl rfl)
      · have he:=mem_singleton.mp hx
        rw[he]
        exact (hPAdj _ _).2 (Or.inr ((hprev _ _).2 rfl))
  have hdegree(i:Fin n):deg C P (f i)=2:=by
    unfold deg
    rw[hNbr,card_insert_of_notMem]
    · simp
    · intro he
      exact cyc_next_ne_prev (by omega) i (hf (mem_singleton.mp he))
  let c:V→Bool:=fun x=>if hh:∃i,f i=x then depthColor false (Classical.choose hh).val else false
  have hc(i:Fin n):c (f i)=depthColor false i.val:=by
    unfold c
    split_ifs with hh
    · have he:Classical.choose hh=i:=hf (Classical.choose_spec hh)
      rw[he]
    · exact False.elim (hh ⟨i,rfl⟩)
  have hcol(i:Fin n):c (f (cycNext i))≠c (f (cycPrev i)):=by
    rw[hc,hc]
    exact cyc_color_gap hn h4 i
  refine ⟨⟨C,P,c,⟨f z,hCmem z⟩,hCsub,hPsub,hPvalid,hConn,by omega,?_,?_⟩⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact hdegree i
  · intro v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact ⟨f (cycNext i),hCmem _,f (cycPrev i),hCmem _,(hPAdj _ _).2 (Or.inl rfl),
      (hPAdj _ _).2 (Or.inr ((hprev _ _).2 rfl)),hcol i⟩

theorem multiple_cycle_bound {S:Finset V}{E:Finset (V×V)}
    (hG:GraphValid S E)(hc:Connected S E)(hn:3≤S.card)(h:ContainsFourMultipleCycle E):
    totalDominationNumber S E≤annihilationNumber S E:=by
  obtain ⟨Q⟩:=protected_from_multiple_cycle hG h
  exact protected_cycle_dom_ann hG hc Q hn

noncomputable def simpleHasFourMultipleCycle {V:Type*}(G:SimpleGraph V):Prop:=
  ∃n:ℕ,4≤n∧4∣n∧∃f:Fin n→V,Function.Injective f∧∀i,G.Adj (f i) (f (cycNext i))

theorem simple_multiple_cycle_bound {V:Type*} [hF:Fintype V] [hL:LinearOrder V](G:SimpleGraph V)
    [hAdj:DecidableRel G.Adj](hc:G.Connected)(hn:3≤Fintype.card V)(h: simpleHasFourMultipleCycle G):
    simpleTD G≤simpleAnn G:=by
  rw[←simple_td_eq G,←simple_ann_eq G]
  apply multiple_cycle_bound (ordered_graphValid G) (ordered_connected G hc) (by simpa using hn)
  unfold simpleHasFourMultipleCycle at h
  unfold ContainsFourMultipleCycle
  simpa only[ordered_adj] using h

#print axioms simple_multiple_cycle_bound
end TotalAnnihilation
