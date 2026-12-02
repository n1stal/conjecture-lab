module
public import TDCycleBound
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V:Type*} [LinearOrder V]

def ContainsFourCycle (E:Finset (V×V)):Prop:=
  ∃f:Fin 4→V,Function.Injective f ∧ ∀i,Adj E (f i) (f (i+1))

theorem protected_from_four_cycle {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)
    (h:ContainsFourCycle E):Nonempty (ProtectedCycle S E) :=by
  classical
  obtain ⟨f,hf,hAdj⟩:=h
  let C:Finset V:=univ.image f
  let P:Finset (V×V):=univ.image (fun i:Fin 4=>edgeOf (f i) (f (i+1)))
  have hCsub:C⊆S:=by
    intro x hx
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact (adj_mem hG (hAdj i)).1
  have hPsub:P⊆E:=by
    intro e he
    obtain ⟨i,_,rfl⟩:=mem_image.mp he
    exact (adj_iff_edge hG _ _).1 (hAdj i)
  have hCmem(i:Fin 4):f i∈C:=mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hPvalid:GraphValid C P:=by
    intro e he
    obtain ⟨i,_,rfl⟩:=mem_image.mp he
    have he:edgeOf (f i) (f (i+1))∈E:=(adj_iff_edge hG _ _).1 (hAdj i)
    have hlt: (edgeOf (f i) (f (i+1))).1<(edgeOf (f i) (f (i+1))).2:=(hG _ he).2.2
    rcases (edgeOf_endpoints (u:=f i) (v:=f (i+1))) with hh|hh <;> rw[hh.1,hh.2] at hlt ⊢
    · exact ⟨hCmem i,hCmem (i+1),hlt⟩
    · exact ⟨hCmem (i+1),hCmem i,hlt⟩
  have hPAdj(i j:Fin 4):Adj P (f i) (f j)↔j=i+1∨i=j+1:=by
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
  have hPcard:P.card=4:=by
    unfold P
    rw[card_image_of_injOn]
    · simp
    · intro i hi j hj he
      rcases edgeOf_same he with hh|hh
      · exact hf hh.1
      · have h1:=hf hh.1
        have h2:=hf hh.2
        have hbad:∀i j:Fin 4,¬(i=j+1∧i+1=j):=by decide
        exact False.elim (hbad i j ⟨h1,h2⟩)
  have hCcard:C.card=4:=by unfold C;rw[card_image_of_injective _ hf];simp
  have hReach(i:Fin 4):Relation.ReflTransGen (Adj P) (f 0) (f i):=by
    have h01:Adj P (f 0) (f 1):=(hPAdj 0 1).2 (Or.inl (by decide))
    have h12:Adj P (f 1) (f 2):=(hPAdj 1 2).2 (Or.inl (by decide))
    have h23:Adj P (f 2) (f 3):=(hPAdj 2 3).2 (Or.inl (by decide))
    fin_cases i
    · exact .refl
    · exact .single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact ((Relation.ReflTransGen.single h01).tail h12).tail h23
  have hConn:Connected C P:=by
    intro u hu v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    obtain ⟨j,_,rfl⟩:=mem_image.mp hv
    exact (reach_symm (hReach i)).trans (hReach j)
  have hprev:∀i j:Fin 4,i=j+1↔j=i+3:=by decide
  have hNbr(i:Fin 4):nbr C P (f i)={f (i+1),f (i+3)}:=by
    ext x
    rw[nbr_mem hPvalid]
    constructor
    · intro ha
      obtain ⟨j,_,rfl⟩:=mem_image.mp (adj_mem hPvalid ha).2.1
      have hh: j=i+1∨i=j+1:=(hPAdj i j).1 ha
      rcases hh with rfl|hh
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton.mpr (congrArg f ((hprev i j).1 hh)))
    · intro hx
      rcases mem_insert.mp hx with rfl|hx
      · exact (hPAdj _ _).2 (Or.inl rfl)
      · have he:=mem_singleton.mp hx
        rw[he]
        exact (hPAdj _ _).2 (Or.inr ((hprev _ _).2 rfl))
  have hdegree(i:Fin 4):deg C P (f i)=2:=by
    unfold deg
    rw[hNbr,card_insert_of_notMem]
    · simp
    · intro he
      have hh:=hf (mem_singleton.mp he)
      have hbad:∀i:Fin 4,i+1≠i+3:=by decide
      exact hbad i hh
  let c:V→Bool:=fun x=>if x=f 0∨x=f 1 then false else true
  have hcol(i:Fin 4):c (f (i+1))≠c (f (i+3)):=by
    have hEq(a b:Fin 4):f a=f b↔a=b:=⟨fun h=>hf h,congrArg f⟩
    unfold c
    simp only[hEq]
    fin_cases i <;> decide
  refine ⟨⟨C,P,c,⟨f 0,hCmem 0⟩,hCsub,hPsub,hPvalid,hConn,by omega,?_,?_⟩⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact hdegree i
  · intro v hv
    obtain ⟨i,_,rfl⟩:=mem_image.mp hv
    exact ⟨f (i+1),hCmem _,f (i+3),hCmem _,(hPAdj _ _).2 (Or.inl rfl),
      (hPAdj _ _).2 (Or.inr ((hprev _ _).2 rfl)),hcol i⟩

noncomputable def cycleCorrection (E:Finset (V×V)):ℕ:=by
  classical
  exact if ContainsFourCycle E then 0 else 1

theorem graffiti298_finite (S:Finset V)(E:Finset (V×V))(hG:GraphValid S E)(hc:Connected S E)
    (hn:3≤S.card):
    totalDominationNumber S E≤annihilationNumber S E+cycleCorrection E:=by
  unfold cycleCorrection
  classical
  by_cases h:ContainsFourCycle E
  · rw[ite_eq_left h,add_zero]
    obtain ⟨Q⟩:=protected_from_four_cycle hG h
    exact protected_cycle_dom_ann hG hc Q hn
  · rw[ite_eq_right h]
    exact total_domination_annihilation_from_vizing bounded_vizing S E hG hc (by omega)

universe v u

def fourNext (i:Fin 4):Fin 4 := ⟨(i.val+1)%4,Nat.mod_lt _ (Nat.zero_lt_succ 3)⟩

noncomputable def simpleHasFourCycle {V:Type v}(G:SimpleGraph V):Prop:=
  ∃f:Fin 4→V,Function.Injective f∧∀i,G.Adj (f i) (f (fourNext i))

noncomputable def simpleC4FreeCharacteristic {V:Type v}(G:SimpleGraph V):ℕ:=by
  classical
  exact if simpleHasFourCycle G then 0 else 1

theorem graffiti298_simple {V:Type u} [hF:Fintype V] [hL:LinearOrder V] (G:SimpleGraph V)
    [hAdj:DecidableRel G.Adj](hc:G.Connected)(hn:3≤Fintype.card V):
    simpleTD G≤simpleAnn G+simpleC4FreeCharacteristic G:=by
  classical
  have hEq:ContainsFourCycle (orderedEdgeSet G)↔simpleHasFourCycle G:=by
    unfold ContainsFourCycle simpleHasFourCycle
    have hnext (i:Fin 4):fourNext i=i+1 := by fin_cases i <;> decide
    simp only[ordered_adj,hnext]
  rw[←simple_td_eq G,←simple_ann_eq G]
  have h:=graffiti298_finite (univ:Finset V) (orderedEdgeSet G) (ordered_graphValid G) (ordered_connected G hc) (by simpa using hn)
  unfold cycleCorrection at h
  unfold simpleC4FreeCharacteristic
  simpa only[hEq] using h

#print axioms graffiti298_simple
end TotalAnnihilation
