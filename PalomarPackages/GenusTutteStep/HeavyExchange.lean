module
public import HeavyClassCore
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E]

theorem double_exchange (M:Matroid E)(B:Finset E)(hB:M.IsBase (B:Set E))
    {a b e f:E}(ha:a∈exchangeSupport M B e)(hb:b∈B)
    (hbnot:b∉exchangeSupport M B e)(he:e∉B)(hEn:M.IsNonloop e)
    (hf:f∉B)(hF:M.IsBase (↑(insert f (B.erase b)):Set E)):
    M.IsBase (↑(insert f (insert e ((B.erase b).erase a))):Set E):=by
  have hab:a≠b:=fun h=>hbnot (h ▸ ha)
  have haB: a∈B:=(mem_exchangeSupport.mp ha).1
  have hnot:e∉M.closure ((B.erase a:Set E)):=(mem_exchangeSupport.mp ha).2
  have hmem:e∈M.closure ((B.erase b:Set E)):=by
    by_contra hn
    exact hbnot (mem_exchangeSupport.mpr ⟨hb,hn⟩)
  let X:Finset E:=(B.erase b).erase a
  have hXa:X⊆B.erase a:=by
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_of_mem_erase (mem_of_mem_erase hx)⟩
  have hXB:X⊆B:=(hXa.trans (erase_subset a B))
  have hI:M.Indep (X:Set E):=hB.indep.subset (Finset.coe_subset.mpr hXB)
  have hen:e∉M.closure (X:Set E):=fun h=>hnot (M.closure_subset_closure (Finset.coe_subset.mpr hXa) h)
  have henX:e∉(X:Set E):=fun hx=>he (hXB hx)
  have heI:M.Indep (insert e (X:Set E)):=
    (hI.insert_indep_iff_of_notMem henX).mpr ⟨hEn.mem_ground,hen⟩
  have haX:insert a (X:Set E)=(B.erase b:Set E):=by
    have ham:a∈B.erase b:=mem_erase.mpr ⟨hab,haB⟩
    rw [show insert a (X:Set E)=(↑(insert a X):Set E) by rw [coe_insert],
      show insert a X=B.erase b from insert_erase ham]
  have hclose:M.closure (insert e (X:Set E))=M.closure ((B.erase b):Set E):=by
    have hh : e∈M.closure (insert a (X:Set E)) \ M.closure (X:Set E):=⟨by rwa [haX],hen⟩
    rw [←haX]
    exact closure_insert_congr hh
  have hfn:f∉M.closure ((B.erase b):Set E):=
    (exchange_iff_not_closure M B hB hf hb (hF.indep.isNonloop_of_mem (by simp)).mem_ground).mp hF
  have hfn':f∉M.closure (insert e (X:Set E)):=hclose ▸ hfn
  have hfGround:f∈M.E:=hF.subset_ground (by simp)
  have hfI:f∉insert e (X:Set E):=fun h=>hfn' (M.mem_closure_of_mem' h hfGround)
  have hfin:M.Indep (insert f (insert e (X:Set E))):=
    (heI.insert_indep_iff_of_notMem hfI).mpr ⟨hfGround,hfn'⟩
  rw [coe_insert,coe_insert,←show ((B.erase b).erase a:Set E)=(X:Set E) from rfl]
  apply Matroid.isBase_iff_indep_closure_eq.mpr
  refine ⟨hfin,?_⟩
  rw [←coe_insert,←coe_insert] at hfin
  change M.closure (insert f (insert e (X:Set E)))=M.E
  rw [closure_insert_congr_right (e:=f) hclose]
  simpa only [coe_insert] using hF.closure_eq

#print axioms double_exchange
end
end GenusTutteStep
