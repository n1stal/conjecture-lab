module
public import LowClassCount
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E]

def exchangeSupport (M:Matroid E)(B:Finset E)(e:E):Finset E :=
  B.filter (fun b=>e∉M.closure ((B.erase b:Set E)))

@[simp] lemma mem_exchangeSupport {M:Matroid E}{B:Finset E}{e b:E}:
    b∈exchangeSupport M B e↔b∈B ∧ e∉M.closure ((B.erase b:Set E)):=by simp [exchangeSupport]

lemma support_nonempty (M:Matroid E)(B:Finset E)(hB:M.IsBase (B:Set E))
    {e:E}(he:e∉B)(hN:M.IsNonloop e): (exchangeSupport M B e).Nonempty := by
  have hc:=hB.fundCircuit_isCircuit hN.mem_ground he
  have hmem:=M.mem_fundCircuit e (B:Set E)
  have hne: M.fundCircuit e (B:Set E) ≠ {e}:=by
    intro h
    rw [h,Matroid.singleton_isCircuit] at hc
    exact hN.not_isLoop hc
  have hnsub:¬ M.fundCircuit e (B:Set E) ⊆ {e}:=by
    intro hs
    exact hne (Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr hmem))
  obtain ⟨b,hb,hbe⟩:=Set.not_subset.mp hnsub
  have hbne:b≠e:=by simpa using hbe
  have hbB:b∈B:= (Set.mem_insert_iff.mp (M.fundCircuit_subset_insert e (B:Set E) hb)).resolve_left hbne
  have hind: M.Indep (insert e (B:Set E) \ {b}):=
    (hB.indep.mem_fundCircuit_iff (by rw [hB.closure_eq];exact hN.mem_ground) he).mp hb
  have hind':M.Indep (insert e ((B.erase b):Set E)):=by
    rw [coe_erase,Set.insert_sdiff_singleton_comm hbne.symm]
    exact hind
  have hnot:e∉((B.erase b):Set E):=fun hm=>he (mem_of_mem_erase hm)
  have hh: e∉M.closure ((B.erase b:Set E)):=by
    have hh := ((hB.indep.subset (Finset.coe_subset.mpr (erase_subset b B))).insert_indep_iff_of_notMem hnot).mp hind'
    exact hh.2
  exact ⟨b,mem_exchangeSupport.mpr ⟨hbB,hh⟩⟩

lemma same_class_closure_mem (M:Matroid E){e f:E}(he:e∈coreElements M)(hf:f∈coreElements M)
    (hclass:classOf M e=classOf M f)(X:Set E):
    e∈M.closure X ↔ f∈M.closure X:=by
  have hc: M.closure {e}=M.closure {f}:=(core_class_eq_iff he hf).mp hclass
  have h₁: ∀{u v:E},M.IsNonloop u→M.IsNonloop v→M.closure {u}=M.closure {v}→
      u∈M.closure X→v∈M.closure X:=by
    intro u v _hu hv h hU
    have hsub:({u}:Set E)⊆M.closure X:=Set.singleton_subset_iff.mpr hU
    have hi:=M.closure_subset_closure_of_subset_closure hsub
    have hv' : v∈M.closure {v}:=M.mem_closure_self v hv.mem_ground
    rw [←h] at hv'
    exact hi hv'
  exact ⟨h₁ (mem_coreElements.mp he).1 (mem_coreElements.mp hf).1 hc,
    h₁ (mem_coreElements.mp hf).1 (mem_coreElements.mp he).1 hc.symm⟩

lemma class_support_eq (M:Matroid E)(B:Finset E){e f:E}
    (he:e∈coreElements M)(hf:f∈coreElements M)(hc:classOf M e=classOf M f):
    exchangeSupport M B e=exchangeSupport M B f:=by
  ext b
  simp only [mem_exchangeSupport]
  rw [same_class_closure_mem M he hf hc]

lemma support_swap (M:Matroid E)(B:Finset E)(hB:M.IsBase (B:Set E))
    {e b:E}(he: M.IsNonloop e)(hb:b∈exchangeSupport M B e):
    M.IsBase (↑(insert e (B.erase b)):Set E):=by
  rw [coe_insert,coe_erase]
  obtain ⟨hbB,hbn⟩:=mem_exchangeSupport.mp hb
  exact hB.exchange_base_of_notMem_closure hbB (by simpa only [coe_erase] using hbn) he.mem_ground

lemma off_exchange (M:Matroid E)(B:Finset E)(hB:M.IsBase (B:Set E))
    {b:E}(hb:b∈basisCore M B):
    ∃ f:E,f∉B ∧ M.IsBase (↑(insert f (B.erase b)):Set E) := by
  have hbB := (mem_inter.mp hb).1
  have hbC := (mem_coreElements.mp (mem_inter.mp hb).2).2
  rw [Matroid.isColoop_iff_forall_mem_isBase] at hbC
  push Not at hbC
  obtain ⟨F,hF,hbF⟩:=hbC
  obtain ⟨f,⟨hfF,hfB⟩,h⟩:=hB.exchange_mem hF hbB hbF
  exact ⟨f,hfB,by simpa only [coe_insert,coe_erase] using h⟩

lemma exchange_iff_not_closure (M:Matroid E)(B:Finset E)(hB:M.IsBase (B:Set E))
    {e b:E}(he:e∉B)(hb:b∈B)(hE:e∈M.E):
    M.IsBase (↑(insert e (B.erase b)):Set E)↔e∉M.closure ((B.erase b):Set E) := by
  constructor
  · intro h
    have hne:e∈(↑(insert e (B.erase b)):Set E):=by simp
    have hn:=h.indep.notMem_closure_sdiff_of_mem hne
    have he' : (↑(insert e (B.erase b)):Set E)\{e}=(↑(B.erase b):Set E):=by
      ext x
      simp only [coe_insert,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
      have : x∈(↑(B.erase b):Set E)→x≠e:=by
        intro hx rfl
        exact he (mem_of_mem_erase hx)
      tauto
    rwa [he'] at hn
  · intro hn
    exact support_swap M B hB (Matroid.isNonloop_of_notMem_closure hn hE)
      (mem_exchangeSupport.mpr ⟨hb,hn⟩)


end
end GenusTutteStep
