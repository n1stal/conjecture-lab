module
public import FSSSingletonFinal
public import FSSFactorCount
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

theorem middle_cyclic_max {q k : ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)]
    (hk:0<k) (hkl:k<q) {F:Finset (Word V)} (hF:MiddleShape k F) :
    CyclicMax k F := by
  classical
  obtain ⟨s,H,G,hH,hG,hMem⟩:=hF
  let T:=coreRun s k
  have hT:T.card=k-1:=run_card _ (by omega)
  obtain ⟨haT,hbT,hab⟩:=coreRun_endpoints_out hk hkl s
  refine ⟨?_,?_⟩
  · intro w hw u hu
    have hw' := (hMem w).mp hw
    have hu' := (hMem u).mp hu
    have hCore : ∀i∈T,blockAgree w u i := by
      intro i hi
      obtain ⟨v,_,hv⟩:=selector_some_essential_agreement (hH i hi)
        (hw'.1 i hi) (hu'.1 i hi)
      exact ⟨v,hv⟩
    obtain ⟨v,_,hv⟩:=selector_some_essential_agreement hG hw'.2 hu'.2
    cases v with
    | inl v=>
      refine ⟨s,?_⟩
      intro i hi
      rw [coreRun_left hk] at hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨v,hv⟩
      · exact hCore i hi
    | inr v=>
      refine ⟨cyc s 1,?_⟩
      intro i hi
      rw [coreRun_right hk hkl s] at hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨v,hv⟩
      · exact hCore i hi
  · have hc:=pair_core_count T hab haT hbT H G hH hG F hMem
    simpa [hT,show k-1+1=k by omega] using hc

theorem cyclic_max_iff_middle {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hq:5≤q) (hk:2≤k) (hkl:k+2≤q) {F:Finset (Word V)} :
    CyclicMax k F↔MiddleShape k F :=
  ⟨middle_of_cyclic_max head hq hk hkl,middle_cyclic_max (by omega) (by omega)⟩

end FSS1986
