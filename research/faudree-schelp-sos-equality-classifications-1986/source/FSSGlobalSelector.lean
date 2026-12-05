module
public import FSSFactorCount
public import FSSIntervals
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

def GlobalSelectorShape {q:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (F:Finset (Word V)) : Prop :=
  ComplementSelector (F.map (flattenWord (V:=V)).toEmbedding)

theorem cyclic_one_noncomp {q:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (F:Finset (Word V)) :
    CyclicAgree 1 F ↔ ∀w∈F.map (flattenWord (V:=V)).toEmbedding,
      compWord w∉F.map (flattenWord (V:=V)).toEmbedding := by
  classical
  constructor
  · intro hF w hw hcw
    obtain ⟨u,hu,he⟩:=mem_map.mp hw
    obtain ⟨v,hv,he'⟩:=mem_map.mp hcw
    obtain ⟨s,hs⟩:=hF u hu v hv
    obtain ⟨j,hj⟩:=hs s (run_self_mem _ (by omega))
    have h1: u s j=w ⟨s,j⟩:=congrFun he ⟨s,j⟩
    have h2: v s j=compWord w ⟨s,j⟩:=congrFun he' ⟨s,j⟩
    rw [h1,h2] at hj
    cases w ⟨s,j⟩ <;> simp_all [compWord]
  · intro hF u hu v hv
    have hu':flattenWord (V:=V) u∈F.map (flattenWord (V:=V)).toEmbedding :=
      mem_map.mpr ⟨u,hu,rfl⟩
    have hv':flattenWord (V:=V) v∈F.map (flattenWord (V:=V)).toEmbedding :=
      mem_map.mpr ⟨v,hv,rfl⟩
    have hne : flattenWord (V:=V) v≠compWord (flattenWord (V:=V) u) :=
      fun he=>hF _ hu' (by simpa [he] using hv')
    obtain ⟨p,hp⟩:=Function.ne_iff.mp hne
    refine ⟨p.1,?_⟩
    intro i hi
    obtain ⟨a,ha,hei⟩:=mem_run.mp hi
    have ha0:a=0:=by omega
    have he : i=p.1:=by simpa [ha0] using hei.symm
    rw [he]
    refine ⟨p.2,?_⟩
    cases huj:u p.1 p.2 <;> cases hvj:v p.1 p.2 <;>
      simp_all [flattenWord,compWord]

theorem cyclic_one_iff_selector {q:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i) (hq:0<q)
    {F:Finset (Word V)} : CyclicMax 1 F↔GlobalSelectorShape F := by
  classical
  let A:=F.map (flattenWord (V:=V)).toEmbedding
  have hCard:A.card=F.card:=by simp [A]
  have hAmb:Fintype.card (Word V)=Fintype.card (Sigma V→Bool) :=
    Fintype.card_congr (flattenWord (V:=V))
  constructor
  · intro hF
    have hA:(∀w∈A,compWord w∉A):=(cyclic_one_noncomp F).mp hF.1
    let i:Fin q:=⟨0,hq⟩
    obtain ⟨H,hH,hsub⟩:=extend_selector (⟨i,head i⟩:Sigma V) A hA
    have hEq:A.card=H.card := by
      have hh:=selector_card_twice hH
      have hc := hF.2
      have hC : F.card*2=Fintype.card (Word V) := by simpa using hc
      rw [←hCard,hAmb,Fintype.card_fun,Fintype.card_bool] at hC
      omega
    have he:A=H:=eq_of_subset_of_card_le hsub hEq.ge
    change ComplementSelector A
    rw [he]
    exact hH
  · intro hF
    have hA:ComplementSelector A:=hF
    refine ⟨(cyclic_one_noncomp F).mpr (fun w hw=>(hA w).mp hw),?_⟩
    have hh:=selector_card_twice hA
    rw [hCard] at hh
    rw [hAmb,Fintype.card_fun,Fintype.card_bool]
    omega

end FSS1986
