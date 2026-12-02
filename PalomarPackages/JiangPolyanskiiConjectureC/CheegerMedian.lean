module
public import SourceModel
@[expose] public section
namespace JiangPolyanskii
open Finset
variable {V:Type*} [Fintype V]
noncomputable section

theorem exists_median (f:V→ℝ) : ∃ m:ℝ,
    2*(univ.filter (fun u=>m<f u)).card≤Fintype.card V ∧
    2*(univ.filter (fun u=>f u<m)).card≤Fintype.card V := by
  classical
  by_cases hn:Fintype.card V=0
  · refine ⟨0,?_⟩
    have hu : (univ:Finset V)=∅ := Finset.card_eq_zero.mp (by simpa using hn)
    simp [hu]
  let q:ℕ:=(Fintype.card V+1)/2
  have hq:0<q:=by unfold q;omega
  have hqN:q≤Fintype.card V:=by unfold q;omega
  let U:Finset ℝ:=univ.image f
  have hU:U.Nonempty:=by
    apply Finset.Nonempty.image
    exact Finset.card_pos.mp (by simp;omega :0<(univ:Finset V).card)
  let S:Finset ℝ:=U.filter fun t => q≤(univ.filter fun u=>f u≤t).card
  have hS:S.Nonempty:=by
    let m:=U.max' hU
    have hm:m∈U:=Finset.max'_mem _ _
    have hle:∀u:V,f u≤m:=fun u=>Finset.le_max' _ _ (by simp [U])
    have he:univ.filter (fun u:V=>f u≤m)=univ:=by ext u;simp [hle]
    exact ⟨m,Finset.mem_filter.mpr ⟨hm,by rw [he,card_univ];exact hqN⟩⟩
  let m:=S.min' hS
  have hm:=Finset.mem_filter.mp (Finset.min'_mem S hS)
  refine ⟨m,?_,?_⟩
  · have h := Finset.card_filter_add_card_filter_not (s:=(univ:Finset V)) (p:=fun u=>f u≤m)
    simp only [not_le,Finset.card_univ] at h
    have hle:q≤(univ.filter fun u=>f u≤m).card := hm.2
    unfold q at hle
    omega
  · by_contra h
    have hsize:q≤(univ.filter fun u:V=>f u<m).card:=by unfold q;omega
    let T:Finset ℝ:=(univ.filter (fun u:V=>f u<m)).image f
    have hT:T.Nonempty:=(Finset.card_pos.mp (hq.trans_le hsize)).image f
    let t:=T.max' hT
    have htm:=Finset.max'_mem T hT
    obtain ⟨u,hu,huEq⟩:=Finset.mem_image.mp htm
    have hlt:t<m:=by
      change f u=t at huEq
      rw [←huEq]
      exact (Finset.mem_filter.mp hu).2
    have hsub:(univ.filter (fun u:V=>f u<m))⊆univ.filter (fun u:V=>f u≤t):=by
      intro w hw
      have hw':f w∈T:=Finset.mem_image.mpr ⟨w,hw,rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_univ _,Finset.le_max' _ _ hw'⟩
    have hq':q≤(univ.filter fun u:V=>f u≤t).card:=hsize.trans (Finset.card_le_card hsub)
    have htS:t∈S:=Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u,mem_univ _,huEq⟩,hq'⟩
    exact (not_le_of_gt hlt) (Finset.min'_le _ _ htS)

#print axioms exists_median
end
end JiangPolyanskii
