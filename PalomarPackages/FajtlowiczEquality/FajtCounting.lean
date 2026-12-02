module
public import FajtReplace
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

theorem closed_degree (u:V) :
    (Finset.univ.filter fun a=>a=u∨G.Adj a u).card=degree G u+1 := by
  have he : (Finset.univ.filter fun a=>a=u∨G.Adj a u)=
      insert u (Finset.univ.filter fun a=>G.Adj u a) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    exact or_congr_right ⟨G.adj_symm,G.adj_symm⟩
  rw [he,Finset.card_insert_of_notMem (by simp),degree]

theorem support_card_sum (G:SimpleGraph V) [DecidableRel G.Adj] (U:Finset V) :
    (∑ a:V,(anchorSupport G U a).card)=∑ u∈U,(degree G u+1) := by
  simp_rw [anchorSupport,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.card_filter,closed_degree]

omit [Fintype V] in
theorem private_indicator (a:V) :
    (∑ u∈U,if anchorSupport G U a={u} then 1 else 0)=
      if (anchorSupport G U a).card=1 then 1 else 0 := by
  by_cases h:(anchorSupport G U a).card=1
  · obtain ⟨u,he⟩ := Finset.card_eq_one.mp h
    have hu' : u∈anchorSupport G U a := by rw [he]; simp
    have hu : u∈U := (support_mem.mp hu').1
    rw [ite_eq_left h]
    simp [he,hu]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro u hu
    rw [ite_eq_right]
    intro he
    apply h
    simp [he]

theorem private_card_sum (G:SimpleGraph V) [DecidableRel G.Adj] (U:Finset V) :
    (∑ u∈U,(privateClass G U u).card)=
      ∑ a:V,if (anchorSupport G U a).card=1 then 1 else 0 := by
  simp_rw [privateClass,Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _=>private_indicator a)

theorem count_bound (hU:MaxInd G U) :
    2*Fintype.card V ≤ U.card*(maxDegree G+omega G+1) := by
  have hpoint : ∀ a:V,2≤(anchorSupport G U a).card+
      (if (anchorSupport G U a).card=1 then 1 else 0) := by
    intro a
    have hp := Finset.card_pos.mpr (maxInd_support_nonempty hU a)
    split <;> omega
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun a _=>hpoint a)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib] at hsum
  rw [support_card_sum,←private_card_sum] at hsum
  have hd := Finset.sum_le_sum (s:=U) (f:=fun u=>degree G u+1) (g:=fun _=>maxDegree G+1)
    (fun u _=>Nat.add_le_add_right (degree_le_max G u) 1)
  have hp := Finset.sum_le_sum (s:=U) (f:=fun u=>(privateClass G U u).card) (g:=fun _=>omega G)
    (fun u hu=>clique_card_le G (private_clique hU hu))
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hd hp
  rw [show U.card*(maxDegree G+omega G+1)=U.card*(maxDegree G+1)+U.card*omega G by
    simp [Nat.mul_add]; omega]
  omega

theorem fajt_bound (G:SimpleGraph V) [DecidableRel G.Adj] :
    2*Fintype.card V ≤ alpha G*(maxDegree G+omega G+1) := by
  obtain ⟨U,hU,he⟩ := maxInd_exists G
  rw [← he]
  exact count_bound hU

structure AnchorFacts (G:SimpleGraph V) [DecidableRel G.Adj] (U:Finset V) : Prop where
  maxInd : MaxInd G U
  private_size : ∀ u∈U,(privateClass G U u).card=omega G
  support_le : ∀a:V,(anchorSupport G U a).card≤2
  anchor_degree : ∀u∈U,degree G u=maxDegree G

theorem tight_anchor_facts (hT:Tight G) (hU:MaxInd G U) :
    AnchorFacts G U := by
  have hpoint : ∀ a:V,2≤(anchorSupport G U a).card+
      (if (anchorSupport G U a).card=1 then 1 else 0) := by
    intro a
    have hp := Finset.card_pos.mpr (maxInd_support_nonempty hU a)
    split <;> omega
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun a _=>hpoint a)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib] at hsum
  rw [support_card_sum,←private_card_sum] at hsum
  have hdu : ∀u∈U,degree G u+1≤maxDegree G+1 :=
    fun u _=>Nat.add_le_add_right (degree_le_max G u) 1
  have hpu : ∀u∈U,(privateClass G U u).card≤omega G :=
    fun u hu=>clique_card_le G (private_clique hU hu)
  have hd := Finset.sum_le_sum (s:=U) (f:=fun u=>degree G u+1) (g:=fun _=>maxDegree G+1) hdu
  have hp := Finset.sum_le_sum (s:=U) (f:=fun u=>(privateClass G U u).card) (g:=fun _=>omega G) hpu
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hd hp
  have heq : 2*Fintype.card V=U.card*(maxDegree G+1)+U.card*omega G := by
    have h := hT
    unfold Tight at h
    rw [← maxInd_card hU] at h
    rw [←h]
    simp [Nat.mul_add]
    omega
  have hdeq : (∑u∈U,(degree G u+1))=U.card*(maxDegree G+1) := by omega
  have hpeq : (∑u∈U,(privateClass G U u).card)=U.card*omega G := by omega
  have hpoint_eq : (∑a:V,(2:ℕ))=∑a:V,((anchorSupport G U a).card+
      (if (anchorSupport G U a).card=1 then 1 else 0)) := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib]
    rw [support_card_sum,←private_card_sum,hdeq,hpeq,←heq]
    omega
  have hsupp := (Finset.sum_eq_sum_iff_of_le (fun a _=>hpoint a)).mp hpoint_eq
  refine ⟨hU,?_,?_,?_⟩
  · apply (Finset.sum_eq_sum_iff_of_le hpu).mp
    simpa using hpeq
  · intro a
    have h := hsupp a (Finset.mem_univ a)
    split at h <;> omega
  · intro u hu
    have h := (Finset.sum_eq_sum_iff_of_le hdu).mp (by simpa using hdeq) u hu
    omega

#print axioms tight_anchor_facts
end Fajtlowicz
