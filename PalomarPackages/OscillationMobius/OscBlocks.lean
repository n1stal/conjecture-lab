module
public import OscSymmetry
public import OscPackingArithmetic
public import Mathlib.Data.Finset.Image
@[expose] public section
namespace Oscillation
open scoped BigOperators

def edge : Block := ⟨2,0⟩
def evenBlock (a p:ℕ) : Block := ⟨2*a-2,p⟩
def oddBlock (a p:ℕ) : Block := ⟨2*a-1,p⟩
def eIndices (R:ℕ) := (Finset.range (R+1)).filter (fun a=>3≤a)
def oIndices (R:ℕ) := (Finset.range (R+1)).filter (fun a=>2≤a)
def evens (R p:ℕ) : Finset Block := (eIndices R).image (fun a=>evenBlock a p)
def odds (R p:ℕ) : Finset Block := (oIndices R).image (fun a=>oddBlock a p)
def blocks (R:ℕ) : Finset Block :=
  {edge} ∪ ((evens R 0 ∪ evens R 1) ∪ (odds R 0 ∪ odds R 1))

theorem edge_valid : edge.Valid ∧ 2≤edge.size := by norm_num [edge,Block.Valid]
theorem evenBlock_valid {a p:ℕ} (ha:3≤a) (hp:p<2) :
    (evenBlock a p).Valid ∧ 2≤(evenBlock a p).size := by
  unfold evenBlock Block.Valid
  simp; omega

theorem oddBlock_valid {a p:ℕ} (ha:2≤a) (hp:p<2) :
    (oddBlock a p).Valid ∧ 2≤(oddBlock a p).size := by
  unfold oddBlock Block.Valid
  simp; omega

theorem blocks_valid (R:ℕ) : ∀ b∈blocks R,b.Valid ∧ 2≤b.size := by
  intro b hb
  simp only [blocks,Finset.mem_union,Finset.mem_singleton,evens,odds,Finset.mem_image,
    eIndices,oIndices,Finset.mem_filter,Finset.mem_range] at hb
  rcases hb with rfl|((⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)| (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩))
  · exact edge_valid
  · exact evenBlock_valid ha.2 (by decide)
  · exact evenBlock_valid ha.2 (by decide)
  · exact oddBlock_valid ha.2 (by decide)
  · exact oddBlock_valid ha.2 (by decide)

theorem blocks_cover (R:ℕ) (b:Block) (hb:b.Valid) (hsize:2≤b.size) (hR:b.size≤R) : b∈blocks R := by
  simp only [blocks,Finset.mem_union,Finset.mem_singleton,evens,odds,Finset.mem_image,
    eIndices,oIndices,Finset.mem_filter,Finset.mem_range]
  by_cases he:b.size=2
  · left
    have hp:=hb.2.2 (by omega)
    cases b; simp_all [edge]
  · right
    have hp:b.phase=0∨b.phase=1:=by have:=hb.2.1; omega
    by_cases hEven:b.size%2=0
    · left
      let a:=(b.size+2)/2
      have ha:3≤a:=by dsimp [a]; omega
      have haR:a<R+1:=by dsimp [a]; omega
      have he':2*a-2=b.size:=by dsimp [a]; omega
      rcases hp with hp|hp
      · left
        refine ⟨a,⟨haR,ha⟩,?_⟩
        cases b; simp_all [evenBlock]
      · right
        refine ⟨a,⟨haR,ha⟩,?_⟩
        cases b; simp_all [evenBlock]
    · right
      let a:=(b.size+1)/2
      have ha:2≤a:=by dsimp [a]; omega
      have haR:a<R+1:=by dsimp [a]; omega
      have he':2*a-1=b.size:=by dsimp [a]; omega
      rcases hp with hp|hp
      · left
        refine ⟨a,⟨haR,ha⟩,?_⟩
        cases b; simp_all [oddBlock]
      · right
        refine ⟨a,⟨haR,ha⟩,?_⟩
        cases b; simp_all [oddBlock]

theorem evens_mem {R p:ℕ} {b:Block} (h:b∈evens R p) :
    b.phase=p ∧ 4≤b.size ∧ b.size%2=0 := by
  simp only [evens,Finset.mem_image,eIndices,Finset.mem_filter,Finset.mem_range] at h
  obtain ⟨a,ha,rfl⟩:=h
  change p=p ∧ 4≤2*a-2 ∧ (2*a-2)%2=0
  exact ⟨rfl,by omega,by omega⟩

theorem odds_mem {R p:ℕ} {b:Block} (h:b∈odds R p) :
    b.phase=p ∧ 3≤b.size ∧ b.size%2=1 := by
  simp only [odds,Finset.mem_image,oIndices,Finset.mem_filter,Finset.mem_range] at h
  obtain ⟨a,ha,rfl⟩:=h
  change p=p ∧ 3≤2*a-1 ∧ (2*a-1)%2=1
  exact ⟨rfl,by omega,by omega⟩

theorem sum_blocks (R:ℕ) (f:Block→ℤ) :
    ∑ b∈blocks R,f b = f edge +
      (∑ a∈eIndices R, (f (evenBlock a 0)+f (evenBlock a 1))) +
      (∑ a∈oIndices R, (f (oddBlock a 0)+f (oddBlock a 1))) := by
  classical
  have heo : Disjoint (evens R 0∪evens R 1) (odds R 0∪odds R 1) := by
    apply Finset.disjoint_left.mpr
    intro b he ho
    simp only [Finset.mem_union] at he ho
    rcases he with he|he <;> rcases ho with ho|ho <;>
      have h1: b.size%2=0 := (evens_mem he).2.2 <;>
      have h2: b.size%2=1 := (odds_mem ho).2.2 <;> omega
  have he : Disjoint (evens R 0) (evens R 1) := by
    apply Finset.disjoint_left.mpr
    intro b h1 h2
    have h3:=(evens_mem h1).1
    have h4:=(evens_mem h2).1
    omega
  have ho : Disjoint (odds R 0) (odds R 1) := by
    apply Finset.disjoint_left.mpr
    intro b h1 h2
    have h3:=(odds_mem h1).1
    have h4:=(odds_mem h2).1
    omega
  have hd : Disjoint ({edge}:Finset Block) ((evens R 0∪evens R 1)∪(odds R 0∪odds R 1)) := by
    apply Finset.disjoint_left.mpr
    intro b hb hc
    simp at hb
    subst b
    simp only [Finset.mem_union] at hc
    rcases hc with (hc|hc)|(hc|hc)
    · have h:4≤edge.size:=(evens_mem hc).2.1; exact (by decide : ¬4≤edge.size) h
    · have h:4≤edge.size:=(evens_mem hc).2.1; exact (by decide : ¬4≤edge.size) h
    · have h:3≤edge.size:=(odds_mem hc).2.1; exact (by decide : ¬3≤edge.size) h
    · have h:3≤edge.size:=(odds_mem hc).2.1; exact (by decide : ¬3≤edge.size) h
  have hev (p:ℕ) : ∑ b∈evens R p,f b = ∑ a∈eIndices R, f (evenBlock a p) := by
    unfold evens
    rw [Finset.sum_image]
    intro a ha b hb hab
    have h1:3≤a:=(Finset.mem_filter.mp ha).2
    have h2:3≤b:=(Finset.mem_filter.mp hb).2
    have heq:=congrArg Block.size hab
    change 2*a-2=2*b-2 at heq
    omega
  have hod (p:ℕ) : ∑ b∈odds R p,f b = ∑ a∈oIndices R, f (oddBlock a p) := by
    unfold odds
    rw [Finset.sum_image]
    intro a ha b hb hab
    have h1:2≤a:=(Finset.mem_filter.mp ha).2
    have h2:2≤b:=(Finset.mem_filter.mp hb).2
    have heq:=congrArg Block.size hab
    change 2*a-1=2*b-1 at heq
    omega
  rw [blocks,Finset.sum_union hd,Finset.sum_union heo,Finset.sum_union he,
    Finset.sum_union ho,Finset.sum_singleton,hev,hev,hod,hod]
  simp only [Finset.sum_add_distrib]
  ring

#print axioms sum_blocks
#print axioms blocks_cover
end Oscillation
