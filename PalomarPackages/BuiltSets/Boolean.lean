module
public import Join
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Card
@[expose] public section
open Finset
namespace BuiltSets
variable {α:Type} [Fintype α] [DecidableEq α]

def atoms : Finset (Finset α) := univ.image (fun a=>{a})

theorem mem_atoms (x:Finset α):x∈atoms ↔ ∃a:α,x={a} :=by
  unfold atoms
  simp [eq_comm]

theorem atom_factors (x:Finset α):factors atoms x=x.image (fun a=>{a}) :=by
  ext y
  constructor
  · intro hy
    obtain ⟨a,he⟩:=(mem_atoms y).mp (factor_mem hy)
    have hax:a∈x:= (he ▸ factor_le hy) (mem_singleton_self a)
    exact mem_image.mpr ⟨a,hax,he.symm⟩
  · intro hy
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hy
    refine mem_factors.mpr ⟨(mem_atoms _).mpr ⟨a,rfl⟩,singleton_subset_iff.mpr ha,?_⟩
    intro z hz haz _
    obtain ⟨b,rfl⟩:=(mem_atoms z).mp hz
    have he:a=b:=mem_singleton.mp (haz (mem_singleton_self a))
    rw [he]

theorem atoms_building : Building (atoms (α:=α)) :=by
  classical
  refine ⟨?_,fun x=>?_⟩
  · intro h; obtain ⟨a,ha⟩:=(mem_atoms _).mp h
    change (∅:Finset α)={a} at ha; exact (notMem_empty a) (ha.symm ▸ mem_singleton_self a)
  rw [atom_factors]
  refine ⟨?_,?_,?_⟩
  · intro f hf
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hf
    exact singleton_subset_iff.mpr ha
  · intro z hz
    ext a
    simp only [Finset.mem_sup,mem_image,mem_inter]
    constructor
    · rintro ⟨f,⟨b,hb,rfl⟩,haz,ha⟩
      exact haz
    · intro haz
      exact ⟨{a},⟨a,hz haz,rfl⟩,haz,mem_singleton_self a⟩
  · intro p hp f hf
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hf
    ext b
    simp only [mem_inter,mem_sup,mem_image,mem_singleton]
    constructor
    · rintro ⟨⟨f,⟨c,hc,rfl⟩,hbp⟩,hba⟩
      subst b
      have hc' : a=c := mem_singleton.mp (hp _ (mem_image.mpr ⟨c,hc,rfl⟩) hbp)
      rwa [←hc'] at hbp
    · intro hb
      have he:b=a:=mem_singleton.mp (hp _ (mem_image.mpr ⟨a,ha,rfl⟩) hb)
      exact ⟨⟨{a},⟨a,ha,rfl⟩,hb⟩,he⟩

theorem boolean_building {G:Finset (Finset α)} (hA:atoms⊆G) (h0:∅∉G)
    (hG:OverlapClosed G):Building G :=
  building_extension atoms_building hA h0 hG

/-- Complete building sets on a Boolean matroid are precisely prefix-closed
for some ordering of the elements (source Example 3.7). The permutation
records the rank in the chosen total order. -/
def CompleteBoolean {n:ℕ} (G:Finset (Finset (Fin n))):Prop :=
  ∃ e:Fin n≃Fin n,∀s∈G,∀k:Fin (n+1),
    (s.filter (fun a=> (e a).val<k.val)).Nonempty→
      s.filter (fun a=> (e a).val<k.val)∈G

end BuiltSets
