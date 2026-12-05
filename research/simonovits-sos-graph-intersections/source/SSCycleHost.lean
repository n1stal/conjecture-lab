module
public import SSCycleNative

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- The common padded host. Each coordinate has two disjoint blocks,
large enough for either copy of its prescribed even cycle. -/
def cycleHost (q:ℕ) : ℕ := 2*cycleSlots q*(4*cycleSlots q+8)
abbrev AtomIndex (q:ℕ) := Fin (cycleSlots q) × Bool

def blockIndex {q:ℕ} (a:AtomIndex q) : ℕ := 2*a.1.val+(if a.2 then 1 else 0)

lemma blockIndex_lt {q:ℕ} (a:AtomIndex q) : blockIndex a<2*cycleSlots q := by
  have ha:=a.1.isLt
  unfold blockIndex
  split_ifs <;> omega

lemma blockIndex_injective (q:ℕ) : Function.Injective (@blockIndex q) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  cases b <;> cases c
  · change 2*i.val+0=2*j.val+0 at he
    have hi:i.val=j.val:=by omega
    exact Prod.ext (Fin.ext hi) rfl
  · change 2*i.val+0=2*j.val+1 at he
    omega
  · change 2*i.val+1=2*j.val+0 at he
    omega
  · change 2*i.val+1=2*j.val+1 at he
    have hi:i.val=j.val:=by omega
    exact Prod.ext (Fin.ext hi) rfl

lemma cycleLen_le_block (q:ℕ) (i:Fin (cycleSlots q)) : cycleLen q i≤4*cycleSlots q+8 := by
  have hi:=i.isLt
  unfold cycleLen
  omega

def hostCycleEmb (q:ℕ) (a:AtomIndex q) : Fin (cycleLen q a.1) ↪ Vtx (cycleHost q) where
  toFun v := ⟨blockIndex a*(4*cycleSlots q+8)+v.val,by
    have hv:=v.isLt
    have hc:=cycleLen_le_block q a.1
    have hb:=blockIndex_lt a
    have hh:=Nat.mul_le_mul_right (4*cycleSlots q+8) (show blockIndex a+1≤2*cycleSlots q by omega)
    rw [Nat.add_mul,one_mul] at hh
    unfold cycleHost
    omega⟩
  inj' := by
    intro v w he
    have h:=congrArg Fin.val he
    change blockIndex a*(4*cycleSlots q+8)+v.val=blockIndex a*(4*cycleSlots q+8)+w.val at h
    exact Fin.ext (by omega)

lemma hostCycleEmb_disjoint {q:ℕ} {a b:AtomIndex q} (hab:a≠b)
    (u:Fin (cycleLen q a.1)) (v:Fin (cycleLen q b.1)) :
    hostCycleEmb q a u≠hostCycleEmb q b v := by
  intro he
  have h:=congrArg Fin.val he
  change blockIndex a*(4*cycleSlots q+8)+u.val=blockIndex b*(4*cycleSlots q+8)+v.val at h
  have hu:=u.isLt
  have hv:=v.isLt
  have hAu:=cycleLen_le_block q a.1
  have hBv:=cycleLen_le_block q b.1
  have hneq:blockIndex a≠blockIndex b:=fun hh=>hab (blockIndex_injective q hh)
  rcases lt_or_gt_of_ne hneq with hh|hh
  · have hp:=Nat.mul_le_mul_right (4*cycleSlots q+8) (show blockIndex a+1≤blockIndex b by omega)
    rw [Nat.add_mul,one_mul] at hp
    omega
  · have hp:=Nat.mul_le_mul_right (4*cycleSlots q+8) (show blockIndex b+1≤blockIndex a by omega)
    rw [Nat.add_mul,one_mul] at hp
    omega

noncomputable def hostAtom (q:ℕ) (a:AtomIndex q) : Graph (cycleHost q) :=
  cycleGraph (hostCycleEmb q a)

lemma hostAtom_cycle (q:ℕ) (a:AtomIndex q) : OCycle (hostAtom q a) :=
  cycleGraph_isCycle (cycleLen_ge_three q a.1) _

lemma hostAtom_length (q:ℕ) (a:AtomIndex q) : (osupp (hostAtom q a)).card=cycleLen q a.1 :=
  cycleGraph_supp_card (cycleLen_ge_three q a.1) _

lemma hostAtom_disjoint {q:ℕ} {a b:AtomIndex q} (hab:a≠b) :
    Disjoint (osupp (hostAtom q a)) (osupp (hostAtom q b)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hva hvb
  change v∈osupp (cycleGraph (hostCycleEmb q a)) at hva
  change v∈osupp (cycleGraph (hostCycleEmb q b)) at hvb
  rw [cycleGraph_supp (cycleLen_ge_three q a.1)] at hva
  rw [cycleGraph_supp (cycleLen_ge_three q b.1)] at hvb
  obtain ⟨u,hu,he⟩:=mem_image.mp hva
  obtain ⟨w,hw,he'⟩:=mem_image.mp hvb
  exact hostCycleEmb_disjoint hab u w (he.trans he'.symm)

lemma hostAtom_injective (q:ℕ) : Function.Injective (hostAtom q) := by
  intro a b he
  by_contra hab
  obtain ⟨v,hv⟩:=cycleAtom_support_nonempty (hostAtom_cycle q a)
  exact (Finset.disjoint_left.mp (hostAtom_disjoint hab)) hv (he ▸ hv)

noncomputable def activeAtoms {q:ℕ} (T:Finset (Fin (cycleSlots q))) : Finset (AtomIndex q) :=
  univ.filter (fun a=>a.2=false ∨ a.1∈T)

@[simp] lemma mem_activeAtoms {q:ℕ} {T:Finset (Fin (cycleSlots q))} {a:AtomIndex q} :
    a∈activeAtoms T↔a.2=false∨a.1∈T := by
  simp [activeAtoms]

noncomputable def cycleRow {q:ℕ} (T:Finset (Fin (cycleSlots q))) : Graph (cycleHost q) :=
  (activeAtoms T).biUnion (hostAtom q)

lemma hostAtom_subset_row {q:ℕ} {T:Finset (Fin (cycleSlots q))} {a:AtomIndex q}
    (ha:a∈activeAtoms T) : hostAtom q a⊆cycleRow T :=
  fun e he=>mem_biUnion.mpr ⟨a,ha,he⟩

lemma cycleRow_valid {q:ℕ} (T:Finset (Fin (cycleSlots q))) : Valid (cycleRow T) := by
  classical
  intro e he
  obtain ⟨a,ha,hea⟩:=mem_biUnion.mp he
  exact (hostAtom_cycle q a).valid e hea

lemma cycleRow_degree {q:ℕ} (T:Finset (Fin (cycleSlots q))) : DegTwo (cycleRow T) := by
  classical
  intro v
  by_cases hv:∃ a∈activeAtoms T,v∈osupp (hostAtom q a)
  · obtain ⟨a,ha,hva⟩:=hv
    have hsub : neighbors (cycleRow T) v⊆neighbors (hostAtom q a) v := by
      intro w hw
      have hadj:=mem_neighbors.mp hw
      obtain ⟨b,hb,he⟩:=mem_biUnion.mp hadj.2
      have hbr : adj (hostAtom q b) v w := ⟨hadj.1,he⟩
      have hvb:=osupp_of_adj (adj_symm hbr)
      have hab:a=b := by
        by_contra hne
        exact (Finset.disjoint_left.mp (hostAtom_disjoint hne)) hva hvb
      subst b
      exact mem_neighbors.mpr hbr
    have hh:=card_le_card hsub
    change deg (cycleRow T) v≤deg (hostAtom q a) v at hh
    rw [(hostAtom_cycle q a).regular v hva] at hh
    exact hh
  · have h0 : neighbors (cycleRow T) v=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hadj:=mem_neighbors.mp hw
      obtain ⟨a,ha,he⟩:=mem_biUnion.mp hadj.2
      exact hv ⟨a,ha,osupp_of_adj (adj_symm (show adj (hostAtom q a) v w from ⟨hadj.1,he⟩))⟩
    simp [deg,h0]

lemma cycleRow_atoms {q:ℕ} (T:Finset (Fin (cycleSlots q))) :
    cycleAtoms (cycleRow T)=(activeAtoms T).image (hostAtom q) := by
  classical
  ext C
  constructor
  · intro hC
    obtain ⟨hsub,hcyc⟩:=mem_cycleAtoms.mp hC
    obtain ⟨e,he⟩:=hcyc.nonempty
    obtain ⟨a,ha,hEa⟩:=mem_biUnion.mp (hsub he)
    have heq:=cycleAtom_eq_of_common_vertex (cycleRow_degree T) hcyc (hostAtom_cycle q a)
      hsub (hostAtom_subset_row ha) e.1 (osupp_fst he) (osupp_fst hEa)
    exact mem_image.mpr ⟨a,ha,heq.symm⟩
  · intro hC
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hC
    exact mem_cycleAtoms.mpr ⟨hostAtom_subset_row ha,hostAtom_cycle q a⟩

lemma cycleRow_covered {q:ℕ} (T:Finset (Fin (cycleSlots q))) : CycleCovered (cycleRow T) := by
  intro e he
  obtain ⟨a,ha,hEa⟩:=mem_biUnion.mp he
  exact ⟨hostAtom q a,mem_cycleAtoms.mpr ⟨hostAtom_subset_row ha,hostAtom_cycle q a⟩,hEa⟩

lemma cycleRow_shape {q:ℕ} (T:Finset (Fin (cycleSlots q))) :
    CycleShape (cycleLen q) T (cycleRow T) := by
  classical
  refine ⟨cycleRow_valid T,cycleRow_degree T,cycleRow_covered T,?_,?_⟩
  · intro j
    let I : Finset (AtomIndex q) := if j∈T then {(j,false),(j,true)} else {(j,false)}
    have hI : ∀ a:AtomIndex q,a∈I↔a∈activeAtoms T ∧ a.1=j := by
      rintro ⟨i,b⟩
      by_cases hj:j∈T <;> cases b <;> simp [I,hj,Prod.mk.injEq]
      · intro he; simpa [he] using hj
      · intro hi he; exact hj (he ▸ hi)
    have he : cycleAtomsAt (cycleRow T) (cycleLen q j)=I.image (hostAtom q) := by
      ext C
      constructor
      · intro hC
        have hc := (mem_cycleAtomsAt.mp hC).2.2
        have hm:C∈cycleAtoms (cycleRow T):=mem_cycleAtoms.mpr
          ⟨(mem_cycleAtomsAt.mp hC).1,(mem_cycleAtomsAt.mp hC).2.1⟩
        rw [cycleRow_atoms] at hm
        obtain ⟨a,ha,rfl⟩:=mem_image.mp hm
        have hj:=cycleLen_inj q ((hostAtom_length q a).symm.trans hc)
        exact mem_image.mpr ⟨a,(hI a).mpr ⟨ha,hj⟩,rfl⟩
      · intro hC
        obtain ⟨a,ha,rfl⟩:=mem_image.mp hC
        obtain ⟨hact,hj⟩:=(hI a).mp ha
        exact mem_cycleAtomsAt.mpr ⟨hostAtom_subset_row hact,hostAtom_cycle q a,
          (hostAtom_length q a).trans (congrArg (cycleLen q) hj)⟩
    rw [he,card_image_of_injective _ (hostAtom_injective q)]
    by_cases hj:j∈T <;> simp [I,hj]
  · intro C hC
    rw [cycleRow_atoms] at hC
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hC
    exact ⟨a.1,hostAtom_length q a⟩

lemma cycleRow_inter {q:ℕ} (T U:Finset (Fin (cycleSlots q))) :
    cycleRow T∩cycleRow U=cycleRow (T∩U) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨ha,hb⟩:=mem_inter.mp he
    obtain ⟨a,hTa,hEa⟩:=mem_biUnion.mp ha
    obtain ⟨b,hUb,hEb⟩:=mem_biUnion.mp hb
    have hab:a=b := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hostAtom_disjoint hne)) (osupp_fst hEa) (osupp_fst hEb)
    subst b
    have hactive : a∈activeAtoms (T∩U) := by
      have ht:=mem_activeAtoms.mp hTa
      have hu:=mem_activeAtoms.mp hUb
      apply mem_activeAtoms.mpr
      simp only [mem_inter]
      tauto
    exact mem_biUnion.mpr ⟨a,hactive,hEa⟩
  · intro he
    obtain ⟨a,ha,hEa⟩:=mem_biUnion.mp he
    have hact:=mem_activeAtoms.mp ha
    have hT:a∈activeAtoms T := by apply mem_activeAtoms.mpr;rcases hact with h|h;exact Or.inl h;exact Or.inr (mem_inter.mp h).1
    have hU:a∈activeAtoms U := by apply mem_activeAtoms.mpr;rcases hact with h|h;exact Or.inl h;exact Or.inr (mem_inter.mp h).2
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨a,hT,hEa⟩,mem_biUnion.mpr ⟨a,hU,hEa⟩⟩

lemma cycleRow_injective (q:ℕ) : Function.Injective (@cycleRow q) := by
  intro T U he
  ext j
  have hT:=(cycleRow_shape T).2.2.2.1 j
  have hU:=(cycleRow_shape U).2.2.2.1 j
  rw [he,hU] at hT
  by_cases ht:j∈T <;> by_cases hu:j∈U <;> simp_all

end SSGraphIntersections.UnionCounterexample
