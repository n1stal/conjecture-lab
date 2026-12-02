module
public import Representable
public import FiniteSeparation
@[expose] public section
namespace DeterminantalKneser
open Set Finset Submodule BigOperators Pointwise
noncomputable section
set_option linter.unusedSectionVars false
variable {E G Q:Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [AddCommGroup Q] [DecidableEq G] [DecidableEq Q]

/-- Finite set of basis sums for finite ground and *arbitrary* label group. -/
def anyBaseSums (M:Matroid E)(w:E→G):Finset G:=by
  classical
  exact ((univ:Finset (Finset E)).filter fun B:Finset E=>M.IsBase (B:Set E)).image (fun B=>∑ e∈B,w e)

@[simp] theorem mem_anyBaseSums (M:Matroid E)(w:E→G)(s:G):
    s∈anyBaseSums M w ↔ ∃B:Finset E,M.IsBase (B:Set E) ∧ ∑ e∈B,w e=s:=by
  classical
  simp [anyBaseSums]

theorem anyBaseSums_nonempty (M:Matroid E)(w:E→G):
    (anyBaseSums M w).Nonempty:=by
  classical
  obtain ⟨B,hB⟩:=M.exists_isBase
  let b:=B.toFinset
  exact ⟨∑ e∈b,w e,(mem_anyBaseSums M w _).mpr ⟨b,by simpa [b] using hB,rfl⟩⟩

theorem anyBaseSums_map (M:Matroid E)(w:E→G)(f:G→+Q):
    anyBaseSums M (f∘w)=(anyBaseSums M w).image f:=by
  ext s
  rw [mem_anyBaseSums,Finset.mem_image]
  constructor
  · rintro ⟨B,hB,h⟩
    refine ⟨∑ e∈B,w e,(mem_anyBaseSums M w _).mpr ⟨B,hB,rfl⟩,?_⟩
    simpa [map_sum] using h
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨B,hB,rfl⟩:∃B:Finset E,M.IsBase (B:Set E)∧∑ e∈B,w e=t := (mem_anyBaseSums M w _).mp ht
    exact ⟨B,hB,by simp [map_sum]⟩

theorem anyBaseSums_eq_finite [Fintype G](M:Matroid E)(w:E→G):
    anyBaseSums M w=matroidBaseSums M w:=by
  ext s; rw [mem_anyBaseSums,mem_matroidBaseSums]

/-- The actual nonempty inverse images of quotient cosets. This is a finite
family of subsets of the finite ground set, even when G is infinite. -/
def weightClass (w:E→G)(H:AddSubgroup G)(e:E):Finset E:=by
  classical
  exact
  univ.filter fun x=>w x-w e∈H

def activeClasses (w:E→G)(H:AddSubgroup G):Finset (Finset E):=
  univ.image (weightClass w H)

def activeRankSum (M:Matroid E)(w:E→G)(H:AddSubgroup G):ℕ:=
  ∑ A∈activeClasses w H,(M.eRk (A:Set E)).toNat

theorem weightClass_self (w:E→G)(H:AddSubgroup G)(e:E):e∈weightClass w H e:=by
  simp [weightClass]

/-- For finite groups, the finite family of nonempty classes computes the
literal quotient sum of ranks, because unused cosets have rank zero. -/
theorem activeRankSum_eq_finite [Fintype G](M:Matroid E)(w:E→G)(H:AddSubgroup G):
    activeRankSum M w H=cosetRankSum M w H:=by
  classical
  let q:=QuotientAddGroup.mk' H
  let A:Finset (G⧸H):=univ.image (q∘w)
  let C:G⧸H→Finset E:=fun a=>(Finset.univ:Finset E).filter fun e=>q (w e)=a
  have hClass:∀e:E,weightClass w H e=C (q (w e)):=by
    intro e;ext x
    simp [weightClass,C,q,QuotientAddGroup.eq]
    rw [show -w x+w e=-(w x-w e) by abel, H.neg_mem_iff]
  have hIm:activeClasses w H=A.image C:=by
    unfold activeClasses A
    rw [Finset.image_image]
    apply congrArg (fun f:E→Finset E=>(Finset.univ:Finset E).image f)
    funext e
    exact hClass e
  have hi:Set.InjOn C (A:Set (G⧸H)):=by
    intro a ha b hb he
    obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp ha
    have hn:e∈C ((q∘w) e):=by simp [C]
    rw [he] at hn
    exact (Finset.mem_filter.mp hn).2
  unfold activeRankSum cosetRankSum
  rw [hIm,Finset.sum_image (fun a ha b hb he=>hi ha hb he)]
  have hEq:∀a:G⧸H,(C a:Set E)={e:E|q (w e)=a}:=by intro a;ext e;simp [C]
  simp_rw [hEq]
  apply Finset.sum_subset (Finset.subset_univ A)
  intro a _ ha
  have hEmpty:{e:E|q (w e)=a}=∅:=by
    ext e
    constructor
    · intro h;exact (ha (Finset.mem_image.mpr ⟨e,mem_univ _,h⟩)).elim
    · simp
  rw [hEmpty,Matroid.eRk_empty]
  rfl

#print axioms activeRankSum_eq_finite
end
end DeterminantalKneser
