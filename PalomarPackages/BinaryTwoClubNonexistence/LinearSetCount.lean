module
public import LinearSetPoints
@[expose] public section
namespace BinaryTwoClub
open Module Classical Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]

theorem weight_pos_iff_fiber_pos (W:Submodule (ZMod 2) (K×K))(f:K→ₗ[ZMod 2] K)
    (hg:∀p:K×K,p∈W↔p.2=f p.1)(a:K):
    0<pointWeight W (projectiveLine (some a))↔0<fiberSize f a := by
  rw [pointWeight_slope W f hg a]
  constructor
  · intro h; have hp:1<2^pointWeight W (projectiveLine (some a)):=Nat.one_lt_pow (by omega) (by decide : 1<(2:ℕ));omega
  · intro h; by_contra! h0; have he:pointWeight W (projectiveLine (some a))=0:=by omega
    simp [he] at h

def occupiedSlopeSet (f:K→ₗ[ZMod 2] K) : Finset K:=univ.filter (fun a=>0<fiberSize f a)

theorem occupiedSlopeSet_compl (f:K→ₗ[ZMod 2] K): occupiedSlopeSet f=(missingValues f)ᶜ := by
  ext a; simp [occupiedSlopeSet,missingValues,Nat.pos_iff_ne_zero]

theorem graph_point_count (W:Submodule (ZMod 2) (K×K))(f:K→ₗ[ZMod 2] K)
    (hg:∀p:K×K,p∈W↔p.2=f p.1): linearSetCount W=Fintype.card K-(missingValues f).card := by
  have hs (a:K):a∈occupiedSlopeSet f ↔ 0<pointWeight W (projectiveLine (some a)):=by
    simp only [occupiedSlopeSet,mem_filter,mem_univ,true_and];exact (weight_pos_iff_fiber_pos W f hg a).symm
  let g : ↥(occupiedSlopeSet f) → {P:Submodule K (K×K)//finrank K P=1∧0<pointWeight W P}:=
    fun a=>⟨projectiveLine (some a.val),projectiveLine_finrank _,(hs _).mp a.property⟩
  have hi:Function.Injective g:=by
    intro a b h
    apply Subtype.ext
    exact Option.some.inj (projectiveLine_injective (congrArg Subtype.val h))
  have hsur:Function.Surjective g:=by
    intro P
    obtain ⟨t,ht⟩:=projectiveLine_surj P.val P.property.1
    cases t with
    | none => have he:=P.property.2;rw [←ht,pointWeight_vertical_zero W f hg] at he;omega
    | some a =>
      have hp:0<pointWeight W (projectiveLine (some a)):=by rw [ht];exact P.property.2
      exact ⟨⟨a,(hs a).mpr hp⟩,Subtype.ext ht⟩
  rw [linearSetCount,←Nat.card_congr (Equiv.ofBijective g ⟨hi,hsur⟩),Nat.card_eq_fintype_card,Fintype.card_coe,
    occupiedSlopeSet_compl,Finset.card_compl]

theorem graph_nonscattered_fiber (W:Submodule (ZMod 2) (K×K))(f:K→ₗ[ZMod 2] K)
    (hg:∀p:K×K,p∈W↔p.2=f p.1)(hw:NonScattered W): ∃a:K,3≤fiberSize f a := by
  obtain ⟨P,hP,hwt⟩:=hw
  obtain ⟨t,ht⟩:=projectiveLine_surj P hP
  cases t with
  | none => rw [←ht,pointWeight_vertical_zero W f hg] at hwt;omega
  | some a =>
    refine ⟨a,?_⟩
    rw [pointWeight_slope W f hg a,ht]
    have hp:2^2≤2^pointWeight W P:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hwt
    omega

#print axioms graph_point_count
end
end BinaryTwoClub
