module
public import CommonIndependent
@[expose] public section
namespace QMatroidConnectivity
open FulcherCoord Module Submodule Classical
noncomputable section
variable {F V:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V]

def QBasis (r:Submodule F V→ℕ) (B:Submodule F V) : Prop := QIndependent r B ∧ dim B=r ⊤
def barNullity (r:Submodule F V→ℕ) (X:Submodule F V) : ℕ :=
  sInf {n:ℕ | ∃ B,QBasis r B ∧ dim (B⊓X)=n}

theorem extend_to_basis {r:Submodule F V→ℕ} (hr:QRank r) (A:Submodule F V) (hA:QIndependent r A) :
    ∃ B,A≤B ∧ QBasis r B := by
  let P:ℕ→Prop:=fun n=>∃ B,A≤B ∧ QIndependent r B ∧ r ⊤-dim B=n
  have hex:∃n,P n:=⟨_,A,le_rfl,hA,rfl⟩
  obtain ⟨B,hAB,hB,hdef⟩:=Nat.find_spec hex
  have hle:=hr.monotone (show B≤⊤ from le_top)
  have heq:dim B=r ⊤:=by
    by_contra hneq
    have hlt:dim B<r ⊤:=by unfold QIndependent at hB;omega
    obtain ⟨C,hBC,hC,hCd⟩:=common_extend hr hr hB hB (by simpa using hlt)
    have hmin:=Nat.find_min' hex (show P (r ⊤-dim C) from ⟨C,hAB.trans hBC,hC,rfl⟩)
    omega
  exact ⟨B,hAB,hB,heq⟩

theorem barNullity_formula {r:Submodule F V→ℕ} (hr:QRank r) (X:Submodule F V) :
    barNullity r X = r ⊤+dim X-finrank F V := by
  have hk:min (r ⊤) (finrank F V-dim X)≤min (r ⊤) (gap (⊤:Submodule F V) X):=by
    unfold gap dim; rw [top_inf_eq,finrank_top]
  obtain ⟨A,hA,hAX,hAd⟩:=common_independent hr (gap_qrank X) _ hk
  have hinf:dim (A⊓X)=0:=by unfold QIndependent at hAX; change dim A-dim (A⊓X)=dim A at hAX; have hh:=finrank_mono (inf_le_left : A⊓X≤A); change dim (A⊓X)≤dim A at hh; omega
  obtain ⟨B,hAB,hB⟩:=extend_to_basis hr A hA
  have hdim:=finrank_sup_add_finrank_inf_eq A (B⊓X)
  have he:A⊓(B⊓X)=A⊓X:=by rw [←inf_assoc,inf_eq_left.mpr hAB]
  rw [he] at hdim
  have hdle:=finrank_mono (sup_le hAB (inf_le_left : B⊓X≤B))
  have hX:=finrank_le X
  have hBdim:=hB.2
  have hlo:∀ C:Submodule F V,QBasis r C → r ⊤+dim X-finrank F V ≤ dim (C⊓X):=by
    intro C hC
    have h1:=finrank_sup_add_finrank_inf_eq C X
    have h2:=finrank_le (C⊔X)
    have h3:=hC.2
    unfold dim at *
    omega
  have hBhi:dim (B⊓X)≤r ⊤+dim X-finrank F V:=by
    unfold dim at *
    omega
  have hBeq:=le_antisymm hBhi (hlo B hB)
  have hmem:r ⊤+dim X-finrank F V∈{n:ℕ | ∃ C,QBasis r C ∧ dim (C⊓X)=n}:=⟨B,hB,hBeq⟩
  unfold barNullity
  apply le_antisymm (Nat.sInf_le hmem)
  exact le_csInf ⟨_,hmem⟩ fun n ⟨C,hC,heq⟩=>heq ▸ hlo C hC
#print axioms barNullity_formula
end
end QMatroidConnectivity
