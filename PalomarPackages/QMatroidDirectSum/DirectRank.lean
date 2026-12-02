module
public import FreeRankFidelity
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F V W:Type*}[hFieldF:Field F][hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W]

/-- Literal coordinate projections appearing in Ceria--Jurrius and
Gluesing-Luerssen--Jany direct sum formula. -/
def firstProj (X:Submodule F (V×W)):Submodule F V:=X.map (LinearMap.fst F V W)
def secondProj (X:Submodule F (V×W)):Submodule F W:=X.map (LinearMap.snd F V W)

def candidate (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)
    (U X:Submodule F (V×W)):ℕ :=
  dim U-dim X+r (firstProj X)+s (secondProj X)

theorem candidate_exists (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)(U:Submodule F (V×W)):
    ∃k:ℕ,∃X≤U,k=candidate r s U X :=
  ⟨candidate r s U ⊥,⊥,bot_le,rfl⟩

/-- Exact source rank formula: minimum over all subspaces of U. -/
def directRank (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)(U:Submodule F (V×W)):ℕ :=
  sInf {k:ℕ|∃X≤U,k=candidate r s U X}

theorem directRank_le (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)
    {U X:Submodule F (V×W)}(h:X≤U):directRank r s U≤candidate r s U X :=
  Nat.sInf_le ⟨X,h,rfl⟩

theorem directRank_attains (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)
    (U:Submodule F (V×W)):∃X≤U,directRank r s U=candidate r s U X :=
  Nat.sInf_mem (s:={k:ℕ|∃X≤U,k=candidate r s U X}) (candidate_exists r s U)

theorem firstProj_prod (A:Submodule F V)(B:Submodule F W):firstProj (A.prod B)=A := by
  ext x
  constructor
  · rintro ⟨⟨v,w⟩,hv,rfl⟩
    exact hv.1
  · intro hx
    exact ⟨(x,0),⟨hx,zero_mem B⟩,rfl⟩

theorem secondProj_prod (A:Submodule F V)(B:Submodule F W):secondProj (A.prod B)=B := by
  ext x
  constructor
  · rintro ⟨⟨v,w⟩,hv,rfl⟩
    exact hv.2
  · intro hx
    exact ⟨(0,x),⟨zero_mem A,hx⟩,rfl⟩

theorem firstProj_mono : Monotone (firstProj (F:=F) (V:=V) (W:=W)) :=
  fun _ _ h=>map_mono h

theorem secondProj_mono : Monotone (secondProj (F:=F) (V:=V) (W:=W)) :=
  fun _ _ h=>map_mono h

theorem le_proj_prod (X:Submodule F (V×W)):X≤(firstProj X).prod (secondProj X) := by
  intro x hx
  exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩

theorem dim_prod (A:Submodule F V)(B:Submodule F W):dim (A.prod B)=dim A+dim B := by
  unfold dim
  rw [LinearEquiv.finrank_eq (Submodule.prodEquiv A B),Module.finrank_prod]

theorem dim_le_projected (X:Submodule F (V×W)):dim X≤dim (firstProj X)+dim (secondProj X) := by
  rw [←dim_prod]
  exact Submodule.finrank_mono (le_proj_prod X)

theorem directRank_prod {r:Submodule F V→ℕ}{s:Submodule F W→ℕ}
    (hr:QRank r)(hs:QRank s)(A:Submodule F V)(B:Submodule F W):
    directRank r s (A.prod B)=r A+s B := by
  apply le_antisymm
  · have h:=directRank_le r s (U:=A.prod B) (X:=A.prod B) le_rfl
    simpa [candidate,firstProj_prod,secondProj_prod] using h
  · obtain ⟨X,hX,hmin⟩:=directRank_attains r s (A.prod B)
    have h1:firstProj X≤A:=by simpa only [firstProj_prod] using firstProj_mono hX
    have h2:secondProj X≤B:=by simpa only [secondProj_prod] using secondProj_mono hX
    have h3:=FulcherCoord.rank_dim_increment hr h1
    have h4:=FulcherCoord.rank_dim_increment hs h2
    have hdim:=dim_le_projected X
    have hdimX:=Submodule.finrank_mono hX
    change dim X≤dim (A.prod B) at hdimX
    rw [hmin,candidate,dim_prod]
    rw [dim_prod] at hdimX
    omega

#print axioms directRank_prod
end
end QDirectSum
