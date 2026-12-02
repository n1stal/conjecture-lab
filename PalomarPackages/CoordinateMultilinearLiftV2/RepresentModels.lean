module
public import QRepresentation
public import CoordinateCorrespondence
@[expose] public section
namespace FulcherCoordinate
noncomputable section
open Set Module Submodule QMatroidConnectivity
open FulcherCoord
universe u v
variable {F:Type u} {E:Type v} [hF:Field F] [hE:Fintype E] [hDec:DecidableEq E]

/-- Ordinary representability over some finite field extension of the given ground field. -/
def ClassicalExtensionRep (M:Matroid E) : Prop :=
  ∃ (K:Type u) (hK:Field K), letI : Field K:=hK
  Finite K ∧ ∃ (_f:F→+*K) (n:ℕ) (a:E→Fin n→K),
    DeterminantalKneser.MatrixRepresents M a

/-- q-matroid representability over some finite field extension, using the
matrix image of the actual base-field subspace. -/
def QExtensionRep (r:Submodule F (E→F)→ℕ) : Prop :=
  ∃ (K:Type u) (hK:Field K), letI : Field K:=hK
  Finite K ∧ ∃ (f:F→+*K) (n:ℕ) (a:E→Fin n→K),
    ∀ U,representedRank f a U=r U

theorem matroid_rep_of_rank {K:Type u}[Field K](M:Matroid E)(a:E→Fin n→K)
    (hM:M.E=univ)(h:∀S:Set E,nrank M S=RecskiRank.vrank (K:=K) a S):
    DeterminantalKneser.MatrixRepresents M a := by
  refine ⟨hM,?_⟩
  intro S
  rw [Recski.li_iff_span_card,←show RecskiRank.vrank (K:=K) a S=finrank K (span K (a '' S)) from rfl,←h S]
  constructor
  · intro hi
    exact (nrank_indep hi).symm
  · intro hc
    apply (M.indep_iff_eRk_eq_encard_of_finite (Set.toFinite S)).mpr
    rw [←ENat.natCast_toNat_eq_self.mpr (M.isRkFinite_set S).eRk_lt_top.ne,
      ←ENat.natCast_toNat_eq_self.mpr (Set.encard_ne_top_iff.mpr (Set.toFinite S))]
    exact congrArg (fun x:ℕ=>(x:ℕ∞)) hc.symm

theorem ordinary_from_q (r:Submodule F (E→F)→ℕ)(hr:QRank r)(M:Matroid E)
    (h:CoordinateCorresponds r M)(hq:QExtensionRep r) : ClassicalExtensionRep (F:=F) M := by
  obtain ⟨K,hK,hfin,f,n,a,hRank⟩:=hq
  let : Field K:=hK
  refine ⟨K,hK,hfin,f,n,a,matroid_rep_of_rank M a h.1 ?_⟩
  intro S
  have he:=hRank (coord (F:=F) S)
  rw [coord,representedRank_coord] at he
  rw [he]
  exact (correspond_bound r hr M h S).symm

#print axioms ordinary_from_q
end
end FulcherCoordinate
