module
public import RepresentModels
public import DiagonalRepresentation
@[expose] public section
namespace FulcherCoordinate
noncomputable section
open Set Module Submodule Matrix QMatroidConnectivity
open FulcherCoord
set_option linter.unusedSectionVars false
variable {F K L E:Type*}[Field F][Field K][Field L][Fintype E][DecidableEq E]
variable {n:ℕ}
def scaledColumns (g:K→+*L)(a:E→Fin n→K)(t:E→L):E→Fin n→L :=
  fun e j=>g (a e j)*t e

theorem scaled_representedRank (f:F→+*K)(g:K→+*L)(a:E→Fin n→K)(t:E→L)
    (U:Submodule F (E→F))(Y:Matrix E (Fin (Fintype.card E)) F)
    (hY:LinearMap.range Y.mulVecLin=U):
    representedRank (g.comp f) (scaledColumns g a t) U =
      (diagonalMatrix (fun e j=>g (a e j)) (fun e j=>g (f (Y e j))) t).rank := by
  rw [representedRank_matrix _ _ _ Y hY]
  apply congrArg Matrix.rank
  ext i j
  rfl

theorem mapped_row_rep (f:F→+*K)(Y:E→Fin (Fintype.card E)→F):
    DeterminantalKneser.MatrixRepresents (Recski.vecMatroid (K:=F) Y)
      (fun e j=>f (Y e j)) := by
  refine ⟨rfl,?_⟩
  intro S
  have h:= (Recski.vecMatroid_rep (K:=F) Y).2 S
  rw [h]
  symm
  classical
  let : Fintype S:=Fintype.ofFinite _
  exact RecskiRank.map_independent_iff f (fun e:S=>Y e.val)

theorem lower_from_common
    (r:Submodule F (E→F)→ℕ)(hr:QRank r)(M:Matroid E)(hc:CoordinateCorresponds r M)
    (f:F→+*K)(g:K→+*L)(a:E→Fin n→K)(hM:DeterminantalKneser.MatrixRepresents M a)
    (t:E→L)
    (ht:∀(Y:E→Fin (Fintype.card E)→K)(S:Finset E),
      LinearIndependent K (fun e:S=>a e.val)→LinearIndependent K (fun e:S=>Y e.val)→
      S.card≤(diagonalMatrix (fun e j=>g (a e j)) (fun e j=>g (Y e j)) t).rank)
    (U:Submodule F (E→F)) :
    r U≤representedRank (g.comp f) (scaledColumns g a t) U := by
  classical
  obtain ⟨Y,hY⟩:=padded_matrix U
  let N:=Recski.vecMatroid (K:=F) Y
  have hNF:DeterminantalKneser.MatrixRepresents N Y:=Recski.vecMatroid_rep (K:=F) Y
  have hNK:DeterminantalKneser.MatrixRepresents N (fun e j=>f (Y e j)):=mapped_row_rep f Y
  have hk:∀ S:Set E,r U≤nrank M S+nrank N Sᶜ:=by
    intro S
    have h:= (coordinate_reconstruction r hr M hc U).2 S
    have hn:nrank N Sᶜ=RecskiRank.vrank (K:=F) Y Sᶜ :=
      DeterminantalKneser.rank_eq_span N Y hNF Sᶜ
    rw [hn,row_projection_rank Y U hY S]
    exact h
  obtain ⟨I,hI,hIM,hIN⟩:=common_indep_large M N a (fun e j=>f (Y e j)) hM hNK (r U) hk
  have hA:LinearIndepOn K a I:=(hM.2 I).mp hIM
  have hB:LinearIndepOn K (fun e j=>f (Y e j)) I:=(hNK.2 I).mp hIN
  rw [←Set.coe_toFinset I] at hA hB
  have hh:=ht (fun e j=>f (Y e j)) I.toFinset hA hB
  rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hh
  exact hI.trans (by rw [scaled_representedRank f g a t U Y hY];exact hh)

#print axioms lower_from_common
end
end FulcherCoordinate
