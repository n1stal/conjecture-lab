module
public import TranslatePolytope
@[expose] public section
open Set Module Finset MeasureTheory Filter Topology
open scoped Pointwise
namespace EhrhartCluster
variable {R J:Type*} [Fintype R] [Fintype J] {d:ℕ}
variable (e:(R⊕J)≃Fin d)
def pack {T:Type*}(v:(R→T)×(J→T)):Fin d→T:=fun i=>Sum.elim v.1 v.2 (e.symm i)
def unpack {T:Type*}(z:Fin d→T):(R→T)×(J→T):=(fun i=>z (e (.inl i)),fun j=>z (e (.inr j)))
omit [Fintype R] [Fintype J] in
theorem unpack_pack {T:Type*}(v:(R→T)×(J→T)):unpack e (pack e v)=v:=by
  ext <;> simp [unpack,pack]
omit [Fintype R] [Fintype J] in
theorem pack_unpack {T:Type*}(z:Fin d→T):pack e (unpack e z)=z:=by
  funext i;obtain ⟨j,rfl⟩:=e.surjective i;cases j <;> simp [unpack,pack]
def packLinear:((R→ℝ)×(J→ℝ))→ₗ[ℝ](Fin d→ℝ) where
  toFun:=pack e
  map_add' u v:=by funext i;obtain ⟨j,rfl⟩:=e.surjective i;cases j <;> simp [pack]
  map_smul' c u:=by funext i;obtain ⟨j,rfl⟩:=e.surjective i;cases j <;> simp [pack]
noncomputable def packMeas:((R→ℝ)×(J→ℝ))≃ᵐ(Fin d→ℝ):=
  (MeasurableEquiv.sumPiEquivProdPi (fun _:R⊕J=>ℝ)).symm.trans (MeasurableEquiv.piCongrLeft (fun _:Fin d=>ℝ) e)
omit [Fintype R] [Fintype J] in
theorem pack_meas_eq:⇑(packMeas e)=pack e:=by
  funext v i
  change (Equiv.piCongrLeft (fun _:Fin d=>ℝ) e _ i)=_
  rw [Equiv.piCongrLeft_apply_eq_cast]
  obtain ⟨j,rfl⟩:=e.surjective i;cases j <;> simp [pack] <;> rfl
theorem pack_volume (P:Set ((R→ℝ)×(J→ℝ))):volume.real (pack e '' P)=volume.real P:=by
  have H:MeasurePreserving (packMeas e):=by
    unfold packMeas;exact (volume_measurePreserving_piCongrLeft (fun _:Fin d=>ℝ) e).comp (volume_measurePreserving_sumPiEquivProdPi_symm (fun _:R⊕J=>ℝ))
  rw [←pack_meas_eq]
  have Z:=H.measure_preimage_equiv (packMeas e '' P)
  rw [Set.preimage_image_eq _ (packMeas e).injective] at Z
  exact congrArg ENNReal.toReal Z.symm
omit [Fintype R] [Fintype J] in
theorem pack_cast (v:(R→ℤ)×(J→ℤ)):castPoint (pack e v)=pack e (zpair v):=by
  funext i;obtain ⟨j,rfl⟩:=e.surjective i;cases j <;> simp [castPoint,pack,zpair,zcast]
omit [Fintype R] [Fintype J] in
theorem pack_poly (P:Set ((R→ℝ)×(J→ℝ)))(h:latticePolytope P):
    ∃S:Finset (ZVec d),vertexHull S=pack e '' P:=by
  classical
  obtain ⟨V,rfl⟩:=h
  refine ⟨V.image (pack e),?_⟩
  rw [vertexHull,Finset.coe_image,Set.image_image]
  change _=(packLinear e) '' convexHull ℝ _
  rw [LinearMap.image_convexHull,Set.image_image]
  congr 1;congr 1;funext x;exact pack_cast e x
omit [Fintype R] [Fintype J] in
theorem pack_counts (P:Set ((R→ℝ)×(J→ℝ)))(m:ℕ):
    Nat.card (latticePoints ((m:ℝ) • (pack e '' P)))=integerCount P m:=by
  change Nat.card (latticePoints ((m:ℝ) • ((packLinear e) '' P)))=_
  rw [smul_image_linear]
  let C:=(m:ℝ) • P
  apply Nat.card_congr
  exact {
    toFun:=fun z=>⟨unpack e z.val,by
      obtain ⟨p,hp,eq⟩:=z.property
      change pack e p=castPoint z.val at eq
      have E:zpair (unpack e z.val)=p:=by
        apply (Function.LeftInverse.injective (unpack_pack (T:=ℝ) e))
        rw [←pack_cast,pack_unpack,eq]
      change zpair (unpack e z.val)∈C
      rwa [E]⟩
    invFun:=fun p=>⟨pack e p.val,⟨zpair p.val,p.property,(pack_cast e _).symm⟩⟩
    left_inv:=fun z=>Subtype.ext (pack_unpack e z.val)
    right_inv:=fun p=>Subtype.ext (unpack_pack e p.val) }
theorem pack_hstar (P:Set ((R→ℝ)×(J→ℝ)))(j:ℕ):
    standardHStar (pack e '' P) j=normalizedHStar P j:=by
  have card:Fintype.card (Fin d)=Fintype.card R+Fintype.card J:=by simpa using Fintype.card_congr e.symm
  simp only [standardHStar,normalizedHStar,pack_counts,pack_volume,card]
#print axioms pack_hstar
end EhrhartCluster
