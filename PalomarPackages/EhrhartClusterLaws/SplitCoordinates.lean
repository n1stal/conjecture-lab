module
public import RawRoundedVertices
@[expose] public section
open Set Finset MeasureTheory EhrhartCluster
open scoped Pointwise
namespace BraunQuestion
variable {r k d:ℕ} {J:Type} [Fintype J]
def splitEquiv (e:J≃Fin k⊕Unit):
    Fin r⊕J ≃ Fin (r+k)⊕Unit :=
  ((Equiv.sumCongr (Equiv.refl (Fin r)) e).trans
    (Equiv.sumAssoc (Fin r) (Fin k) Unit).symm).trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl Unit))
def splitPair (e:J≃Fin k⊕Unit) {T:Type*} (v:(Fin r→T)×(J→T)):(Fin (r+k)→T)×(Unit→T):=
   (fun i=>Sum.elim v.1 (fun j=>v.2 (e.symm (.inl j))) (finSumFinEquiv.symm i),
      fun j=>v.2 (e.symm (.inr j)))
omit [Fintype J] in
theorem splitPair_eq (e:J≃Fin k⊕Unit)(f:Fin (r+k)⊕Unit≃Fin d){T:Type*}(v:(Fin r→T)×(J→T)):
    splitPair e v=unpack f (pack ((splitEquiv e).trans f) v):=by
  apply Prod.ext
  · funext i
    obtain ⟨j,rfl⟩:=finSumFinEquiv.surjective i
    cases j <;> simp [splitPair,unpack,pack,splitEquiv]
  · funext u
    simp [splitPair,unpack,pack,splitEquiv]
omit [Fintype J] in
theorem splitPair_left (e:J≃Fin k⊕Unit){T:Type*}(v:(Fin r→T)×(J→T))(i:Fin r):
    (splitPair e v).1 (finSumFinEquiv (Sum.inl i))=v.1 i :=by simp [splitPair]
omit [Fintype J] in
theorem splitPair_right (e:J≃Fin k⊕Unit){T:Type*}(v:(Fin r→T)×(J→T))(i:Fin k):
    (splitPair e v).1 (finSumFinEquiv (Sum.inr i))=v.2 (e.symm (.inl i)) :=by simp [splitPair]
theorem split_volume (e:J≃Fin k⊕Unit)(f:Fin (r+k)⊕Unit≃Fin d)(P:Set ((Fin r→ℝ)×(J→ℝ))):
    volume.real (splitPair e '' P)=volume.real P:=by
  simp only [show splitPair e = (unpack f) ∘ (pack ((splitEquiv e).trans f)) from funext (splitPair_eq e f)]
  change volume.real ((fun v=>unpack f (pack ((splitEquiv e).trans f) v)) '' P)=volume.real P
  rw [←Set.image_image (unpack f) (pack ((splitEquiv e).trans f)) P,unpack_volume,pack_volume]
omit [Fintype J] in
theorem split_counts (e:J≃Fin k⊕Unit)(f:Fin (r+k)⊕Unit≃Fin d)(P:Set ((Fin r→ℝ)×(J→ℝ)))(m:ℕ):
    integerCount (splitPair e '' P) m=integerCount P m:=by
  simp only [show splitPair e = (unpack f) ∘ (pack ((splitEquiv e).trans f)) from funext (splitPair_eq e f)]
  change integerCount ((fun v=>unpack f (pack ((splitEquiv e).trans f) v)) '' P) m=integerCount P m
  rw [←Set.image_image (unpack f) (pack ((splitEquiv e).trans f)) P,unpack_counts,pack_counts]
omit [Fintype J] in
theorem split_lattice (e:J≃Fin k⊕Unit)(V:Finset ((Fin r→ℤ)×(J→ℤ))):
    splitPair e '' convexHull ℝ (zpair '' (V:Set _)) =
       convexHull ℝ (zpair '' ((V.image (splitPair e)):Set ((Fin (r+k)→ℤ)×(Unit→ℤ)))) :=by
  classical
  let L:((Fin r→ℝ)×(J→ℝ))→ₗ[ℝ]((Fin (r+k)→ℝ)×(Unit→ℝ)):=
    {toFun:=splitPair e,map_add':=by
       intro a b;apply Prod.ext
       · funext i;obtain ⟨x,rfl⟩:=finSumFinEquiv.surjective i;cases x <;> simp [splitPair]
       · rfl
     map_smul':=by
       intro c a;apply Prod.ext
       · funext i;obtain ⟨x,rfl⟩:=finSumFinEquiv.surjective i;cases x <;> simp [splitPair]
       · rfl}
  change L '' _ = _
  rw [LinearMap.image_convexHull,Finset.coe_image,Set.image_image,Set.image_image]
  congr 1
  congr 1
  funext v
  apply Prod.ext
  · funext i
    obtain ⟨x,rfl⟩:=finSumFinEquiv.surjective i
    cases x <;> simp [L,splitPair,zpair,zcast]
  · rfl
end BraunQuestion
