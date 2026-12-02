module
public import RayleighBilinear
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
namespace BinaryTwoClub
open Matrix
open scoped BigOperators

variable {K I:Type*} [CommRing K] [Fintype I] [DecidableEq I]

def blockVal (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) I K)
    (C:Matrix I (Fin 2) K) (D:Matrix I I K) (x y:K):K :=
  (fromBlocks (A+diagonal ![x,y]) B C D).det

def crossVal (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) I K)
    (C:Matrix I (Fin 2) K) (D:Matrix I I K) (i j:Fin 2):K :=
  (fromBlocks (Matrix.of fun _ _:Fin 1=>A i j)
    (Matrix.of fun (_:Fin 1) k=>B i k) (Matrix.of fun k (_:Fin 1)=>C k j) D).det

def blockDelta (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) I K)
    (C:Matrix I (Fin 2) K) (D:Matrix I I K):K :=
  let f:=blockVal A B C D
  (f 1 0-f 0 0)*(f 0 1-f 0 0)- f 0 0*(f 1 1-f 1 0-f 0 1+f 0 0)

theorem blockVal_schur (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) I K)
    (C:Matrix I (Fin 2) K) (D:Matrix I I K)[Invertible D](x y:K) :
    blockVal A B C D x y =
      let M:=A-B*⅟D*C
      D.det*((M 0 0+x)*(M 1 1+y)-M 0 1*M 1 0) := by
  rw [blockVal,det_fromBlocks₂₂,det_fin_two]
  simp
  ring

theorem crossVal_schur (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) I K)
    (C:Matrix I (Fin 2) K) (D:Matrix I I K)[Invertible D](i j:Fin 2) :
    crossVal A B C D i j=D.det*(A-B*⅟D*C) i j := by
  rw [crossVal,det_fromBlocks₂₂]
  congr 1
  rw [det_unique]
  simp [Matrix.mul_apply]

theorem rayleigh_inv (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) I K)
    (C:Matrix I (Fin 2) K) (D:Matrix I I K)[Invertible D]:
    blockDelta A B C D=crossVal A B C D 0 1*crossVal A B C D 1 0 := by
  unfold blockDelta
  simp only [blockVal_schur,crossVal_schur]
  ring

variable {L:Type*} [CommRing L]

theorem map_fromBlocks' {m n:Type*}(f:K→+*L)
    (A:Matrix m m K) (B:Matrix m n K) (C:Matrix n m K) (D:Matrix n n K):
    (fromBlocks A B C D).map f=fromBlocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem map_blockVal (f:K→+*L) (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) I K)
    (C:Matrix I (Fin 2) K) (D:Matrix I I K) (x y:K):
    f (blockVal A B C D x y)=blockVal (A.map f) (B.map f) (C.map f) (D.map f) (f x) (f y) := by
  rw [blockVal,blockVal,RingHom.map_det,RingHom.mapMatrix_apply,map_fromBlocks']
  have ht : (A+diagonal (![x,y]:Fin 2→K)).map f = (A.map f)+diagonal ![f x,f y] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [ht]

theorem map_crossVal (f:K→+*L) (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) I K)
    (C:Matrix I (Fin 2) K) (D:Matrix I I K) (i j:Fin 2):
    f (crossVal A B C D i j)=crossVal (A.map f) (B.map f) (C.map f) (D.map f) i j := by
  rw [crossVal,crossVal,RingHom.map_det,RingHom.mapMatrix_apply,map_fromBlocks']
  rfl

theorem map_blockDelta (f:K→+*L) (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) I K)
    (C:Matrix I (Fin 2) K) (D:Matrix I I K):
    f (blockDelta A B C D)=blockDelta (A.map f) (B.map f) (C.map f) (D.map f) := by
  simp [blockDelta,map_blockVal]

section Field
variable {F:Type*} [Field F]
open Polynomial

theorem rayleigh_general (A:Matrix (Fin 2) (Fin 2) F) (B:Matrix (Fin 2) I F)
    (C₀:Matrix I (Fin 2) F) (D:Matrix I I F):
    blockDelta A B C₀ D=crossVal A B C₀ D 0 1*crossVal A B C₀ D 1 0 := by
  let T:=FractionRing F[X]
  let φ:F[X]→+*T:=algebraMap F[X] T
  let A':Matrix (Fin 2) (Fin 2) F[X]:=A.map Polynomial.C
  let B':Matrix (Fin 2) I F[X]:=B.map Polynomial.C
  let C':Matrix I (Fin 2) F[X]:=C₀.map Polynomial.C
  let D':Matrix I I F[X]:=charmatrix (-D)
  have hdet:D'.det≠0:=(-D).charpoly_monic.ne_zero
  have hdet' : (D'.map φ).det≠0 := by
    change (φ.mapMatrix D').det≠0
    rw [←RingHom.map_det]
    exact fun h=>hdet ((IsFractionRing.injective F[X] T) (h.trans (map_zero _).symm))
  let _inst : Invertible (D'.map φ) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hdet')
  have hh:=rayleigh_inv (A'.map φ) (B'.map φ) (C'.map φ) (D'.map φ)
  have hp : blockDelta A' B' C' D' = crossVal A' B' C' D' 0 1*crossVal A' B' C' D' 1 0 := by
    apply IsFractionRing.injective F[X] T
    change φ _=φ _
    simpa [map_blockDelta,map_crossVal] using hh
  let ψ:F[X]→+*F:=Polynomial.evalRingHom 0
  have hA:A'.map ψ=A:=by ext i j; simp [A',ψ]
  have hB:B'.map ψ=B:=by ext i j; simp [B',ψ]
  have hC:C'.map ψ=C₀:=by ext i j; simp [C',ψ]
  have hD:D'.map ψ=D:=by
    ext i j
    simp [D',ψ,charmatrix_apply,diagonal_apply]
    split <;> simp
  have hf:=congrArg ψ hp
  simpa [map_blockDelta,map_crossVal,hA,hB,hC,hD] using hf

end Field

#print axioms rayleigh_general
end BinaryTwoClub
