module
public import GeneralRayleigh
public import RayleighCofactorGrid

@[expose] public section
namespace BinaryTwoClub
open Matrix
open scoped BigOperators

variable {K J:Type*} [Field K] [Fintype J] [DecidableEq J]

theorem det_add_diag_single {I:Type*} [Fintype I] [DecidableEq I]
    (M:Matrix I I K) (i:I) (x:K):
    (M+diagonal (Pi.single i x)).det =
      M.det+x*(M.updateRow i (Pi.single i 1)).det := by
  have he : M+diagonal (Pi.single i x)=M.updateRow i (M i+x•Pi.single i 1) := by
    ext j k
    by_cases hj:j=i
    · subst j
      by_cases hk:k=i
      · subst k; simp
      · simp [hk,Ne.symm hk]
    · by_cases hk:k=j <;> simp [diagonal_apply,hj,hk]
  rw [he,det_updateRow_add,det_updateRow_smul,updateRow_eq_self]

def addFree (D:Matrix (Fin 3⊕J) (Fin 3⊕J) K) (d:Fin 3→K) :=
  D+diagonal (Sum.elim d (fun _=>0))

def crossMatrix (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) (Fin 3⊕J) K)
    (C:Matrix (Fin 3⊕J) (Fin 2) K) (D:Matrix (Fin 3⊕J) (Fin 3⊕J) K) (i j:Fin 2) :
    Matrix (Fin 1⊕(Fin 3⊕J)) (Fin 1⊕(Fin 3⊕J)) K :=
  fromBlocks (Matrix.of fun _ _:Fin 1=>A i j)
    (Matrix.of fun (_:Fin 1) k=>B i k) (Matrix.of fun k (_:Fin 1)=>C k j) D

omit [Fintype J] in
theorem crossMatrix_update (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) (Fin 3⊕J) K)
    (C:Matrix (Fin 3⊕J) (Fin 2) K) (D:Matrix (Fin 3⊕J) (Fin 3⊕J) K) (i j:Fin 2)
    (p:Fin 3) (d:Fin 3→K) (x:K):
    crossMatrix A B C (addFree D (Function.update d p x)) i j =
      crossMatrix A B C (addFree D (Function.update d p 0)) i j +
        diagonal (Pi.single (Sum.inr (Sum.inl p)) x) := by
  ext s t
  rcases s with s|s <;> rcases t with t|t
  · simp [crossMatrix,diagonal_apply]
  · simp [crossMatrix]
  · simp [crossMatrix]
  · change D s t + diagonal (Sum.elim (Function.update d p x) (fun _=>0)) s t =
      D s t + diagonal (Sum.elim (Function.update d p 0) (fun _=>0)) s t +
        diagonal (Pi.single (M:=fun _:Fin 1⊕(Fin 3⊕J)=>K) (Sum.inr (Sum.inl p)) x) (Sum.inr s) (Sum.inr t)
    rw [diagonal_apply,diagonal_apply,diagonal_apply]
    by_cases he:s=t
    · subst t
      simp only [ite_true]
      rcases s with s|s
      · change D (Sum.inl s) (Sum.inl s)+Function.update d p x s =
          D (Sum.inl s) (Sum.inl s)+Function.update d p 0 s +
            Pi.single (M:=fun _:Fin 1⊕(Fin 3⊕J)=>K) (Sum.inr (Sum.inl p)) x (Sum.inr (Sum.inl s))
        by_cases hp:s=p
        · subst s; simp
        · simp [hp]
      · change D (Sum.inr s) (Sum.inr s)+0 =
          D (Sum.inr s) (Sum.inr s)+0 +
            Pi.single (M:=fun _:Fin 1⊕(Fin 3⊕J)=>K) (Sum.inr (Sum.inl p)) x (Sum.inr (Sum.inr s))
        simp
    · have hn : (Sum.inr s:Fin 1⊕(Fin 3⊕J))≠Sum.inr t := fun h=>he (Sum.inr.inj h)
      rw [ite_eq_right he,ite_eq_right he,ite_eq_right hn,add_zero,add_zero]

theorem crossVal_gen_affine (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) (Fin 3⊕J) K)
    (C:Matrix (Fin 3⊕J) (Fin 2) K) (D:Matrix (Fin 3⊕J) (Fin 3⊕J) K) (i j:Fin 2)
    (p:Fin 3) (d:Fin 3→K) (x y α β:K) (h:α+β=1):
    crossVal A B C (addFree D (Function.update d p (α*x+β*y))) i j =
      α*crossVal A B C (addFree D (Function.update d p x)) i j+
      β*crossVal A B C (addFree D (Function.update d p y)) i j := by
  change (crossMatrix A B C (addFree D (Function.update d p (α*x+β*y))) i j).det=
    α*(crossMatrix A B C (addFree D (Function.update d p x)) i j).det+
    β*(crossMatrix A B C (addFree D (Function.update d p y)) i j).det
  rw [crossMatrix_update A B C D i j p d (α*x+β*y),
    crossMatrix_update A B C D i j p d x,crossMatrix_update A B C D i j p d y]
  simp only [det_add_diag_single]
  calc
    _ = (α+β)*(crossMatrix A B C (addFree D (Function.update d p 0)) i j).det +
      (α*x+β*y)*((crossMatrix A B C (addFree D (Function.update d p 0)) i j).updateRow
        (Sum.inr (Sum.inl p)) (Pi.single (Sum.inr (Sum.inl p)) 1)).det := by rw [h,one_mul]
    _ = _ := by ring

def generalGridCross (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) (Fin 3⊕J) K)
    (C:Matrix (Fin 3⊕J) (Fin 2) K) (D:Matrix (Fin 3⊕J) (Fin 3⊕J) K)
    (a:Fin 3→Fin 5→K) (i j:Fin 2) (r s t:Fin 3):K :=
  crossVal A B C (addFree D (gridValues a r s t)) i j

theorem generalGridCross_affine (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) (Fin 3⊕J) K)
    (C:Matrix (Fin 3⊕J) (Fin 2) K) (D:Matrix (Fin 3⊕J) (Fin 3⊕J) K)
    (a:Fin 3→Fin 5→K) (i j:Fin 2) (ha:∀i,Function.Injective (fun r=>a r i)):
    GridAffine (generalGridCross A B C D a i j) (interpA a) (interpB a) := by
  constructor
  · intro s t
    have hs:=interp_spec a ha 0
    have hh:=crossVal_gen_affine A B C D i j 0 (gridValues a 0 s t) (a 0 2) (a 1 2) (interpA a 0) (interpB a 0) hs.1
    have he : interpA a 0*a 0 2+interpB a 0*a 1 2=a 2 2 := hs.2
    rw [he] at hh
    have hu (r:Fin 3): Function.update (gridValues a 0 s t) 0 (a r 2)=gridValues a r s t := by
      funext q; fin_cases q <;> simp [gridValues,Function.update]
    simp_rw [hu] at hh
    exact hh
  · intro r t
    have hs:=interp_spec a ha 1
    have hh:=crossVal_gen_affine A B C D i j 1 (gridValues a r 0 t) (a 0 3) (a 1 3) (interpA a 1) (interpB a 1) hs.1
    have he : interpA a 1*a 0 3+interpB a 1*a 1 3=a 2 3 := hs.2
    rw [he] at hh
    have hu (s:Fin 3): Function.update (gridValues a r 0 t) 1 (a s 3)=gridValues a r s t := by
      funext q; fin_cases q <;> simp [gridValues,Function.update]
    simp_rw [hu] at hh
    exact hh
  · intro r s
    have hs:=interp_spec a ha 2
    have hh:=crossVal_gen_affine A B C D i j 2 (gridValues a r s 0) (a 0 4) (a 1 4) (interpA a 2) (interpB a 2) hs.1
    have he : interpA a 2*a 0 4+interpB a 2*a 1 4=a 2 4 := hs.2
    rw [he] at hh
    have hu (t:Fin 3): Function.update (gridValues a r s 0) 2 (a t 4)=gridValues a r s t := by
      funext q; fin_cases q <;> simp [gridValues,Function.update]
    simp_rw [hu] at hh
    exact hh

#print axioms generalGridCross_affine
end BinaryTwoClub
