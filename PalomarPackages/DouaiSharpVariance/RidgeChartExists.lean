module
public import RidgeCellVolume

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

noncomputable def dimEquiv (k:ℕ) : Fin (k+2)≃Dim k :=
  Fintype.equivOfCardEq (by simp [Dim,Coord,Fintype.card_sum])

noncomputable def reindexZ (u:L k) : Fin (k+2)→ℤ:=fun j=>u (dimEquiv k j)
noncomputable def reindexR (x:RV (Dim k)) : Fin (k+2)→ℝ:=fun j=>x (dimEquiv k j)

theorem reindex_dotI (u x:L k) :
    dotProduct (reindexZ u) (reindexZ x)=dotI u x := by
  unfold dotProduct dotI reindexZ
  exact (dimEquiv k).sum_comp (fun i=>u i*x i)

theorem reindex_scalar (u:L k) (x:RV (Dim k)) :
    dotProduct (fun i=>(reindexZ u i:ℝ)) (reindexR x)=scalar (castVec u) x := by
  unfold dotProduct reindexZ reindexR scalar castVec
  exact (dimEquiv k).sum_comp (fun i=>(u i:ℝ)*x i)

theorem reindex_length (u z:L k) :
    DouaiSharp.latticeLength (reindexZ u) (reindexZ z)=dualLength u z := by
  unfold DouaiSharp.latticeLength dualLength
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro i _
    obtain ⟨j,rfl⟩:=(dimEquiv k).surjective i
    exact Finset.gcd_dvd (mem_univ j)
  · apply Finset.dvd_gcd
    intro j _
    exact Finset.gcd_dvd (mem_univ (dimEquiv k j))

/-- Actual saturated measured ridge chart for every adjacent pair of
integral supporting normals. No basis-existence assumption is used. -/
theorem ridgeChart_exists (u z p:L k) (hne:u≠z)
    (hu:dotI u p=1) (hz:dotI z p=1) : Nonempty (RidgeChart u z) := by
  have hne':reindexZ u≠reindexZ z := by
    intro he;apply hne;funext i
    obtain ⟨j,rfl⟩:=(dimEquiv k).surjective i
    exact congrFun he j
  obtain ⟨e,he,hvolume⟩:=exists_measured_ridge_chart (reindexZ u) (reindexZ z) (reindexZ p) hne'
    ((reindex_dotI u p).trans hu) ((reindex_dotI z p).trans hz)
  let IZ : L k≃ₗ[ℤ](Fin (k+2)→ℤ):=LinearEquiv.funCongrLeft ℤ ℤ (dimEquiv k)
  let IR : RV (Dim k)≃ₗ[ℝ](Fin (k+2)→ℝ):=LinearEquiv.funCongrLeft ℝ ℝ (dimEquiv k)
  let I:=IZ.trans e
  let E:=IR.trans (productRealExtend e)
  have hcompat:∀ x:L k,E (castVec x)=
    (((I x).1:ℝ),((I x).2.1:ℝ),fun i=>((I x).2.2 i:ℝ)) := by
    intro x
    change productRealExtend e (fun j=>(IZ x j:ℝ))=_
    exact productRealExtend_cast e (IZ x)
  have hfirst:∀ x:RV (Dim k),(E x).1=scalar (castVec u) x := by
    intro x
    have h:=(he (IR x)).1
    change (E x).1=dotProduct (fun i=>(reindexZ u i:ℝ)) (reindexR x) at h
    rwa [reindex_scalar] at h
  have hsecond:∀ x:RV (Dim k),scalar (castVec z) x=(E x).1-(dualLength u z:ℝ)*(E x).2.1 := by
    intro x
    have h:=(he (IR x)).2
    change (E x).1-(DouaiSharp.latticeLength (reindexZ u) (reindexZ z):ℝ)*(E x).2.1=
      dotProduct (fun i=>(reindexZ z i:ℝ)) (reindexR x) at h
    rw [reindex_scalar,reindex_length] at h
    exact h.symm
  refine ⟨⟨I,E,hcompat,?_,?_,hfirst,hsecond⟩⟩
  · intro x
    have h:=hfirst (castVec x)
    rw [hcompat,←cast_dotI] at h
    change ((I x).1:ℝ)=(dotI u x:ℝ) at h
    exact_mod_cast h
  · intro x
    have h:=hsecond (castVec x)
    rw [hcompat,←cast_dotI] at h
    change (dotI z x:ℝ)=((I x).1:ℝ)-(dualLength u z:ℝ)*((I x).2.1:ℝ) at h
    exact_mod_cast h

#print axioms ridgeChart_exists
end DouaiBarycentric


