module
public import TileCountLimit
@[expose] public section
open Set Matrix Module Finset MeasureTheory
namespace EhrhartCluster
variable {J:Type*} [Fintype J]
noncomputable def tileAddress (v:J→ℝ):J→ℤ:=fun j=>⌈v j⌉-1
omit [Fintype J] in
theorem tile_address_iff (v:J→ℝ)(a:J→ℤ):v∈boxIoc (zcast a) ↔ tileAddress v=a:=by
  constructor
  · intro h
    funext j
    have e:⌈v j⌉=a j+1:=Int.ceil_eq_iff.mpr (by simpa [zcast] using h j)
    simp [tileAddress,e]
  · intro h j
    have e:⌈v j⌉=a j+1:=by have H:=congrFun h j;change ⌈v j⌉-1=a j at H;omega
    simpa [zcast] using Int.ceil_eq_iff.mp e
theorem tile_address_finite (C:Set (J→ℝ))(cp:IsCompact C):(tileAddress '' C).Finite:=by
  classical
  obtain ⟨R,hR⟩:=cp.isBounded.exists_norm_le
  refine (Set.Finite.pi fun _:J=>Set.finite_Icc (⌈-R⌉-1) (⌈R⌉-1)).subset ?_
  rintro _ ⟨x,hx,rfl⟩ j _
  have B:|x j|≤R:=(norm_le_pi_norm x j).trans (hR x hx)
  obtain ⟨l,h⟩:=abs_le.mp B
  exact ⟨sub_le_sub_right (Int.ceil_mono l) _,sub_le_sub_right (Int.ceil_mono h) _⟩
theorem tile_volume_sum (T:Finset (J→ℤ))(C:Set (J→ℝ))(cp:IsCompact C)
    (bound:∀x∈C,tileAddress x∈T):
    (∑t∈T,volume.real (C∩boxIoc (zcast t)))=volume.real C:=by
  have E:(⋃t∈T,C∩boxIoc (zcast t))=C:=by
    ext x;constructor
    · simp only [Set.mem_iUnion,Set.mem_inter_iff]
      rintro ⟨_,_,h,_⟩;exact h
    · intro h
      exact mem_iUnion.mpr ⟨tileAddress x,mem_iUnion.mpr ⟨bound x h,h,(tile_address_iff _ _).mpr rfl⟩⟩
  rw [←measureReal_biUnion_finset (μ:=volume) (s:=T) (f:=fun t=>C∩boxIoc (zcast t)) (by
    intro i _ j _ ij
    exact Set.disjoint_left.mpr (fun x xi xj=>ij (((tile_address_iff _ _).mp xi.2).symm.trans ((tile_address_iff _ _).mp xj.2))))
    (fun t _=>cp.measurableSet.inter (MeasurableSet.univ_pi' fun _=>measurableSet_Ioc))
    (fun t _=>ne_top_of_le_ne_top cp.measure_ne_top (measure_mono inter_subset_left)),E]
#print axioms tile_volume_sum
end EhrhartCluster
