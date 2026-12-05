module
public import SSUnifMiddleMass
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

theorem middle_actual_frame {k n : ℕ} {F : Finset (Finset ℕ)} (hF : AdmissibleK k n F)
    (hk : 2≤k) (hn : 4096≤n) (ha : n*n≤288*(apDir F 1).card) :
    ∃ u v : ℕ, 1≤u ∧ u<v ∧ v≤n ∧ n≤1024*u ∧ n≤1024*(n-v+1) ∧ Icc u v∈F := by
  classical
  have hp : 0<n*n := Nat.mul_pos (by omega) (by omega)
  have hp' : (apDir F 1).Nonempty := card_pos.mp (by omega)
  obtain ⟨c,_,_,hframe,_⟩:=unit_common_frame hF hk hp'
  by_contra hno
  let q:=n/1024
  let L:=(Icc 1 q).product (Icc 1 n)
  let R:=(Icc 1 n).product (Icc (n-q) n)
  let f:=fun p : ℕ×ℕ=>Icc p.1 p.2
  have hsub : apDir F 1⊆(L∪R).image f := by
    intro S hS
    obtain ⟨u,v,hu,huc,hcv,hvn,he⟩:=hframe S hS
    have huvn : u<v := by omega
    have hmem : Icc u v∈F := by rw [←he];exact (mem_filter.mp hS).1
    have hbad : u≤q ∨ n-q≤v := by
      by_contra hc
      apply hno
      exact ⟨u,v,hu,huvn,hvn,by dsimp [q] at hc;omega,by dsimp [q] at hc;omega,hmem⟩
    refine mem_image.mpr ⟨(u,v),?_,he.symm⟩
    rcases hbad with hl|hr
    · exact mem_union_left _ (mem_product.mpr ⟨mem_Icc.mpr ⟨hu,hl⟩,mem_Icc.mpr ⟨by omega,hvn⟩⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_Icc.mpr ⟨hu,by omega⟩,mem_Icc.mpr ⟨hr,hvn⟩⟩)
  have hlc : L.card=q*n := by
    calc L.card=(Icc 1 q).card*(Icc 1 n).card := Finset.card_product _ _
         _=q*n := by simp [Nat.card_Icc]
  have hrc : R.card=n*(q+1) := by
    calc R.card=(Icc 1 n).card*(Icc (n-q) n).card := Finset.card_product _ _
         _=n*(q+1) := by
           rw [Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel]
           congr 1;dsimp [q];omega
  have hbound := (card_le_card hsub).trans ((Finset.card_image_le).trans (card_union_le L R))
  rw [hlc,hrc] at hbound
  have hq : 1024*q≤n := by dsimp [q];omega
  have hh : 288*(2*q+1)<n := by omega
  have hh' := Nat.mul_lt_mul_of_pos_right hh (by omega : 0<n)
  nlinarith only [ha,hbound,hh']

end SimonovitsSos
