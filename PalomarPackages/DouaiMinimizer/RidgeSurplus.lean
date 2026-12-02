module
public import ResidualRidge
public import RidgeQuantFinal
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset Matrix
noncomputable section
variable {n:ℕ}

lemma ridge_length_symm (u v:Fin n→ℤ) : latticeLength u v=latticeLength v u := by
  unfold latticeLength
  congr 1
  funext j
  rw [←Int.natAbs_neg]
  congr 1
  ring

lemma excessKernel_symm (u v:Fin n→ℤ) : excessKernel u v=excessKernel v u := by
  unfold excessKernel
  rw [ridge_length_symm u v]
  by_cases h:parityClass u=parityClass v
  · rw [ite_eq_left h,ite_eq_left h.symm]
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

lemma edgeSurplus_pair_terms (A:Finset (Fin n→ℤ)) (M:(Fin n→ℤ)→(Fin n→ℤ)→ℝ)
    (hm:∀u∈A,∀v∈A,u≠v→0≤M u v) (u v:Fin n→ℤ) (hu:u∈A) (hv:v∈A) (hn:u≠v) :
    M u v*excessKernel u v+M v u*excessKernel v u≤edgeSurplus A M := by
  classical
  let f:(Fin n→ℤ)×(Fin n→ℤ)→ℝ:=fun p=>if p.1=p.2 then 0 else M p.1 p.2*excessKernel p.1 p.2
  let E:Finset ((Fin n→ℤ)×(Fin n→ℤ)):={(u,v),(v,u)}
  have hsub:E⊆A×ˢA:=by
    intro p hp
    simp only [E,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> exact mem_product.mpr (by tauto)
  have h0:∀p∈A×ˢA,0≤f p:=by
    intro p hp
    by_cases h:p.1=p.2
    · simp [f,h]
    · have hp':=mem_product.mp hp
      simp [f,h,mul_nonneg (hm _ hp'.1 _ hp'.2 h) (excessKernel_nonneg h)]
  have hle:=sum_le_sum_of_subset_of_nonneg hsub (fun p hp _=>h0 p hp)
  have hE:(∑ p∈E,f p)=M u v*excessKernel u v+M v u*excessKernel v u:=by
    unfold E
    rw [sum_insert (by simp [Prod.mk.injEq,hn]),sum_singleton]
    simp [f,hn,Ne.symm hn]
  rw [hE] at hle
  unfold edgeSurplus
  rw [←Finset.sum_product']
  exact hle

lemma edgeSurplus_two_pair_terms (A:Finset (Fin n→ℤ)) (M:(Fin n→ℤ)→(Fin n→ℤ)→ℝ)
    (hm:∀u∈A,∀v∈A,u≠v→0≤M u v)
    (u v w:Fin n→ℤ) (hu:u∈A) (hv:v∈A) (hw:w∈A) (huv:u≠v) (huw:u≠w) (hvw:v≠w) :
    M u v*excessKernel u v+M v u*excessKernel v u+
      M u w*excessKernel u w+M w u*excessKernel w u≤edgeSurplus A M := by
  classical
  let f:(Fin n→ℤ)×(Fin n→ℤ)→ℝ:=fun p=>if p.1=p.2 then 0 else M p.1 p.2*excessKernel p.1 p.2
  let E:Finset ((Fin n→ℤ)×(Fin n→ℤ)):={(u,v),(v,u),(u,w),(w,u)}
  have hsub:E⊆A×ˢA:=by
    intro p hp
    simp only [E,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact mem_product.mpr (by tauto)
  have h0:∀p∈A×ˢA,0≤f p:=by
    intro p hp
    by_cases h:p.1=p.2
    · simp [f,h]
    · have hp':=mem_product.mp hp
      simp [f,h,mul_nonneg (hm _ hp'.1 _ hp'.2 h) (excessKernel_nonneg h)]
  have hle:=sum_le_sum_of_subset_of_nonneg hsub (fun p hp _=>h0 p hp)
  have hE:(∑ p∈E,f p)=M u v*excessKernel u v+M v u*excessKernel v u+
      M u w*excessKernel u w+M w u*excessKernel w u:=by
    unfold E
    rw [sum_insert (by simp [Prod.mk.injEq,huv,huw,hvw]),
      sum_insert (by simp [Prod.mk.injEq,huw,hvw]),
      sum_insert (by simp [Prod.mk.injEq,huw]),sum_singleton]
    simp only [f,huv,huw,Ne.symm huv,Ne.symm huw,ite_false]
    ring
  rw [hE] at hle
  unfold edgeSurplus
  rw [←Finset.sum_product']
  exact hle

lemma ridge_pair_ratio (M:(Fin n→ℤ)→(Fin n→ℤ)→ℝ)
    (u v:Fin n→ℤ) (V:ℝ) (hV:0<V)
    (hn:2≤latticeLength u v) (hm:0≤M u v) (hvol:1≤M u v*(latticeLength u v:ℝ)*V) :
    ((latticeLength u v:ℝ)^2-2)/((latticeLength u v:ℝ)*V)≤M u v*excessKernel u v := by
  let L:ℝ:=latticeLength u v
  have hL:2≤L:=by dsimp [L]; exact_mod_cast hn
  have hpos:0<L*V:=mul_pos (by linarith) hV
  have hM:1/(L*V)≤M u v:= (div_le_iff₀ hpos).mpr (by dsimp [L]; simpa [mul_assoc] using hvol)
  have hnn:0≤L^2-2:=by nlinarith [sq_nonneg (L-2)]
  have h1:=mul_le_mul_of_nonneg_right hM hnn
  have h2:=mul_le_mul_of_nonneg_left (excessKernel_lb u v) hm
  change (L^2-2)/(L*V)≤_
  calc
    _=(1/(L*V))*(L^2-2):=by ring
    _≤M u v*(L^2-2):=h1
    _≤_:=h2

theorem edgeSurplus_one_ridge (A:Finset (Fin n→ℤ)) (M:(Fin n→ℤ)→(Fin n→ℤ)→ℝ)
    (hm:∀u∈A,∀v∈A,u≠v→0≤M u v) (hSym:∀u v,M u v=M v u)
    (u v:Fin n→ℤ) (hu:u∈A) (hv:v∈A) (hn:u≠v)
    (V:ℝ) (hV:0<V) (hL:2≤latticeLength u v)
    (hvol:1≤M u v*(latticeLength u v:ℝ)*V) :
    2*((latticeLength u v:ℝ)^2-2)/((latticeLength u v:ℝ)*V)≤edgeSurplus A M := by
  have h:=edgeSurplus_pair_terms A M hm u v hu hv hn
  rw [←hSym u v,←excessKernel_symm u v] at h
  have hratio:=ridge_pair_ratio M u v V hV hL (hm _ hu _ hv hn) hvol
  rw [mul_div_assoc]
  linarith

theorem edgeSurplus_two_ridges (A:Finset (Fin n→ℤ)) (M:(Fin n→ℤ)→(Fin n→ℤ)→ℝ)
    (hm:∀u∈A,∀v∈A,u≠v→0≤M u v) (hSym:∀u v,M u v=M v u)
    (u v w:Fin n→ℤ) (hu:u∈A) (hv:v∈A) (hw:w∈A) (huv:u≠v) (huw:u≠w) (hvw:v≠w)
    (V:ℝ) (hV:0<V) (hL1:2≤latticeLength u v) (hL2:3≤latticeLength u w)
    (hvol1:1≤M u v*(latticeLength u v:ℝ)*V) (hvol2:1≤M u w*(latticeLength u w:ℝ)*V) :
    (20:ℝ)/(3*V)≤edgeSurplus A M := by
  have h:=edgeSurplus_two_pair_terms A M hm u v w hu hv hw huv huw hvw
  rw [←hSym u v,←hSym u w,←excessKernel_symm u v,←excessKernel_symm u w] at h
  have hratio1:=ridge_pair_ratio M u v V hV hL1 (hm _ hu _ hv huv) hvol1
  have hratio2:=ridge_pair_ratio M u w V hV (by omega) (hm _ hu _ hw huw) hvol2
  let L1:ℝ:=latticeLength u v
  let L2:ℝ:=latticeLength u w
  have hL1R:2≤L1:=by dsimp [L1]; exact_mod_cast hL1
  have hL2R:3≤L2:=by dsimp [L2]; exact_mod_cast hL2
  have h1:1/V≤(L1^2-2)/(L1*V):=by
    have hp:0<L1*V:=mul_pos (by linarith) hV
    apply (le_div_iff₀ hp).mpr
    have he:1/V*(L1*V)=L1:=by field_simp
    rw [he]
    nlinarith [mul_nonneg (show 0≤L1-2 by linarith) (show 0≤L1+1 by linarith)]
  have h2:7/(3*V)≤(L2^2-2)/(L2*V):=by
    have hp:0<L2*V:=mul_pos (by linarith) hV
    apply (le_div_iff₀ hp).mpr
    have he:7/(3*V)*(L2*V)=7*L2/3:=by field_simp
    rw [he]
    nlinarith [mul_nonneg (show 0≤L2-3 by linarith) (show 0≤3*L2+2 by linarith)]
  have h1':1/V≤M u v*excessKernel u v:=h1.trans hratio1
  have h2':7/(3*V)≤M u w*excessKernel u w:=h2.trans hratio2
  have he:(20:ℝ)/(3*V)=2*(1/V)+2*(7/(3*V)):=by ring
  rw [he]
  linarith

#print axioms edgeSurplus_one_ridge
#print axioms edgeSurplus_two_ridges
end
end DouaiSharp
