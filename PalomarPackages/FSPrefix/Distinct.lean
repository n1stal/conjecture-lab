module
public import Jets
public import Relation
@[expose] public section
open Finset
namespace FSPrefix
open scoped PowerSeries

theorem F_injective_same_count {L:ℕ} (m n:Fin L→ℕ)
    (hm:∀ i,0<m i) (hn:∀ i,0<n i)
    (hs:(∑ i,m i)=(∑ i,n i)) (hs3:3≤∑ i,m i)
    (hne:m≠n) : Fpoly m≠Fpoly n := by
  classical
  intro hf
  let D := univ.filter (fun i:Fin L=>m i≠n i)
  have hD : D.Nonempty := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let k:=D.min' hD
  have hkD : k∈D:=min'_mem _ _
  have hmk : m k≠n k:=(mem_filter.mp hkD).2
  have hlow (i:Fin L) (hi:i<k) : m i=n i := by
    by_contra h
    have hmem : i∈D:=mem_filter.mpr ⟨mem_univ _,h⟩
    exact (not_le.mpr hi) (min'_le _ _ hmem)
  let a:=lengthAt k.val
  let b:=a+2
  let u:PS:=y^a
  let Lp:PS:=∏ i∈univ.erase k,(A i.val)^(m i)
  let S:PS:=∑ i∈univ.erase k,PowerSeries.C (m i:ℚ)*y^(lengthAt i.val)*(A i.val)⁻¹
  let cm:PS:=PowerSeries.C (m k:ℚ)
  let cn:PS:=PowerSeries.C (n k:ℚ)
  let s:=∑ i,m i
  let r:PS:=1-y
  let B:PS:=g s-PowerSeries.C (s:ℚ)*y+r*S
  have ha:2≤a:=lengthAt_ge2 _
  have hb:b≤2*a:=by dsimp [b]; omega
  have hpj : Jet b (∏ i∈univ.erase k,(A i.val)^(m i))
      (∏ i∈univ.erase k,(A i.val)^(n i)) := by
    apply jet_prod
    intro i hi
    have hik:= (mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hik with h|h
    · rw [hlow i h]; exact jet_refl _ _
    · have hgap : b≤lengthAt i.val:=lengthAt_gap (show k.val < i.val from h)
      exact jet_trans (A_pow_high _ _ _ hgap) (jet_symm (A_pow_high _ _ _ hgap))
  have htj : Jet b (∑ i∈univ.erase k,PowerSeries.C (m i:ℚ)*y^(lengthAt i.val)*(A i.val)⁻¹)
      (∑ i∈univ.erase k,PowerSeries.C (n i:ℚ)*y^(lengthAt i.val)*(A i.val)⁻¹) := by
    apply jet_sum
    intro i hi
    have hik:=(mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hik with h|h
    · rw [hlow i h]; exact jet_refl _ _
    · have hgap : b≤lengthAt i.val:=lengthAt_gap (show k.val < i.val from h)
      exact jet_trans (T_high _ _ _ hgap) (jet_symm (T_high _ _ _ hgap))
  have hUm : Jet b (U m) (Lp*(1-cm*u)) := by
    unfold U
    rw [←prod_erase_mul _ _ (mem_univ k)]
    exact jet_mul (jet_refl _ _) (A_pow_linear b k.val (m k) hb)
  have hUn : Jet b (U n) (Lp*(1-cn*u)) := by
    unfold U
    rw [←prod_erase_mul _ _ (mem_univ k)]
    exact jet_mul (jet_symm hpj) (A_pow_linear b k.val (n k) hb)
  have hTm : Jet b (T m) (S+cm*u) := by
    unfold T
    rw [←sum_erase_add _ _ (mem_univ k)]
    exact jet_add (jet_refl _ _) (T_linear b k.val (m k) hb)
  have hTn : Jet b (T n) (S+cn*u) := by
    unfold T
    rw [←sum_erase_add _ _ (mem_univ k)]
    exact jet_add (jet_symm htj) (T_linear b k.val (n k) hb)
  have hHm : Jet b (H m) (Lp*(1-cm*u)*(B+r*cm*u)) := by
    unfold H
    have hj := jet_mul hUm (jet_add (jet_refl b (g s-PowerSeries.C (s:ℚ)*y))
      (jet_mul (jet_refl b r) hTm))
    convert hj using 1
    unfold B
    ring
  have hHn : Jet b (H n) (Lp*(1-cn*u)*(B+r*cn*u)) := by
    unfold H
    rw [←hs]
    have hj := jet_mul hUn (jet_add (jet_refl b (g s-PowerSeries.C (s:ℚ)*y))
      (jet_mul (jet_refl b r) hTn))
    convert hj using 1
    unfold B
    ring
  have heq:H m=H n := by
    rw [←shift_F m hm (by omega),←shift_F n hn (by omega),hs,hf]
  have hj := jet_trans (jet_symm hHm) (heq ▸ hHn)
  have hcoef : PowerSeries.coeff (a+1)
      (Lp*(1-cm*u)*(B+r*cm*u)-Lp*(1-cn*u)*(B+r*cn*u))=0 := by
    rw [map_sub,hj (a+1) (by dsimp [b]; omega),sub_self]
  have hdiff : Lp*(1-cm*u)*(B+r*cm*u)-Lp*(1-cn*u)*(B+r*cn*u)
      = y^a*((cm-cn)*Lp*(r-B))-y^(2*a)*((cm^2-cn^2)*Lp*r) := by
    dsimp [u]
    rw [show 2*a=a+a by omega,pow_add]
    ring
  rw [hdiff,map_sub] at hcoef
  have hzero : PowerSeries.coeff (a+1) (y^(2*a)*((cm^2-cn^2)*Lp*r))=0 := by
    have hz:=jet_high_mul (a+2) (2*a) hb ((cm^2-cn^2)*Lp*r) (a+1) (by omega)
    simpa using hz
  rw [hzero,sub_zero] at hcoef
  have hshift : PowerSeries.coeff (a+1) (y^a*((cm-cn)*Lp*(r-B)))=
      PowerSeries.coeff 1 ((cm-cn)*Lp*(r-B)) := by
    unfold y
    rw [PowerSeries.coeff_X_pow_mul',ite_eq_left (by omega),show a+1-a=1 by omega]
  rw [hshift] at hcoef
  have hcsub : cm-cn=PowerSeries.C ((m k:ℚ)-n k) := by dsimp [cm,cn]; rw [map_sub]
  rw [hcsub,mul_assoc,PowerSeries.coeff_C_mul] at hcoef
  have hL : Jet 2 Lp 1 := by
    unfold Lp
    have h:=jet_prod 2 (univ.erase k) (fun i=>(A i.val)^(m i)) (fun _=>1)
      (fun i _=>A_pow_high _ _ _ (lengthAt_ge2 _))
    simpa using h
  have hS : Jet 2 S 0 := by
    unfold S
    have h:=jet_sum 2 (univ.erase k)
      (fun i=>PowerSeries.C (m i:ℚ)*y^(lengthAt i.val)*(A i.val)⁻¹) (fun _=>0)
      (fun i _=>T_high _ _ _ (lengthAt_ge2 _))
    simpa using h
  have hL0 : PowerSeries.constantCoeff Lp=1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hL 0 (by decide)
  have hL1 : PowerSeries.coeff 1 Lp=0 :=by simpa using hL 1 (by decide)
  have hS1 : PowerSeries.coeff 1 (r*S)=0 := by
    have hj':=jet_mul (jet_refl 2 r) hS
    simpa using hj' 1 (by decide)
  have hr1 : PowerSeries.coeff 1 r = -1 := by simp [r,y]
  have hB1 : PowerSeries.coeff 1 B = 1-(s:ℚ) := by
    unfold B
    rw [map_add,map_sub,g_coeff,ite_eq_left (show 1<s by dsimp [s]; omega),hS1]
    simp [y]
  have hcoef1 : PowerSeries.coeff 1 (Lp*(r-B))=(s:ℚ)-2 := by
    rw [PowerSeries.coeff_one_mul,hL1,hL0,zero_mul,zero_add,mul_one,map_sub,hr1,hB1]
    ring
  rw [hcoef1] at hcoef
  have hd : (m k:ℚ)-n k≠0 := by exact sub_ne_zero.mpr (by exact_mod_cast hmk)
  have hpos : (0:ℚ)<(s:ℚ)-2 := by
    have h : (3:ℚ)≤s := by exact_mod_cast hs3
    linarith
  exact (mul_ne_zero hd hpos.ne') hcoef

theorem full_poly_collision (c:ℕ) :
    ∃ m n:Fin (2*c+4)→ℕ,
      (∀ i,0<m i ∧ 0<n i) ∧
      (∑ i,m i)=(∑ i,n i) ∧
      (∑ i,lengthAt i.val*m i)=(∑ i,lengthAt i.val*n i) ∧
      (∀ j<c,(Fpoly m).coeff j=(Fpoly n).coeff j) ∧ Fpoly m≠Fpoly n := by
  obtain ⟨m,n,hpos,hne,hs,hN,hj⟩:=all_prefix_collision c
  refine ⟨m,n,hpos,hs,hN,?_,F_injective_same_count m n (fun i=>(hpos i).1) (fun i=>(hpos i).2) hs ?_ hne⟩
  · intro j hj'
    have h:=hj j hj'
    rw [←Fpoly_coe m (fun i=>(hpos i).1),←Fpoly_coe n (fun i=>(hpos i).2),
      Polynomial.coeff_coe,Polynomial.coeff_coe] at h
    exact h
  · have h : (∑ _i:Fin (2*c+4),1)≤∑ i,m i :=sum_le_sum (fun i _=>(hpos i).1)
    simp at h
    omega

#print axioms full_poly_collision
end FSPrefix
