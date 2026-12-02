module

public import AwanDefs

@[expose] public section

open Finset
namespace Awan
theorem tri_card (a b c : ℕ) : (tri a b c).card = 3 := by simp [tri]
theorem tri_sum (a b c : ℕ) : (tri a b c).sum = a+b+c := by simp [tri,add_assoc]
theorem tri_finset (a b c : ℕ) : (tri a b c).toFinset = {a,b,c} := by
  ext i
  simp [tri]
theorem exists_tri {M : Multiset ℕ} (h : M.card=3) : ∃ a b c, M=tri a b c := by
  obtain ⟨a,b,c,rfl⟩ := Multiset.card_eq_three.mp h
  exact ⟨a,b,c,by simp [tri, Multiset.singleton_add]⟩

theorem mem_configs {q : ℕ} {p : Config} : p ∈ configs q ↔
    p.1 ⊆ base q ∧ p.1.card=3 ∧ p.2.card=3 ∧ p.2.toFinset ⊆ p.1 ∧ p.2.sum=q := by
  classical
  simp only [configs, mem_filter, mem_product, mem_powersetCard, triples, mem_image]
  constructor
  · rintro ⟨⟨hA,⟨v,_,hv⟩⟩,hs,hsum⟩
    exact ⟨hA.1,hA.2,hv ▸ tri_card _ _ _,hs,hsum⟩
  · rintro ⟨hA,hcard,hM,hs,hsum⟩
    obtain ⟨a,b,c,hm⟩ := exists_tri hM
    have h' : ({a,b,c}:Finset ℕ) ⊆ base q := by rw [←tri_finset, ←hm]; exact hs.trans hA
    refine ⟨⟨⟨hA,hcard⟩,⟨(a,b,c),?_,hm.symm⟩⟩,hs,hsum⟩
    exact ⟨h' (by simp),h' (by simp),h' (by simp)⟩

theorem base_card (q : ℕ) : (base q).card=q := by simp [base,Nat.card_Icc]
theorem mem_base {q a : ℕ} : a ∈ base q ↔ 1≤a ∧ a≤q := by simp [base]

def singleMap (q : ℕ) (S : Finset ℕ) : Config :=
  (insert (q/3) S,tri (q/3) (q/3) (q/3))
def singleDom (q:ℕ) := ((base q).erase (q/3)).powersetCard 2
def singles (q:ℕ) := (singleDom q).image (singleMap q)

theorem singles_subset {q : ℕ} (hq : 3≤q) (hdiv : q%3=0) : singles q ⊆ configs q := by
  intro p hp
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
  have hm : q/3 ∈ base q := mem_base.mpr (by omega)
  have hn : q/3 ∉ S := fun h => (mem_erase.mp (hs h)).1 rfl
  apply mem_configs.mpr
  refine ⟨?_,?_,tri_card _ _ _,?_,?_⟩
  · apply insert_subset hm
    exact hs.trans (erase_subset _ _)
  · simp [singleMap,card_insert_of_notMem hn,hc]
  · simp [singleMap,tri_finset]
  · simp [singleMap,tri_sum]
    omega

theorem singles_card {q : ℕ} (hq : 3≤q) : (singles q).card=(q-1).choose 2 := by
  unfold singles
  rw [card_image_iff.mpr]
  · simp [singleDom,card_powersetCard,card_erase_of_mem (mem_base.mpr (by omega : 1≤q/3 ∧ q/3≤q)),base_card]
  · intro S hS T hT heq
    have hSn : q/3∉S := fun h => (mem_erase.mp ((mem_powersetCard.mp hS).1 h)).1 rfl
    have hTn : q/3∉T := fun h => (mem_erase.mp ((mem_powersetCard.mp hT).1 h)).1 rfl
    have h : insert (q/3) S=insert (q/3) T := congrArg Prod.fst heq
    simpa [erase_insert hSn,erase_insert hTn] using congrArg (fun s : Finset ℕ => s.erase (q/3)) h

def ys (q : ℕ) := (Icc 1 ((q-1)/2)).filter fun y => y≠q-2*y
def zs (q y : ℕ) := ((base q).erase y).erase (q-2*y)
def doubleDom (q:ℕ) := (ys q).sigma (zs q)
def doubleMap (q:ℕ) (v : Σ _ : ℕ, ℕ) : Config :=
  ({q-2*v.1,v.1,v.2},tri (q-2*v.1) v.1 v.1)
def doubles (q:ℕ) := (doubleDom q).image (doubleMap q)

theorem mem_ys {q y:ℕ} : y ∈ ys q ↔ 1≤y ∧ y≤(q-1)/2 ∧ y≠q-2*y := by
  simp [ys,and_assoc]
theorem mem_zs {q y z:ℕ} : z ∈ zs q y ↔ z≠q-2*y ∧ z≠y ∧ z∈base q := by
  simp [zs]

theorem doubles_subset (q:ℕ) : doubles q ⊆ configs q := by
  intro p hp
  obtain ⟨⟨y,z⟩,h,rfl⟩ := mem_image.mp hp
  obtain ⟨hY,hZ⟩ := mem_sigma.mp h
  change y∈ys q at hY
  change z∈zs q y at hZ
  obtain ⟨hy1,hy2,hxy⟩ := mem_ys.mp hY
  obtain ⟨hzx,hzy,hz⟩ := mem_zs.mp hZ
  have hx : q-2*y ∈ base q := mem_base.mpr (by omega)
  have hy : y ∈ base q := mem_base.mpr (by omega)
  apply mem_configs.mpr
  refine ⟨?_,?_,tri_card _ _ _,?_,?_⟩
  · simp [doubleMap,insert_subset_iff,hx,hy,hz]
  · exact card_eq_three.mpr ⟨_,_,_,Ne.symm hxy,Ne.symm hzx,Ne.symm hzy,rfl⟩
  · simp [doubleMap,tri_finset,insert_subset_iff]
  · simp [doubleMap,tri_sum]
    omega

theorem doubleMap_inj (q:ℕ) : Set.InjOn (doubleMap q) ↑(doubleDom q) := by
  intro u hu v hv heq
  rcases u with ⟨y,z⟩
  rcases v with ⟨y',z'⟩
  obtain ⟨hY,hZ⟩ := mem_sigma.mp hu
  obtain ⟨hY',hZ'⟩ := mem_sigma.mp hv
  change y∈ys q at hY
  change z∈zs q y at hZ
  change y'∈ys q at hY'
  change z'∈zs q y' at hZ'
  have hxy := (mem_ys.mp hY).2.2
  have hxy' := (mem_ys.mp hY').2.2
  have hz := mem_zs.mp hZ
  have hz' := mem_zs.mp hZ'
  have hm : tri (q-2*y) y y=tri (q-2*y') y' y' := congrArg Prod.snd heq
  have hy : y=y' := by
    by_contra hn
    have hc := congrArg (Multiset.count y) hm
    simp [tri,Multiset.count_cons,hxy,hn] at hc
    split at hc <;> omega
  subst y'
  have hA : ({q-2*y,y,z}:Finset ℕ)={q-2*y,y,z'} := congrArg Prod.fst heq
  have hzmem : z∈({q-2*y,y,z'}:Finset ℕ) := hA ▸ (by simp)
  simp [hz.1,hz.2.1] at hzmem
  subst z'
  rfl

theorem doubles_card {q:ℕ} (hq:2≤q) : (doubles q).card=(ys q).card*(q-2) := by
  unfold doubles
  rw [card_image_iff.mpr (doubleMap_inj q)]
  rw [doubleDom,card_sigma]
  trans ∑ _y ∈ ys q, (q-2)
  · apply sum_congr rfl
    intro y hy
    obtain ⟨h1,h2,h3⟩ := mem_ys.mp hy
    have hyb : y∈base q := mem_base.mpr (by omega)
    have hxb : q-2*y∈(base q).erase y := mem_erase.mpr ⟨Ne.symm h3,mem_base.mpr (by omega)⟩
    rw [zs,card_erase_of_mem hxb,card_erase_of_mem hyb,base_card]
    omega
  · simp

theorem ys_div (t:ℕ) (ht:1≤t) : ys (6*t)=(Icc 1 (3*t-1)).erase (2*t) := by
  ext y
  simp only [mem_ys,mem_erase,mem_Icc]
  omega

theorem single_double_disjoint (q:ℕ) : Disjoint (singles q) (doubles q) := by
  rw [disjoint_left]
  intro p hp hd
  obtain ⟨S,hS,hs⟩ := mem_image.mp hp
  obtain ⟨⟨y,z⟩,hz,hd⟩ := mem_image.mp hd
  have hxy : y≠q-2*y := (mem_ys.mp (mem_sigma.mp hz).1).2.2
  have hm : tri (q/3) (q/3) (q/3)=tri (q-2*y) y y := congrArg Prod.snd (hs.trans hd.symm)
  have hc := congrArg (Multiset.count y) hm
  simp [tri,Multiset.count_cons,Multiset.count_singleton,hxy] at hc
  split at hc <;> omega

def distinctMap (q:ℕ) (p:ℕ×ℕ) : Config :=
  ({p.1,p.2,q-p.1-p.2},tri p.1 p.2 (q-p.1-p.2))
def distincts (q:ℕ) := ((Icc 1 (q/3)) ×ˢ (Icc 1 (q/2))).image (distinctMap q)

theorem distincts_card_le (q:ℕ) : (distincts q).card≤(q/3)*(q/2) := by
  unfold distincts
  exact card_image_le.trans (by simp [Nat.card_Icc])

theorem ys_card_le (q:ℕ) : (ys q).card≤(q-1)/2 := by
  exact (card_filter_le _ _).trans (by simp [Nat.card_Icc])

theorem double_mem_of_shape {q : ℕ} {A : Finset ℕ} {x y : ℕ}
    (hA : A ⊆ base q) (hAc : A.card=3) (hx : x∈A) (hy : y∈A)
    (hxy : x≠y) (hs:x+y+y=q) : (A,tri x y y)∈doubles q := by
  have hy' : y∈A.erase x := mem_erase.mpr ⟨Ne.symm hxy,hy⟩
  have hc : ((A.erase x).erase y).card=1 := by rw [card_erase_of_mem hy',card_erase_of_mem hx,hAc]
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  have hzm : z∈(A.erase x).erase y := by rw [hz]; simp
  obtain ⟨hzy,hzx,hzA⟩ := by simpa only [mem_erase, and_assoc] using hzm
  have hAeq : A=({x,y,z}:Finset ℕ) := by
    have hsub : ({x,y,z}:Finset ℕ)⊆A := by simp [insert_subset_iff,hx,hy,hzA]
    have hcard : ({x,y,z}:Finset ℕ).card=3 := card_eq_three.mpr ⟨_,_,_,hxy,Ne.symm hzx,Ne.symm hzy,rfl⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hAc,hcard])).symm
  have hxpos := (mem_base.mp (hA hx)).1
  have hypos := (mem_base.mp (hA hy)).1
  have hx_eq : q-2*y=x := by omega
  apply mem_image.mpr
  refine ⟨⟨y,z⟩,mem_sigma.mpr ⟨?_,?_⟩,?_⟩
  · change y∈ys q
    exact mem_ys.mpr ⟨hypos,by omega,by rw [hx_eq];exact Ne.symm hxy⟩
  · exact mem_zs.mpr ⟨by rw [hx_eq];exact hzx,hzy,hA hzA⟩
  · simp [doubleMap,hx_eq,hAeq]

theorem distinct_mem_ordered {q a b c:ℕ} (ha:1≤a) (hab:a<b) (hbc:b<c)
    (hs:a+b+c=q) : (({a,b,c}:Finset ℕ),tri a b c)∈distincts q := by
  apply mem_image.mpr
  refine ⟨(a,b),mem_product.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩
  have he : q-a-b=c := by omega
  simp [distinctMap,he]

theorem distinct_mem_any {q a b c:ℕ} (ha:1≤a) (hb:1≤b) (hc:1≤c)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c) (hs:a+b+c=q) :
    (({a,b,c}:Finset ℕ),tri a b c)∈distincts q := by
  rcases lt_or_gt_of_ne hab with hab | hab <;>
    rcases lt_or_gt_of_ne hac with hac | hac <;>
    rcases lt_or_gt_of_ne hbc with hbc | hbc
  · exact distinct_mem_ordered ha hab hbc hs
  · have hh := distinct_mem_ordered (q:=q) ha hac hbc (by omega)
    convert hh using 1; congr 1 <;> first | ext t; simp; tauto | unfold tri; ac_rfl
  · omega
  · have hh := distinct_mem_ordered (q:=q) hc hac hab (by omega)
    convert hh using 1; congr 1 <;> first | ext t; simp; tauto | unfold tri; ac_rfl
  · have hh := distinct_mem_ordered (q:=q) hb hab hac (by omega)
    convert hh using 1; congr 1 <;> first | ext t; simp; tauto | unfold tri; ac_rfl
  · omega
  · have hh := distinct_mem_ordered (q:=q) hb hbc hac (by omega)
    convert hh using 1; congr 1 <;> first | ext t; simp; tauto | unfold tri; ac_rfl
  · have hh := distinct_mem_ordered (q:=q) hc hbc hab (by omega)
    convert hh using 1; congr 1 <;> first | ext t; simp; tauto | unfold tri; ac_rfl

theorem configs_subset_nonsingle {q:ℕ} (hq:q%3≠0) :
    configs q ⊆ doubles q ∪ distincts q := by
  rintro ⟨A,M⟩ hp
  obtain ⟨hA,hAc,hMc,hM,hSum⟩ := mem_configs.mp hp
  obtain ⟨a,b,c,hMc'⟩ := exists_tri hMc
  change M=tri a b c at hMc'
  subst M
  change A⊆base q at hA
  change A.card=3 at hAc
  change (tri a b c).sum=q at hSum
  change (tri a b c).toFinset⊆A at hM
  rw [tri_sum] at hSum
  rw [tri_finset] at hM
  have ha : a∈A := hM (by simp)
  have hb : b∈A := hM (by simp)
  have hc : c∈A := hM (by simp)
  by_cases hab:a=b
  · subst b
    by_cases hac:a=c
    · omega
    · apply mem_union_left
      have h := double_mem_of_shape hA hAc hc ha (Ne.symm hac) (by omega)
      convert h using 1
      congr 1
      unfold tri
      ac_rfl
  · by_cases hac:a=c
    · subst c
      apply mem_union_left
      have h := double_mem_of_shape hA hAc hb ha (Ne.symm hab) (by omega)
      convert h using 1
      congr 1
      unfold tri
      ac_rfl
    · by_cases hbc:b=c
      · subst c
        exact mem_union_left _ (double_mem_of_shape hA hAc ha hb hab hSum)
      · apply mem_union_right
        have hAeq : A=({a,b,c}:Finset ℕ) := (eq_of_subset_of_card_le hM (by rw [hAc]; exact (card_eq_three.mpr ⟨_,_,_,hab,hac,hbc,rfl⟩).ge)).symm
        subst A
        exact distinct_mem_any (mem_base.mp (hA ha)).1 (mem_base.mp (hA hb)).1
          (mem_base.mp (hA hc)).1 hab hac hbc hSum

theorem upper {q:ℕ} (hq:2≤q) (hn:q%3≠0) : nu q ≤ ((q-1)/2)*(q-2)+(q/3)*(q/2) := by
  unfold nu
  calc
    _ ≤ (doubles q ∪ distincts q).card := card_le_card (configs_subset_nonsingle hn)
    _ ≤ (doubles q).card+(distincts q).card := card_union_le _ _
    _ ≤ _ := by rw [doubles_card hq]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (ys_card_le q)) (distincts_card_le q)

theorem lower {t:ℕ} (ht:1≤t) : (6*t-1).choose 2+(3*t-2)*(6*t-2) ≤ nu (6*t) := by
  have hcard : (ys (6*t)).card=3*t-2 := by
    rw [ys_div t ht,card_erase_of_mem (mem_Icc.mpr (by omega)),Nat.card_Icc]
    omega
  have hs := singles_subset (q:=6*t) (by omega) (by omega)
  have hd := doubles_subset (6*t)
  calc
    _ = (singles (6*t)).card+(doubles (6*t)).card := by rw [singles_card (by omega),doubles_card (by omega),hcard]
    _ = (singles (6*t) ∪ doubles (6*t)).card := (card_union_of_disjoint (single_double_disjoint _)).symm
    _ ≤ nu (6*t) := card_le_card (union_subset hs hd)

theorem upper_quad {q:ℕ} (hq:2≤q) (hn:q%3≠0) : 3*nu q≤2*q^2 := by
  have h := upper hq hn
  have h1 : 2*((q-1)/2)≤q := by omega
  have h2 : 3*(q/3)≤q := by omega
  have h3 : 2*(q/2)≤q := by omega
  have h4 : q-2≤q := by omega
  have h5 := Nat.mul_le_mul h1 h4
  have h6 := Nat.mul_le_mul h2 h3
  nlinarith only [h,h5,h6]

theorem lower_quad {t:ℕ} (ht:5≤t) : 3*(6*t)^2≤4*nu (6*t) := by
  have h := lower (t:=t) (by omega)
  have hc := Nat.choose_two_right (6*t-1)
  have hc2 : 2*((6*t-1).choose 2)=(6*t-1)*(6*t-2) := by
    rw [hc]
    have he : (6*t-1)*(6*t-1-1)%2=0 := by
      have hmod : (6*t-1-1)%2=0 := by omega
      simp [Nat.mul_mod,hmod]
    have hdiv := Nat.mod_add_div ((6*t-1)*(6*t-1-1)) 2
    have hsub : 6*t-1-1=6*t-2 := by omega
    rw [he,zero_add,hsub] at hdiv
    rw [hsub]
    exact hdiv
  have h1 : 6*t-1+1=6*t := by omega
  have h2 : 6*t-2+2=6*t := by omega
  have h3 : 3*t-2+2=3*t := by omega
  have h4 : (25:ℤ)≤(t:ℤ)^2 := by nlinarith
  zify at h hc2 h1 h2 h3 ⊢
  nlinarith [sq_nonneg ((t:ℤ)-5)]

theorem lower_scaled {t:ℕ} (ht:5≤t) : (3/4:ℝ)≤scaled (6*t) := by
  unfold scaled
  rw [le_div_iff₀ (by positivity)]
  have h := lower_quad ht
  have hh : (3:ℝ)*((6*t:ℕ):ℝ)^2≤4*(nu (6*t):ℝ) := by exact_mod_cast h
  linarith

theorem upper_scaled {q:ℕ} (hq:2≤q) (hn:q%3≠0) : scaled q≤(2/3:ℝ) := by
  unfold scaled
  rw [div_le_iff₀ (by positivity)]
  have h := upper_quad hq hn
  have hh : (3:ℝ)*(nu q:ℝ)≤2*(q:ℝ)^2 := by exact_mod_cast h
  linarith

theorem question4_false : ¬ ∃ L:ℝ, ∀ ε:ℝ, 0<ε → ∃ N:ℕ, ∀ q≥N, |scaled q-L|<ε := by
  rintro ⟨L,h⟩
  obtain ⟨N,hN⟩ := h (1/100) (by norm_num)
  have hL := lower_scaled (t:=N+5) (by omega)
  have hU := upper_scaled (q:=6*(N+5)+1) (by omega) (by omega)
  have hA := abs_lt.mp (hN (6*(N+5)) (by omega))
  have hB := abs_lt.mp (hN (6*(N+5)+1) (by omega))
  linarith

#print axioms question4_false
end Awan
