module
public import RandicGraph
public import RandicScalar

@[expose] public section
namespace AkbariRandic
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]

def mass (S:Finset V) : ℝ := ∑ v∈S,(G.degree v:ℝ)
def between (S T:Finset V) : Finset (V×V) :=
  (S ×ˢ T).filter fun e=>G.Adj e.1 e.2

theorem mass_nonneg (S:Finset V) : 0≤mass G S :=
  sum_nonneg (fun _ _=>by positivity)
theorem mass_le_total (S:Finset V) : mass G S≤2*((edges G).card:ℝ) := by
  rw [←degree_sum G]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by positivity)

theorem mem_between {S T:Finset V} {e:V×V} :
    e∈between G S T ↔ e.1∈S ∧ e.2∈T ∧ G.Adj e.1 e.2 := by
  simp [between,and_assoc]

theorem between_swap (S T:Finset V) : (between G S T).image Prod.swap=between G T S := by
  ext e
  rw [mem_image,mem_between]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(mem_between G).mp hp |>.2.1, (mem_between G).mp hp |>.1,
      ((mem_between G).mp hp).2.2.symm⟩
  · intro h
    exact ⟨e.swap,(mem_between G).mpr ⟨h.2.1,h.1,h.2.2.symm⟩,Prod.swap_swap _⟩

theorem between_card_symm (S T:Finset V) : (between G S T).card=(between G T S).card := by
  rw [←between_swap G S T,card_image_of_injective _ Prod.swap_injective]

theorem mass_card (S:Finset V) : mass G S=((between G S univ).card:ℝ) := by
  have hcard : (between G S univ).card=∑ v∈S,G.degree v := by
    rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=S)
      (fun e he=>((mem_between G).mp he).1)]
    apply sum_congr rfl
    intro v hv
    rw [←G.card_neighborFinset_eq_degree]
    have heq : ((between G S univ).filter fun e=>e.1=v) =
        (G.neighborFinset v).image (fun w=>(v,w)) := by
      ext e
      constructor
      · intro he
        obtain ⟨heB,heq⟩:=mem_filter.mp he
        have ha:=((mem_between G).mp heB).2.2
        exact mem_image.mpr ⟨e.2,(G.mem_neighborFinset v e.2).mpr (heq ▸ ha),Prod.ext heq.symm rfl⟩
      · intro he
        obtain ⟨w,hw,hw'⟩:=mem_image.mp he
        subst e
        exact mem_filter.mpr ⟨(mem_between G).mpr ⟨hv,mem_univ _,(G.mem_neighborFinset v w).mp hw⟩,rfl⟩
    rw [heq,card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)]
  unfold mass
  exact_mod_cast hcard.symm

theorem between_subset_right {S T U:Finset V} (h:T⊆U) :
    between G S T⊆between G S U := by
  intro e he
  obtain ⟨h1,h2,ha⟩:=(mem_between G).mp he
  exact (mem_between G).mpr ⟨h1,h h2,ha⟩

theorem between_disjoint_right (S T U:Finset V) (h:Disjoint T U) :
    Disjoint (between G S T) (between G S U) := by
  rw [Finset.disjoint_left] at h ⊢
  intro e he hf
  exact h ((mem_between G).mp he).2.1 ((mem_between G).mp hf).2.1

theorem between_union_right (S T U:Finset V) :
    between G S (T∪U)=between G S T∪between G S U := by
  ext e
  simp only [mem_between,mem_union]
  tauto

theorem mass_split (S T:Finset V) :
    mass G S=((between G S T).card:ℝ)+((between G S (univ \ T)).card:ℝ) := by
  rw [mass_card]
  have h : between G S univ = between G S T ∪ between G S (univ \ T) := by
    rw [←between_union_right,union_sdiff_of_subset (subset_univ T)]
  rw [h,card_union_of_disjoint (between_disjoint_right G _ _ _ disjoint_sdiff),Nat.cast_add]

theorem mass_threshold (S:Finset V) (t:ℝ) (h:∀ v∈S,t≤(G.degree v:ℝ)) :
    (S.card:ℝ)*t≤mass G S := by
  have hs : (∑ _v∈S,t)≤mass G S := sum_le_sum h
  simpa only [sum_const,nsmul_eq_mul] using hs

theorem between_card_le (S T:Finset V) : (between G S T).card≤S.card*T.card := by
  rw [←card_product]
  exact card_le_card (filter_subset _ _)

theorem between_product_bound (S T:Finset V) :
    (∑ e∈between G S T,productWeight G e)≤mass G S*mass G T := by
  have h := sum_le_sum_of_subset_of_nonneg (filter_subset (fun e=>G.Adj e.1 e.2) (S×ˢT))
    (fun e _ _=>prod_nonneg G e)
  calc
    _ ≤ ∑ e∈S×ˢT,productWeight G e := h
    _ = _ := by
      unfold productWeight mass
      rw [sum_product]
      calc
        _ = ∑ u∈S,(G.degree u:ℝ)*(∑ v∈T,(G.degree v:ℝ)) := by simp only [mul_sum]
        _ = _ := by rw [←sum_mul]

theorem directed_weight_total :
    (∑ e∈between G univ univ,weight G e)=2*randic G := by
  have heq : between G univ univ=edges G∪revEdges G := by
    rw [edges_union_rev]; ext e; simp [mem_between]
  have hswap : (∑ e∈revEdges G,weight G e)=randic G := by
    rw [←rev_image,sum_image (fun _ _ _ _ h=>Prod.swap_injective h),randic]
    apply sum_congr rfl
    intro e _
    simp [weight,productWeight,mul_comm]
  rw [heq,sum_union (disjoint_edges_rev G),hswap,randic]
  ring

theorem between_weight_le_total (S T:Finset V) :
    (∑ e∈between G S T,weight G e)≤2*randic G := by
  rw [←directed_weight_total G]
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact (mem_between G).mpr ⟨mem_univ _,mem_univ _,((mem_between G).mp he).2.2⟩
  · intro e _ _
    exact weight_nonneg G e

theorem positive_product_of_adj {e:V×V} (he:G.Adj e.1 e.2) :
    0<productWeight G e := by
  unfold productWeight
  have h1:=he.degree_pos_left
  have h2:=he.degree_pos_right
  positivity

theorem weight_pos_mul {e:V×V} (he:G.Adj e.1 e.2) :
    weight G e * Real.sqrt (productWeight G e)=1 :=
  inv_mul_cancel₀ (Real.sqrt_pos.2 (positive_product_of_adj G he)).ne'

theorem between_weight_lb (S T:Finset V) (hS:0<mass G S) (hT:0<mass G T) :
    (Real.sqrt ((between G S T).card:ℝ))^3/(Real.sqrt (mass G S*mass G T))
      ≤ ∑ e∈between G S T,weight G e := by
  let F:=between G S T
  let a:ℝ:=F.card
  let A:=∑ e∈F,weight G e
  let B:=∑ e∈F,Real.sqrt (productWeight G e)
  let C:=mass G S*mass G T
  have hCn : 0<C := mul_pos hS hT
  have hA : 0≤A := sum_nonneg (fun e _=>weight_nonneg G e)
  have hB : 0≤B := sum_nonneg (fun e _=>Real.sqrt_nonneg _)
  change (Real.sqrt a)^3 / Real.sqrt C≤A
  have ha:0≤a := by positivity
  by_cases haz:a=0
  · simpa [haz] using hA
  have hapos : 0<a := lt_of_le_of_ne ha (Ne.symm haz)
  have hc1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F
    (r:=fun _=>(1:ℝ)) (f:=weight G) (g:=fun e=>Real.sqrt (productWeight G e))
    (fun e _=>weight_nonneg G e) (fun _ _=>Real.sqrt_nonneg _) (by
      intro e he
      rw [weight_pos_mul G ((mem_between G).mp he).2.2]; norm_num)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc1
  change a^2≤A*B at hc1
  have hc2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F
    (r:=fun e=>Real.sqrt (productWeight G e)) (f:=fun _=>(1:ℝ)) (g:=productWeight G)
    (fun _ _=>by norm_num) (fun e _=>prod_nonneg G e) (by
      intro e _
      rw [Real.sq_sqrt (prod_nonneg G e),one_mul])
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc2
  change B^2≤a*(∑ e∈F,productWeight G e) at hc2
  have hc3 : B^2≤a*C := hc2.trans (mul_le_mul_of_nonneg_left (between_product_bound G S T) ha)
  have hb : B≤Real.sqrt a*Real.sqrt C := by
    apply (sq_le_sq₀ hB (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hCn.le]
    exact hc3
  have hh := hc1.trans (mul_le_mul_of_nonneg_left hb hA)
  apply (div_le_iff₀ (Real.sqrt_pos.2 hCn)).2
  refine le_of_mul_le_mul_right (a:=Real.sqrt a) ?_ (Real.sqrt_pos.2 hapos)
  calc
    (Real.sqrt a)^3*Real.sqrt a=((Real.sqrt a)^2)^2 := by ring
    _ = a^2 := by rw [Real.sq_sqrt ha]
    _ ≤ A*(Real.sqrt a*Real.sqrt C) := hh
    _ = _ := by ring

end
end AkbariRandic
