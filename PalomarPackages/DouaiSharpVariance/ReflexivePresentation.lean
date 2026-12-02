module
public import LatticePresentation

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiCanonical Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Remove a vertex whenever the dilation parameter exceeds the number of
vertices; the remainder is still a lattice point in the preceding dilation. -/
theorem ReflexiveHV.subtract_vertex (P:ReflexiveHV D) (x:LV D) (n:ℕ)
    (hx:P.height x≤n) (hn:P.vertices.card<n) :
    ∃ v∈P.vertices,P.height (x-v)≤n-1 := by
  classical
  have hnpos:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  let y:RV D:=(n:ℝ)⁻¹ • castVec x
  have hy:∀ u∈P.normals,scalar (castVec u) y≤1 := by
    intro u hu
    rw [show y=(n:ℝ)⁻¹ • castVec x from rfl,scalar_smul,←div_eq_inv_mul,←cast_dotI]
    apply (div_le_iff₀ hnpos).mpr
    simpa using (show (dotI u x:ℝ)≤(n:ℝ) by
      exact_mod_cast (P.height_le_iff x n).mp hx u hu)
  obtain ⟨c,hc,hcs⟩:=P.hv y hy
  have hsum : (∑ w∈P.vertices,(n:ℝ)*c w)=(n:ℝ) := by
    rw [←mul_sum,hcs,mul_one]
  have hlarge : ∃ v∈P.vertices,1≤(n:ℝ)*c v := by
    by_contra! hh
    have hb:(∑ w∈P.vertices,(n:ℝ)*c w)≤∑ w∈P.vertices,(1:ℝ):=
      sum_le_sum fun w hw=>(hh w hw).le
    rw [hsum,sum_const,nsmul_eq_mul,mul_one] at hb
    have hc':(P.vertices.card:ℝ)<n:=by exact_mod_cast hn
    linarith
  obtain ⟨v,hv,hvlarge⟩:=hlarge
  let d:LV D→ℝ:=fun w=>(n:ℝ)*c w-(if w=v then 1 else 0)
  have hdn:∀ w∈P.vertices,0≤d w := by
    intro w hw
    dsimp [d]
    split
    · rename_i hwv
      rw [hwv]
      linarith
    · simpa using mul_nonneg hnpos.le (hc.1 w hw)
  have hds:(∑ w∈P.vertices,d w)=(n:ℝ)-1 := by
    simp only [d,sum_sub_distrib]
    rw [hsum,sum_ite_eq',ite_eq_left hv]
  have hrep:rep P.vertices d=castVec (x-v) := by
    ext i
    unfold rep
    simp only [d,sub_mul,sum_sub_distrib]
    have h1:(∑ w∈P.vertices,(n:ℝ)*c w*(w i:ℝ))=(n:ℝ)*(∑ w∈P.vertices,c w*(w i:ℝ)):=by
      rw [mul_sum]
      exact sum_congr rfl fun _ _=>by ring
    have h2:(∑ w∈P.vertices,(if w=v then (1:ℝ) else 0)*(w i:ℝ))=(v i:ℝ):=by
      simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',hv,ite_true]
    rw [h1,h2]
    have hh:=congrFun hc.2 i
    change (∑ w∈P.vertices,c w*(w i:ℝ))=(n:ℝ)⁻¹*(x i:ℝ) at hh
    rw [hh,←mul_assoc,mul_inv_cancel₀ (ne_of_gt hnpos),one_mul]
    simp [castVec]
  refine ⟨v,hv,(P.height_le_iff _ _).mpr ?_⟩
  intro u hu
  have hdot:(dotI u (x-v):ℝ)≤(n:ℝ)-1 := by
    rw [cast_dotI,←hrep,scalar_rep]
    calc
      _≤∑ w∈P.vertices,d w:=sum_le_sum fun w hw=>by
        simpa using mul_le_mul_of_nonneg_left (P.vertex_bound u hu w hw) (hdn w hw)
      _=(n:ℝ)-1:=hds
  have he:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub (by omega)] ; norm_num
  rw [←he] at hdot
  exact_mod_cast hdot

/-- All residual lattice points of bounded grade form a finite type. -/
def Residual (P:ReflexiveHV D) := {p:LV D×ℕ // P.height p.1≤p.2 ∧ p.2≤P.vertices.card}

theorem residual_finite (P:ReflexiveHV D) :
    {p:LV D×ℕ | P.height p.1≤p.2 ∧ p.2≤P.vertices.card}.Finite := by
  classical
  obtain ⟨G,hu,hG⟩:=P.exists_smooth_radial_refinement
  let m:=P.vertices.card
  let f:FinWeights G m × Fin (m+1)→LV D×ℕ :=
    fun p=>(latticeRep G (fun r=>(p.1 r:ℕ)),p.2)
  apply (Set.finite_range f).subset
  rintro ⟨x,n⟩ hn
  obtain ⟨c,hc,he⟩:=allRayWeight_surj G hu x
  have hsum:weightedHeight P G c≤m := by
    unfold weightedHeight
    rw [←P.height_latticeRep G hG hc,he]
    exact hn.1.trans hn.2
  let d:FinWeights G m:=fun r=>⟨c r,by have h:=weight_le_height P G c r;omega⟩
  exact ⟨(d,⟨n,by have hh:=hn.2;change n≤m at hh;omega⟩),Prod.ext he rfl⟩

noncomputable instance residualFintype (P:ReflexiveHV D) : Fintype (Residual P) :=
  (residual_finite P).fintype

noncomputable def vertexEnum (P:ReflexiveHV D) : Fin P.vertices.card ≃ ↥P.vertices :=
  ((Fintype.equivFin ↥P.vertices).trans (finCongr (Fintype.card_coe P.vertices))).symm

noncomputable def residualEnum (P:ReflexiveHV D) :
    Fin (Fintype.card (Residual P)) ≃ Residual P := (Fintype.equivFin (Residual P)).symm

noncomputable def actualPresentation (P:ReflexiveHV D) :
    Presentation (LV D×ℕ) P.vertices.card (Fintype.card (Residual P)) :=
  latticePresentation (fun i=>(vertexEnum P i).val) (fun b=>(residualEnum P b).val)

omit [DecidableEq D] in theorem dotI_add_right (u x y:LV D) :
    dotI u (x+y)=dotI u x+dotI u y := by
  simp [dotI,Pi.add_apply,mul_add,sum_add_distrib]

omit [DecidableEq D] in theorem dotI_zsmul_right (u x:LV D) (a:ℤ) :
    dotI u (a • x)=a*dotI u x := by
  simp only [dotI,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl (fun _ _=>by ring)

omit [DecidableEq D] in theorem dotI_sum_right {I:Type*} (s:Finset I) (u:LV D) (x:I→LV D) :
    dotI u (∑ i∈s,x i)=∑ i∈s,dotI u (x i) := by
  simp only [dotI,Finset.sum_apply,mul_sum]
  exact sum_comm

theorem actualPresentation_valid (P:ReflexiveHV D) (b:Fin (Fintype.card (Residual P)))
    (e:Exp P.vertices.card) :
    let x:= (actualPresentation P).eval b e
    P.height x.1≤x.2 := by
  apply (P.height_le_iff _ _).mpr
  intro u hu
  let res:Residual P:=residualEnum P b
  let v:Fin P.vertices.card→LV D:=fun i=>(vertexEnum P i).val
  change dotI u (res.val.1+∑ i,(e i:ℤ) • v i)≤((res.val.2+∑ i,e i:ℕ):ℤ)
  have hres : dotI u res.val.1≤(res.val.2:ℤ):=
    (P.height_le_iff _ _).mp res.property.1 u hu
  have hv(i:Fin P.vertices.card):dotI u (v i)≤(1:ℤ):=by
    have hh:=P.vertex_bound u hu (v i) (vertexEnum P i).property
    rw [←cast_dotI] at hh
    exact_mod_cast hh
  rw [dotI_add_right,dotI_sum_right]
  simp_rw [dotI_zsmul_right,Nat.cast_add,Nat.cast_sum]
  apply add_le_add hres
  exact sum_le_sum fun i _=>by simpa using mul_le_mul_of_nonneg_left (hv i) (Int.natCast_nonneg _)

theorem actualPresentation_surj (P:ReflexiveHV D) (x:LV D) (n:ℕ)
    (hx:P.height x≤n) :
    ∃ b e,(actualPresentation P).eval b e=(x,n) := by
  classical
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hsmall:n≤P.vertices.card
    · let b:= (residualEnum P).symm ⟨(x,n),hx,hsmall⟩
      refine ⟨b,0,?_⟩
      have hb:(residualEnum P b).val=(x,n):=congrArg Subtype.val ((residualEnum P).apply_symm_apply _)
      simp [actualPresentation,latticePresentation,hb]
    · obtain ⟨w,hw,hrem⟩:=P.subtract_vertex x n hx (by omega)
      obtain ⟨b,e,he⟩:=ih (n-1) (by omega) (x-w) hrem
      let j:Fin P.vertices.card:=(vertexEnum P).symm ⟨w,hw⟩
      have hj:(vertexEnum P j).val=w:=congrArg Subtype.val ((vertexEnum P).apply_symm_apply _)
      let f:Exp P.vertices.card:=fun i=>if i=j then 1 else 0
      refine ⟨b,e+f,?_⟩
      have h1:=congrArg Prod.fst he
      have h2:=congrArg Prod.snd he
      change ((residualEnum P b).val.1+∑ i,(e i:ℤ) • (vertexEnum P i).val)=x-w at h1
      change ((residualEnum P b).val.2+∑ i,e i)=n-1 at h2
      apply Prod.ext
      · change ((residualEnum P b).val.1+∑ i,((e i+f i:ℕ):ℤ) • (vertexEnum P i).val)=x
        simp only [Nat.cast_add,add_smul,sum_add_distrib,←add_assoc,h1]
        have hf:(∑ i,(f i:ℤ) • (vertexEnum P i).val)=w:=by
          simp only [f]
          rw [sum_eq_single j]
          · simp [hj]
          · intro i _ hne
            simp [hne]
          · simp
        rw [hf,sub_add_cancel]
      · change ((residualEnum P b).val.2+∑ i,(e i+f i))=n
        rw [sum_add_distrib,←add_assoc,h2]
        have hf:(∑ i,f i)=1:=by simp [f]
        rw [hf]
        omega

#print axioms actualPresentation_valid
#print axioms actualPresentation_surj
end DouaiBarycentric

