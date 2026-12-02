module
public import RoundingCompact
public import PolarFin
public import GeometricSharp
@[expose] public section
namespace DouaiBarycentric
open DouaiSharp DouaiStellar DouaiStar Matrix Finset
open Classical
variable {I J:Type*} [DecidableEq I] {n:ℕ}

theorem independent_cover (A:Finset I) (u:I→J→ℝ)
    (b:I→ℝ) (hb:∀i∈A,0≤b i) (ht:∑i∈A,b i=1)
    (hbal:∀j,∑i∈A,b i*u i j=0) (i₀:I) (positive:0<b i₀):
    ∃ c:I→ℝ,(∀i∈A,0≤c i)∧(∑i∈A,c i)=1∧(∀j,∑i∈A,c i*u i j=0)∧
       0<c i₀ ∧ WeightedIndependent (A.filter (0<c ·)) u := by
  classical
  let support:=fun b:I→ℝ=>A.filter (0<b ·)
  generalize he:(support b).card=k
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    let S:=support b
    by_cases independent:WeightedIndependent S u
    · exact ⟨b,hb,ht,hbal,positive,independent⟩
    unfold WeightedIndependent at independent
    push Not at independent
    obtain ⟨v,h0,hv,im,him,hm⟩:=independent
    have hex:∃i∈S,v i≠0:=⟨im,him,hm⟩
    have Hp:=exists_pos_of_sum_zero_of_exists_nonzero v h0 hex
    have Hn:=exists_neg_of_sum_zero_of_exists_nonzero v h0 hex
    have Spos (i) (hi:i∈S) : 0<b i := (mem_filter.mp hi).2
    obtain ⟨t,hT,hP,p,hp,hpz⟩:=tilt_distance b v Spos Hp
    obtain ⟨m,hm' ,vm⟩:=Hn
    obtain ⟨s,hS,hQ,q,hq,hqz⟩:=tilt_distance b (fun j=>-v j) Spos ⟨m,hm',by linarith⟩
    let w:=fun i=>if i∈S then v i else 0
    have hSub:S⊆A:=filter_subset _ _
    have w0:(∑i∈A,w i)=0:=by
      change ∑i∈A, (if i∈S then v i else 0)=0
      rw [←sum_filter];simpa [filter_mem_eq_inter,inter_eq_right.mpr hSub] using h0
    have wv (j:J) : (∑i∈A,w i*u i j)=0:=by
      simp only [w,ite_mul,zero_mul,←sum_filter]
      simpa [filter_mem_eq_inter,inter_eq_right.mpr hSub] using hv j
    let X:=fun i=>b i-t*w i
    let Y:=fun i=>b i+s*w i
    have Xp (i) (hi:i∈A):0≤X i:=by
      by_cases H:i∈S
      · simpa [X,w,H] using hP i H
      · simp [X,w,H,hb i hi]
    have Yp (i) (hi:i∈A):0≤Y i:=by
      by_cases H:i∈S
      · simpa [Y,w,H] using hQ i H
      · simp [Y,w,H,hb i hi]
    have Xt:(∑i∈A,X i)=1:=by simp [X,sum_sub_distrib,←mul_sum,w0,ht]
    have Yt:(∑i∈A,Y i)=1:=by simp [Y,sum_add_distrib,←mul_sum,w0,ht]
    have Xv (j:J): (∑i∈A,X i*u i j)=0:=by simp [X,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,wv,hbal]
    have Yv (j:J): (∑i∈A,Y i*u i j)=0:=by simp [Y,add_mul,mul_assoc,sum_add_distrib,←mul_sum,wv,hbal]
    have Xs:support X⊆S:=by
      intro i hi;by_contra hn
      obtain ⟨hia,hip⟩:=mem_filter.mp hi
      have hh:b i≤0:=by by_contra! h;exact hn (mem_filter.mpr ⟨hia,h⟩)
      simp [X,w,hn,not_lt.mpr hh] at hip
    have Ys:support Y⊆S:=by
      intro i hi;by_contra hn
      obtain ⟨hia,hip⟩:=mem_filter.mp hi
      have hh:b i≤0:=by by_contra! h;exact hn (mem_filter.mpr ⟨hia,h⟩)
      simp [Y,w,hn,not_lt.mpr hh] at hip
    have px:p∉support X:=by
      intro H;have := (mem_filter.mp H).2
      simp [X,w,hp,hpz] at this
    have py:q∉support Y:=by
      intro H;have := (mem_filter.mp H).2
      simp [Y,w,hq] at this
      linarith
    have hchoose : 0<X i₀ ∨ 0<Y i₀ := by
      by_contra! h
      have ce:(s+t)*b i₀=s*X i₀+t*Y i₀ := by dsimp [X,Y]; ring
      have hh : s*X i₀+t*Y i₀≤0 := add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hS.le h.1) (mul_nonpos_of_nonneg_of_nonpos hT.le h.2)
      exact (not_lt_of_ge (le_of_eq_of_le ce hh)) (mul_pos (by positivity) positive)
    rcases hchoose with hX|hY
    · exact ih (support X).card (he ▸ card_lt_card ((ssubset_iff_of_subset Xs).mpr ⟨p,hp,px⟩)) X Xp Xt Xv hX rfl
    · exact ih (support Y).card (he ▸ card_lt_card ((ssubset_iff_of_subset Ys).mpr ⟨q,hq,py⟩)) Y Yp Yt Yv hY rfl

theorem normal_positive_balance (P:ReflexiveHV (Fin n)) (u:Fin n→ℤ) (hu:u∈P.normals):
    ∃ b:(Fin n→ℤ)→ℝ,(∀i∈P.normals,0≤b i)∧(∑i∈P.normals,b i)=1∧
      (∀j:Fin n,∑i∈P.normals,b i*(i j:ℝ)=0)∧0<b u := by
  let M:ℝ:=1+∑v∈P.vertices,|scalar (castVec u) (castVec v)|
  have hM:0<M:=by dsimp [M]; positivity
  have hpolar: (-(M⁻¹)) • castVec u ∈ polarBodyFin P:=by
    intro x hx
    obtain ⟨c,hc,hs⟩:=P.hv x hx
    have hrep:scalar (castVec u) x=∑v∈P.vertices,c v*scalar (castVec u) (castVec v):=by
      rw [←hc.2,scalar_rep]
    rw [scalar_left_smul_fin,hrep,mul_sum]
    calc
      _ ≤ ∑v∈P.vertices,c v := by
        apply sum_le_sum; intro v hv
        have hbound:|scalar (castVec u) (castVec v)|≤M:=by
          dsimp only [M]
          linarith [single_le_sum (f:=fun v=>|scalar (castVec u) (castVec v)|) (fun _ _=>abs_nonneg _) hv]
        have hl : -(M⁻¹)*scalar (castVec u) (castVec v) ≤ 1 := by
          rw [neg_mul,←mul_neg,←div_eq_inv_mul]
          exact (div_le_iff₀ hM).mpr (by linarith [neg_le_abs (scalar (castVec u) (castVec v))])
        calc
          _ = c v*(-(M⁻¹)*scalar (castVec u) (castVec v)) := by ring
          _ ≤ c v := by simpa using mul_le_mul_of_nonneg_left hl (hc.1 v hv)
      _ = 1 := hs
  rw [polarBodyFin_convexHull] at hpolar
  obtain ⟨c,hn,hs,hrep⟩:=Finset.mem_convexHull'.mp hpolar
  have hinj:Function.Injective (castVec (D:=Fin n)):=by
    intro x y h
    funext j
    have hh:=congrFun h j
    change (x j:ℝ)=(y j:ℝ) at hh
    exact_mod_cast hh
  let a:(Fin n→ℤ)→ℝ:=fun i=>c (castVec i)
  have ha:∀i∈P.normals,0≤a i:=fun i hi=>hn _ (mem_image.mpr ⟨i,hi,rfl⟩)
  have hsum:∑i∈P.normals,a i=1:=by
    rw [sum_image (fun _ _ _ _ h=>hinj h)] at hs
    exact hs
  have hv:∀j:Fin n,(∑i∈P.normals,a i*(i j:ℝ))=-(M⁻¹)*(u j:ℝ):=by
    intro j
    have h:=congrFun hrep j
    rw [Finset.sum_apply j _ (fun y=>c y • y)] at h
    change (∑i∈P.normals.image castVec,c i*i j)=-(M⁻¹)*(u j:ℝ) at h
    rw [sum_image (fun _ _ _ _ h=>hinj h)] at h
    exact h
  let b:(Fin n→ℤ)→ℝ:=fun i=>(M/(M+1))*a i+if i=u then 1/(M+1) else 0
  have hM1:0<M+1:=by linarith
  refine ⟨b,?_,?_,?_,?_⟩
  · intro i hi
    dsimp [b]
    have hh:=ha i hi
    split <;> positivity
  · simp only [b,sum_add_distrib,←mul_sum,hsum,mul_one,sum_ite_eq',hu,ite_true]
    field_simp
  · intro j
    simp only [b,add_mul,sum_add_distrib,mul_assoc,←mul_sum,hv,ite_mul,zero_mul,sum_ite_eq',hu,ite_true]
    field_simp
    ring
  · simp only [b,ite_true]
    have h:=mul_nonneg (div_nonneg hM.le hM1.le) (ha u hu)
    linarith [one_div_pos.mpr hM1]

theorem finite_rounding_of_simplex {d:ℕ} (u:Fin d→Fin n→ℤ) (b:Fin d→ℝ)
    (ht:∑i,b i=1) (hbal:∀j,∑ i,b i*(u i j:ℝ)=0)
    (haff:AffineIndependent ℝ (fun i:Fin d=>fun j:Fin n=>(u i j:ℝ)))
    (hunique:DouaiVariance.StrictUnique u) :
    FinRoundingLaw b := by
  intro m H hm hpos
  let c:=fun i=>((H:ℝ)+1)*b i-(m i:ℝ)
  let z:=fun j=> -(∑i:Fin d,(m i:ℤ)*u i j)
  have he:(∑i,(m i:ℝ))=H:=by exact_mod_cast hm
  have hc:∑i,c i=1:=by
    simp only [c,sum_sub_distrib,←mul_sum,he,ht];ring
  have hcz(j:Fin n):(∑i,c i*(u i j:ℝ))=(z j:ℝ):=by
    simp only [c,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,hbal,mul_zero,zero_sub,z,Int.cast_neg,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  have hz:z=0:=hunique c (fun i=>sub_pos.mpr (hpos i)) hc z hcz
  have hg(j:Fin n):(∑i,c i*(u i j:ℝ))=0:=by simp [hcz,hz]
  let p:=fun i:Fin d=>fun j:Fin n=>(u i j:ℝ)
  have hmass:(∑i,c i)=∑i,b i:=hc.trans ht.symm
  have hvec:(∑i,c i • p i)=∑i,b i • p i:=by
    funext j
    rw [Finset.sum_apply j univ (fun i:Fin d=>c i • p i),Finset.sum_apply j univ (fun i:Fin d=>b i • p i)]
    exact (hg j).trans (hbal j).symm
  intro i
  have hh:=haff.eq_of_sum_eq_sum hmass hvec i (mem_univ _)
  change ((H:ℝ)+1)*b i-(m i:ℝ)=b i at hh
  linarith

theorem rounding_uniform_upto (n:ℕ) :
    ∃ ε:ℝ,0<ε∧∀d≤n+1,∀b∈roundingMasses d,∀i,ε≤b i := by
  have he:∀d:ℕ,∃ε:ℝ,0<ε∧∀b∈roundingMasses d,∀i,ε≤b i:=by
    intro d
    by_cases hd:0<d
    · exact rounding_uniform_epsilon hd
    · refine ⟨1,by norm_num,?_⟩
      intro b hb i
      have := i.isLt
      omega
  choose E hE bound using he
  obtain ⟨d,_,hmin⟩:=exists_min_image (range (n+2)) E (by simp)
  exact ⟨E d,hE d,fun k hk b hb i=>(hmin k (mem_range.mpr (by omega))).trans (bound k b hb i)⟩

theorem normal_lower_uniform (n:ℕ):
    ∃ ε:ℝ,0<ε∧∀P:ReflexiveHV (Fin n),∀u∈P.normals,∀x∈bodyOn P.normals,
      -1/ε≤dotProduct (castVec u) x := by
  obtain ⟨ε,hε,uni⟩:=rounding_uniform_upto n
  refine ⟨ε,hε,?_⟩
  intro P u hu x hx
  obtain ⟨a,ha,hs,hbal,hau⟩:=normal_positive_balance P u hu
  obtain ⟨b,hb,ht,hB,hbu,hind⟩:=independent_cover P.normals (fun i j=>(i j:ℝ)) a ha hs hbal u hau
  let S:=P.normals.filter (0<b ·)
  have incl:S⊆P.normals:=filter_subset _ _
  have hSu:u∈S:=mem_filter.mpr ⟨hu,hbu⟩
  have ssum (f:(Fin n→ℤ)→ℝ) (hf:∀i∈P.normals,b i=0→f i=0):(∑i∈S,f i)=∑i∈P.normals,f i:=by
    apply sum_filter_of_ne;intro i hi hne
    exact lt_of_le_of_ne (hb i hi) (fun he=>hne (hf i hi he.symm))
  have sm:(∑i∈S,b i)=1:=(ssum b (fun _ _ h=>h)).trans ht
  have sb(j:Fin n):(∑i∈S,b i*(i j:ℝ))=0:=(ssum _ (fun _ _ h=>by rw [h,zero_mul])).trans (hB j)
  let e:Fin S.card≃S:=Fintype.equivOfCardEq (by simp)
  let N:=fun i:Fin S.card=>(e i:Fin n→ℤ)
  let c:=fun i:Fin S.card=>b (N i)
  have pos:∀i,0<c i:=fun i=>(mem_filter.mp (e i).property).2
  have cv (f:(Fin n→ℤ)→ℝ):(∑i∈S,f i)=∑i:Fin S.card,f (N i):=
    (S.sum_subtype (fun _=>Iff.rfl) f).trans (e.sum_comp (fun j:S=>f j)).symm
  have cm:∑i,c i=1:=(cv b).symm.trans sm
  have cb(j:Fin n):(∑i,c i*(N i j:ℝ))=0:=(cv _).symm.trans (sb j)
  have aff:AffineIndependent ℝ (fun i:Fin S.card=>fun j:Fin n=>(N i j:ℝ)) :=
    affine_of_weighted e _ hind
  have lin:LinearIndependent ℝ (fun i:Fin S.card=>(Fin.cons (α:=fun _=>ℝ) 1 (fun j:Fin n=>(N i j:ℝ)))) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have h0:=congrFun hg (0:Fin (n+1))
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fin.cons_zero,mul_one,Pi.zero_apply] at h0
    apply (affineIndependent_iff_of_fintype ℝ _).mp aff g h0 _ i
    rw [Finset.weightedVSub_eq_linear_combination univ h0]
    funext j
    have hh:=congrFun hg j.succ
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh
  have hsize:S.card≤n+1:=by
    simpa [Module.finrank_pi] using lin.fintype_card_le_finrank
  have strict:DouaiVariance.StrictUnique N :=
    DouaiVariance.strictUnique_of_vertices N (fun v:↥P.vertices=>v.1) c cm cb
      (by intro i v;have h:=P.vertex_bound _ (incl (e i).property) _ v.2; change (∑j,(N i j:ℝ)*(v.1 j:ℝ))≤1 at h; exact_mod_cast h)
      (by intro z hz;obtain ⟨v,hv,gt⟩:=hv_separating_vertices P z hz;exact ⟨⟨v,hv⟩,gt⟩)
  have hmem:c∈roundingMasses S.card:=⟨pos,cm,finite_rounding_of_simplex N c cm cb aff strict⟩
  have epsu:ε≤b u:=by
    have hh:=uni S.card hsize c hmem (e.symm ⟨u,hSu⟩)
    simpa [c,N] using hh
  have hxbal:(∑i∈P.normals,b i*dotProduct (castVec i) x)=0:=by
    unfold dotProduct
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul]
    simp [castVec,hB]
  have htotal:(∑i∈P.normals,b i*(1-dotProduct (castVec i) x))=1:=by
    simp [mul_sub,sum_sub_distrib,ht,hxbal]
  have hsingle:b u*(1-dotProduct (castVec u) x)≤1:=by
    apply le_of_le_of_eq _ htotal
    exact single_le_sum (fun i hi=>mul_nonneg (hb i hi) (sub_nonneg.mpr (hx i hi))) hu
  have hprod:ε*(1-dotProduct (castVec u) x)≤1:=
    (mul_le_mul_of_nonneg_right epsu (sub_nonneg.mpr (hx u hu))).trans hsingle
  have hh:1-dotProduct (castVec u) x≤1/ε:=(le_div_iff₀ hε).mpr (by linarith)
  rw [neg_div]
  linarith

#print axioms normal_lower_uniform
end DouaiBarycentric
