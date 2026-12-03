module
public import SN2Rank
public import SN2SpectralBridge
public import QubitGapNormalization

@[expose] public section
/- The compact-convex-base construction follows the finite Carathéodory
   normalization method from the Omega Institute's Apache-2.0
   SeparableConeClosed.lean (revision 421806efbc64ae57be75f35f051c07e8327d8b36).
   This adaptation uses actual Schmidt-rank-two rays, not product rays. -/
open Matrix Finset Filter Set Complex PPTBoundary QubitCollar
open scoped Topology BigOperators ComplexOrder ComplexConjugate Matrix.Norms.Elementwise
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 900000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
abbrev Mat(A B:Type*):=Matrix (A×B) (A×B) ℂ

/-- The actual finite-sum mixed-state Schmidt-number-at-most-two cone. -/
def schmidtTwo (X:Mat A B):Prop:=
  ∃ N:ℕ,∃w:Fin N→ℝ,∃z:Fin N→A×B→ℂ,
    (∀i,0≤w i)∧(∀i,rankTwo (z i))∧X=∑i,w i •dyad (z i) (z i)

theorem schmidtTwo_zero:schmidtTwo (0:Mat A B):=by
  exact ⟨0,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,by simp⟩
theorem SN2_smul {X:Mat A B}(h:schmidtTwo X)(r:ℝ)(hr:0≤r):schmidtTwo (r •X):=by
  obtain ⟨N,w,z,hw,hz,rfl⟩:=h
  refine ⟨N,fun i=>r*w i,z,fun i=>mul_nonneg hr (hw i),hz,?_⟩
  simp [smul_sum,smul_smul]
theorem SN2_herm {X:Mat A B}(h:schmidtTwo X):X.IsHermitian:=by
  obtain ⟨N,w,z,hw,hz,rfl⟩:=h
  rw [Matrix.IsHermitian,conjTranspose_sum]
  apply sum_congr rfl;intro i _
  rw [conjTranspose_smul,(dyad_self_hermitian _).eq];rfl

def generators(A B:Type*)[Fintype A][Fintype B]:Set (Mat A B):=
  (fun z:A×B→ℂ=>dyad z z) '' unitRankTwo A B
theorem generators_compact:IsCompact (generators A B):=by
  apply unitRankTwo_compact.image
  apply continuous_matrix;intro i j
  exact (continuous_apply i).mul (continuous_star.comp (continuous_apply j))
theorem generators_nonempty [Nonempty A][Nonempty B]: (generators A B).Nonempty:=by
  let a:A:=Classical.arbitrary A
  let b:B:=Classical.arbitrary B
  let z:=prodVec (Pi.single a 1) (Pi.single b 1)
  refine ⟨dyad z z,z,⟨rankTwo_prod _ _,?_⟩,rfl⟩
  change mass z=1
  have e:z=Pi.single (a,b) 1:=by
    funext ⟨i,j⟩;by_cases h:i=a <;> by_cases g:j=b <;> simp [z,prodVec,Pi.single_apply,h,g]
  rw [e]
  simp [mass,Pi.single_apply]
theorem generator_trace {X:Mat A B}(h:X∈generators A B):X.trace.re=1:=by
  obtain ⟨z,⟨_,hm⟩,rfl⟩:=h
  rw [trace_dyad,linf_mass,Complex.ofReal_re]
  exact hm
theorem generator_herm {X:Mat A B}(h:X∈generators A B):X.IsHermitian:=by
  obtain ⟨z,_,rfl⟩:=h
  exact dyad_self_hermitian _

abbrev arity(A B:Type*)[Fintype A][Fintype B] := Module.finrank ℝ (Mat A B)+1
def simplexSet(I:Type*)[Fintype I]:Set (I→ℝ):={w|(∀i,0≤w i)∧(∑i,w i)=1}
theorem simplex_compact(I:Type*)[Fintype I]:IsCompact (simplexSet I):=by
  classical
  apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Icc (0:I→ℝ) 1))
  · rw [show simplexSet I=(⋂i,{w:I→ℝ|0≤w i})∩{w:I→ℝ|(∑i,w i)=1} by
      ext w;simp [simplexSet]]
    apply IsClosed.inter
    · exact isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro w hw
    refine ⟨hw.1,?_⟩
    intro i
    exact (single_le_sum (fun j _=>hw.1 j) (Finset.mem_univ i)).trans_eq hw.2
def baseParams(A B:Type*)[Fintype A][Fintype B]:
    Set ((Fin (arity A B)→ℝ)×(Fin (arity A B)→Mat A B)):=
  simplexSet (Fin (arity A B)) ×ˢ Set.pi Set.univ (fun _=>generators A B)
def baseMap(p:(Fin (arity A B)→ℝ)×(Fin (arity A B)→Mat A B)):Mat A B:=
  ∑i,p.1 i •p.2 i
theorem baseMap_cont:Continuous (baseMap (A:=A) (B:=B)):=by
  unfold baseMap
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
def baseSet(A B:Type*)[Fintype A][Fintype B]:Set (Mat A B):=
  baseMap '' baseParams A B
theorem base_compact:IsCompact (baseSet A B):=by
  apply IsCompact.image _ baseMap_cont
  apply IsCompact.prod (simplex_compact _)
  apply isCompact_univ_pi
  intro i
  exact generators_compact

private theorem sum_extend_embedding {ι κ E:Type*}[Fintype ι][Fintype κ][AddCommMonoid E]
    (e:ι↪κ)(f:ι→E):(∑j:κ,Function.extend e f 0 j)=∑i:ι,f i:=by
  classical
  calc
    _=∑j∈univ.map e,Function.extend e f 0 j:=by
      symm;apply sum_subset (subset_univ _)
      intro j _ hj
      exact Function.extend_apply' _ _ _ (by simpa only [Finset.mem_map,Finset.mem_univ,true_and,not_exists] using hj)
    _=_:=by rw [sum_map];simp [e.injective.extend_apply]
theorem base_eq_convexHull [Nonempty A][Nonempty B]:
    baseSet A B=convexHull ℝ (generators A B):=by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact mem_convexHull_of_exists_fintype p.1 p.2 hp.1.1 hp.1.2
      (fun i=>hp.2 i (Set.mem_univ i)) rfl
  · intro X hX
    rw [convexHull_eq_union] at hX
    simp only [Set.mem_iUnion] at hX
    obtain ⟨t,ht,hind,hXt⟩:=hX
    obtain ⟨w,hw,hw1,hwX⟩:=Finset.mem_convexHull'.mp hXt
    have card:Fintype.card t≤arity A B:=
      (hind.card_le_finrank_succ).trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨e:t↪Fin (arity A B)⟩:=Function.Embedding.nonempty_of_card_le (α:=t) (β:=Fin (arity A B)) (by simpa using card)
    obtain ⟨Y,hY⟩:=generators_nonempty (A:=A) (B:=B)
    let w':Fin (arity A B)→ℝ:=Function.extend e (fun i:t=>w i) 0
    let z':Fin (arity A B)→Mat A B:=Function.extend e (fun i:t=>(i:Mat A B)) (fun _=>Y)
    refine ⟨(w',z'),?_,?_⟩
    · constructor
      · constructor
        · intro j;by_cases h:∃i,e i=j
          · obtain ⟨i,rfl⟩:=h
            simpa [w',e.injective.extend_apply] using hw i i.property
          · simp [w',Function.extend_apply' _ _ _ h]
        · change (∑j,Function.extend e (fun i:t=>w i) 0 j)=1
          rw [sum_extend_embedding e]
          simpa only [univ_eq_attach,sum_attach] using hw1
      · intro j _
        by_cases h:∃i,e i=j
        · obtain ⟨i,rfl⟩:=h
          simpa [z',e.injective.extend_apply] using ht i.property
        · simp [z',Function.extend_apply' _ _ _ h,hY]
    · unfold baseMap
      rw [show (fun i=>w' i •z' i)=Function.extend e (fun i:t=>w i •(i:Mat A B)) 0 by
        funext j;by_cases h:∃i,e i=j
        · obtain ⟨i,rfl⟩:=h
          simp [w',z',e.injective.extend_apply]
        · simp [w',z',Function.extend_apply' _ _ _ h]]
      rw [sum_extend_embedding e]
      exact (sum_attach t (fun x=>w x • x)).trans hwX

theorem base_trace {X:Mat A B}(h:X∈baseSet A B):X.trace.re=1:=by
  obtain ⟨p,hp,rfl⟩:=h
  simp only [baseMap,Matrix.trace_sum,Complex.re_sum,Matrix.trace_smul,Complex.smul_re]
  change (∑i,p.1 i*(p.2 i).trace.re)=1
  have e:∀i,(p.2 i).trace.re=1:=fun i=>generator_trace (hp.2 i (Set.mem_univ i))
  rw [show (fun i=>p.1 i*(p.2 i).trace.re)=p.1 from funext fun i=>by rw [e i,mul_one]]
  exact hp.1.2

def radialCone(X:Mat A B):Prop:=∃r:ℝ,0≤r∧∃Y∈baseSet A B,X=r •Y
theorem radial_zero [Nonempty A][Nonempty B]:radialCone (0:Mat A B):=by
  obtain ⟨Y,hY⟩:=generators_nonempty (A:=A) (B:=B)
  refine ⟨0,le_rfl,Y,?_,by simp⟩
  rw [base_eq_convexHull]
  exact subset_convexHull ℝ _ hY
theorem radial_smul {X:Mat A B}(h:radialCone X)(r:ℝ)(hr:0≤r):radialCone (r •X):=by
  obtain ⟨s,hs,Y,hY,rfl⟩:=h
  exact ⟨r*s,mul_nonneg hr hs,Y,hY,by rw [smul_smul]⟩
theorem radial_add [Nonempty A][Nonempty B]{X Y:Mat A B}(hx:radialCone X)(hy:radialCone Y):radialCone (X+Y):=by
  obtain ⟨r,hr,C,hC,rfl⟩:=hx
  obtain ⟨s,hs,D,hD,rfl⟩:=hy
  by_cases h:r+s=0
  · have r0:r=0:=by linarith
    have s0:s=0:=by linarith
    simpa [r0,s0] using (radial_zero (A:=A) (B:=B))
  have p:0<r+s:=lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm h)
  let E:Mat A B:=(r/(r+s)) •C+(s/(r+s)) •D
  have hE:E∈baseSet A B:=by
    rw [base_eq_convexHull] at hC hD ⊢
    exact (convex_convexHull ℝ (generators A B)) hC hD (div_nonneg hr p.le) (div_nonneg hs p.le) (by field_simp)
  refine ⟨r+s,p.le,E,hE,?_⟩
  unfold E
  rw [smul_add,smul_smul,smul_smul]
  congr 1 <;> field_simp
theorem radial_sum [Nonempty A][Nonempty B]{I:Type*}[Fintype I](X:I→Mat A B)(h:∀i,radialCone (X i)):
    radialCone (∑i,X i):=by
  classical
  exact Finset.sum_induction X radialCone (fun _ _=>radial_add) radial_zero (fun i _=>h i)

theorem radial_ray [Nonempty A][Nonempty B](z:A×B→ℂ)(h:rankTwo z):radialCone (dyad z z):=by
  obtain ⟨u,r,hu,hn⟩:=normalized_or_zero z
  rcases hn with ⟨rp,un⟩|⟨r0,u0⟩
  · have rn:(r:ℂ)≠0:=by exact_mod_cast rp.ne'
    have eq:u=((r:ℂ)⁻¹) •z:=by rw [hu,smul_smul,inv_mul_cancel₀ rn,one_smul]
    have hrank:rankTwo u:=eq.symm ▸ rankTwo_smul _ h
    have mass1:mass u=1:=by rw [linf_mass] at un;exact_mod_cast un
    have hg:dyad u u∈generators A B:=⟨u,⟨hrank,mass1⟩,rfl⟩
    refine ⟨r^2,sq_nonneg _,dyad u u,?_,?_⟩
    · rw [base_eq_convexHull];exact subset_convexHull ℝ _ hg
    · rw [hu]
      ext i j;simp [dyad_apply,Complex.real_smul,Complex.ofReal_pow];ring
  · have z0:z=0:=by rw [hu,r0];simp
    rw [z0]
    have ee:dyad (0:A×B→ℂ) 0=0:=by ext i j;simp [dyad_apply]
    rw [ee]
    exact radial_zero

theorem radial_iff_SN2 [Nonempty A][Nonempty B](X:Mat A B):radialCone X↔schmidtTwo X:=by
  constructor
  · rintro ⟨r,hr,Y,⟨p,hp,rfl⟩,rfl⟩
    choose z hz using fun i=>hp.2 i (Set.mem_univ i)
    refine ⟨arity A B,fun i=>r*p.1 i,z,fun i=>mul_nonneg hr (hp.1.1 i),fun i=>(hz i).1.1,?_⟩
    unfold baseMap
    rw [smul_sum]
    apply sum_congr rfl;intro i _
    have e:dyad (z i) (z i)=p.2 i:=(hz i).2
    rw [smul_smul,e]
  · rintro ⟨N,w,z,hw,hz,rfl⟩
    exact radial_sum _ (fun i=>radial_smul (radial_ray _ (hz i)) _ (hw i))

theorem radial_closed [Nonempty A][Nonempty B]:IsClosed {X:Mat A B|radialCone X}:=by
  letI : FirstCountableTopology (Mat A B):=inferInstanceAs (FirstCountableTopology ((A×B)→(A×B)→ℂ))
  rw [←isSeqClosed_iff_isClosed]
  intro X Q hX hlim
  choose r hr C hC hEq using fun n=>hX n
  have re (n:ℕ):r n=(X n).trace.re:=by
    rw [hEq n,Matrix.trace_smul,Complex.smul_re,base_trace (hC n),smul_eq_mul,mul_one]
  obtain ⟨Y,hY,σ,hσ,hl⟩:=base_compact.tendsto_subseq hC
  have ct:Continuous (fun X:Mat A B=>X.trace.re):=by unfold Matrix.trace;fun_prop
  have tr:Tendsto (fun n=>r (σ n)) atTop (𝓝 Q.trace.re):=by
    simp_rw [re]
    exact ct.continuousAt.tendsto.comp (hlim.comp hσ.tendsto_atTop)
  have p:Tendsto (fun n=>r (σ n) •C (σ n)) atTop (𝓝 (Q.trace.re •Y)):=tr.smul hl
  have eq:Q=Q.trace.re •Y:=by
    apply tendsto_nhds_unique (hlim.comp hσ.tendsto_atTop)
    simpa only [Function.comp_def,←hEq] using p
  exact ⟨Q.trace.re,isClosed_Ici.mem_of_tendsto tr (Eventually.of_forall fun n=>hr (σ n)),Y,hY,eq⟩
#print axioms radial_iff_SN2
#print axioms radial_closed
end
end SchmidtTwo

open Matrix Finset Filter Set Complex PPTBoundary QubitCollar
open scoped Topology BigOperators ComplexOrder ComplexConjugate Matrix.Norms.Elementwise RealInnerProductSpace
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {A B K:Type*}[Fintype A][Fintype B][Fintype K][DecidableEq A][DecidableEq B][DecidableEq K]

/-- A Hermitian subspace in the exact physical matrix coordinates. -/
def hermSpace(A B:Type*)[Fintype A][Fintype B]:Submodule ℝ (Mat A B) where
  carrier:={X|X.IsHermitian}
  zero_mem':=Matrix.isHermitian_zero
  add_mem' hx hy:=hx.add hy
  smul_mem' r X hx:=by
    change (r •X).IsHermitian
    rw [Matrix.IsHermitian,conjTranspose_smul,hx.eq];rfl

def twoProperCone(A B:Type*)[Fintype A][Fintype B][DecidableEq A][DecidableEq B][Nonempty A][Nonempty B]:
    ProperCone ℝ (faceHilb (hermSpace A B)) where
  carrier:={x|radialCone ((entry (K:=A×B)).symm x.val)}
  zero_mem':=by simp;exact radial_zero
  add_mem':=by
    intro x y hx hy
    change radialCone ((entry (K:=A×B)).symm (x.val+y.val))
    rw [map_add];exact radial_add hx hy
  smul_mem':=by
    intro r x hx
    change radialCone ((entry (K:=A×B)).symm ((r:ℝ) •x.val))
    rw [map_smul];exact radial_smul hx _ r.property
  isClosed':=radial_closed.preimage ((entry (K:=A×B)).symm.continuous.comp continuous_subtype_val)

theorem entryTest_trace (W X:Matrix K K ℂ)(hw:W.IsHermitian):
    entryTest W X=(W*X).trace.re:=by
  change inner ℝ (entry X) (entry W)=_
  rw [real_inner_comm,PiLp.inner_apply]
  have scalar (u v:ℂ):inner ℝ u v=(conj u*v).re:=by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
    simp only [←pow_two,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [scalar,Fintype.sum_prod_type,entry_apply]
  simp_rw [←Complex.re_sum]
  have eq:∑ i,∑j,conj (W i j)*X i j=(Wᴴ*X).trace:=by
    rw [Matrix.trace]
    simp only [Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
    rw [Finset.sum_comm]
  rw [eq,hw.eq]

/-- Literal finite-sum cone duality, using a closed compact trace-one base
proved in SN2Cone rather than assuming an unproved Schmidt-witness axiom. -/
theorem strict_twoBP_separator [Nonempty A][Nonempty B] {X:Mat A B}(hx:X.IsHermitian)(hne:¬schmidtTwo X):
    ∃H:Mat A B,H.IsHermitian∧twoBP H∧(H*X).trace.re<0:=by
  let F:=hermSpace A B
  let Z:faceHilb F:=⟨entry X,Submodule.mem_map.mpr ⟨X,hx,rfl⟩⟩
  have hZ:Z∉twoProperCone A B:=by
    intro h
    apply hne
    apply (radial_iff_SN2 X).mp
    change radialCone (entry.symm (entry X)) at h
    rw [entry.symm_apply_apply] at h
    exact h
  obtain ⟨w,hw,hn⟩:=ProperCone.hyperplane_separation' (E:=↥(faceHilb F)) (x₀:=Z) (twoProperCone A B) hZ
  let H:Mat A B:=entry.symm w.val
  have hF:H∈F:=by
    obtain ⟨Y,hY,e⟩:=Submodule.mem_map.mp w.property
    have eq:H=Y:=by dsimp [H];rw [←e];exact entry.symm_apply_apply Y
    exact eq ▸ hY
  have hh:H.IsHermitian:=hF
  refine ⟨H,hh,?_,?_⟩
  · intro z hz
    let Y:=dyad z z
    let e:faceHilb F:=⟨entry Y,Submodule.mem_map.mpr ⟨Y,dyad_self_hermitian z,rfl⟩⟩
    have hm:e∈twoProperCone A B:=by
      change radialCone (entry.symm (entry Y))
      rw [entry.symm_apply_apply]
      exact radial_ray _ hz
    have b:=hw e hm
    have eq:entryTest H Y=inner ℝ e w:=by
      change inner ℝ (entry Y) (entry H)=_
      rw [show entry H=w.val by simp [H]]
      rfl
    rw [←eq,entryTest_trace _ _ hh,trace_mul_d] at b
    exact b
  · have eq:entryTest H X=inner ℝ Z w:=by
      change inner ℝ (entry X) (entry H)=_
      rw [show entry H=w.val by simp [H]]
      rfl
    rw [←eq,entryTest_trace _ _ hh] at hn
    exact hn

/-- The full physical squared-radius-two ball relative to the PSD cone.
All finite complex bipartite dimensions, no trace or rank assumptions. -/
theorem schmidtTwo_frobenius_radius_two (X:Mat A B)(hx:X.PosSemidef)(hf:eFrob (X-1)≤2):
    schmidtTwo X:=by
  cases isEmpty_or_nonempty A with
  | inl h =>
      letI:=h
      have eq:X=0:=by ext i j;exact isEmptyElim i.1
      rw [eq];exact schmidtTwo_zero
  | inr hA =>
      letI:=hA
      cases isEmpty_or_nonempty B with
      | inl h =>
          letI:=h
          have eq:X=0:=by ext i j;exact isEmptyElim i.2
          rw [eq];exact schmidtTwo_zero
      | inr hB =>
          letI:=hB
          by_contra ne
          obtain ⟨H,hh,hb,hn⟩:=strict_twoBP_separator hx.isHermitian ne
          exact (not_lt_of_ge (twoBP_ball_nonnegative H X hh hb hx hf)) hn

theorem purity_eq_eFrob {X:Matrix K K ℂ}(hx:X.IsHermitian):purity X=eFrob X:=by
  rw [eFrob,←hsNormSq_sum,hx.eq]
  rfl
theorem density_purity_pos {X:Matrix K K ℂ}(hx:X.IsHermitian)(ht:X.trace=1):0<purity X:=by
  rw [purity_eq_eFrob hx]
  unfold eFrob
  have h:0≤∑i,∑j,‖X i j‖^2:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _
  by_contra! he
  have z:(∑i,∑j,‖X i j‖^2)=0:=le_antisymm he h
  have eq:X=0:=by
    ext i j
    have e:‖X i j‖^2≤0:=(single_le_sum (s:=univ) (fun j _=>sq_nonneg ‖X i j‖) (mem_univ j)).trans
      ((single_le_sum (s:=univ) (fun k _=>sum_nonneg fun l _=>sq_nonneg ‖X k l‖) (mem_univ i)).trans_eq z)
    have en:‖X i j‖=0:=by nlinarith only [e,norm_nonneg (X i j)]
    exact norm_eq_zero.mp en
  simp [eq] at ht
theorem density_scaled_dev {X:Matrix K K ℂ}(hx:X.IsHermitian)(ht:X.trace=1)(r:ℝ):
    eFrob (r •X-1)=r^2*purity X-2*r+(Fintype.card K:ℝ):=
  scale_optimal_identity hx ht r
theorem schmidtTwo_purity_ball (X:Mat A B)(hx:X.PosSemidef)(ht:X.trace=1)
    (hd:2<(Fintype.card (A×B):ℝ))(hp:purity X≤((Fintype.card (A×B):ℝ)-2)⁻¹):
    schmidtTwo X:=by
  have p:=density_purity_pos hx.isHermitian ht
  let r:ℝ:=(purity X)⁻¹
  have rp:0<r:=inv_pos.mpr p
  have ri: r*(purity X)=1:=inv_mul_cancel₀ p.ne'
  have low:(Fintype.card (A×B):ℝ)-2≤r:=by
    have hp0:0<(Fintype.card (A×B):ℝ)-2:=sub_pos.mpr hd
    have e:((Fintype.card (A×B):ℝ)-2)*purity X≤1:=by
      have h:=mul_le_mul_of_nonneg_left hp hp0.le
      rwa [mul_inv_cancel₀ hp0.ne'] at h
    dsimp [r]
    rw [←one_div]
    exact (le_div_iff₀ p).2 e
  have dev:eFrob (r •X-1)≤2:=by
    rw [density_scaled_dev hx.isHermitian ht r]
    have e:r^2*purity X=r:=by rw [pow_two,mul_assoc,ri,mul_one]
    linarith
  have ss:=schmidtTwo_frobenius_radius_two (r •X) (hx.smul rp.le) dev
  have s:=SN2_smul ss r⁻¹ (inv_nonneg.mpr rp.le)
  simpa [smul_smul,inv_mul_cancel₀ rp.ne'] using s

/-- Absolute Schmidt number at most two: every global-unitary conjugate
has a genuine finite rank-two pure-ray decomposition. -/
theorem absolute_schmidtTwo_purity_ball (X:Mat A B)(hx:X.PosSemidef)(ht:X.trace=1)
    (hd:2<(Fintype.card (A×B):ℝ))(hp:purity X≤((Fintype.card (A×B):ℝ)-2)⁻¹):
    ∀U:unitary (Mat A B),schmidtTwo ((U:Mat A B)*X*(U:Mat A B)ᴴ):=by
  intro U
  have hY:=hx.mul_mul_conjTranspose_same (U:Mat A B)
  have hu:(U:Mat A B)ᴴ*(U:Mat A B)=1:=U.property.1
  have tr:((U:Mat A B)*X*(U:Mat A B)ᴴ).trace=1:=by rw [trace_mul_cycle,hu,Matrix.one_mul,ht]
  have pur:purity ((U:Mat A B)*X*(U:Mat A B)ᴴ)=purity X:=by
    rw [purity_eq_eFrob hY.isHermitian,purity_eq_eFrob hx.isHermitian,unitary_frob]
  apply schmidtTwo_purity_ball _ hY tr hd
  rw [pur]
  exact hp
#print axioms strict_twoBP_separator
#print axioms schmidtTwo_frobenius_radius_two
#print axioms absolute_schmidtTwo_purity_ball
end
end SchmidtTwo
