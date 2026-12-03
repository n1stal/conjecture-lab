module
public import SNkRank
public import SNkFrame
public import SN2Complete

@[expose] public section
/- The compact-convex-base construction follows the finite Carathéodory
   normalization method from the Omega Institute's Apache-2.0
   SeparableConeClosed.lean (revision 421806efbc64ae57be75f35f051c07e8327d8b36).
   This adaptation uses actual Schmidt-rank-k rays. -/
open Matrix Finset Filter Set Complex PPTBoundary QubitCollar SchmidtTwo
open scoped Topology BigOperators ComplexOrder ComplexConjugate Matrix.Norms.Elementwise RealInnerProductSpace
namespace SchmidtK
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

/-- The actual finite-sum mixed-state Schmidt-number-at-most-k cone. -/
def schmidtK (k:ℕ)(X:Mat A B):Prop:=
  ∃ N:ℕ,∃w:Fin N→ℝ,∃z:Fin N→A×B→ℂ,
    (∀i,0≤w i)∧(∀i,rankK k (z i))∧X=∑i,w i •dyad (z i) (z i)

theorem SNk_zero (k:ℕ):schmidtK k (0:Mat A B):=by
  exact ⟨0,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,by simp⟩
theorem SNk_smul {k:ℕ}{X:Mat A B}(h:schmidtK k X)(r:ℝ)(hr:0≤r):schmidtK k (r •X):=by
  obtain ⟨N,w,z,hw,hz,rfl⟩:=h
  refine ⟨N,fun i=>r*w i,z,fun i=>mul_nonneg hr (hw i),hz,?_⟩
  simp [smul_sum,smul_smul]
theorem SNk_herm {k:ℕ}{X:Mat A B}(h:schmidtK k X):X.IsHermitian:=by
  obtain ⟨N,w,z,hw,hz,rfl⟩:=h
  rw [Matrix.IsHermitian,conjTranspose_sum]
  apply sum_congr rfl;intro i _
  rw [conjTranspose_smul,(dyad_self_hermitian _).eq];rfl

theorem SNk_mono {k l:ℕ}{X:Mat A B}(hl:k≤l)(h:schmidtK k X):schmidtK l X:=by
  obtain ⟨N,w,z,hw,hz,he⟩:=h
  exact ⟨N,w,z,hw,fun i=>rankK_mono hl (hz i),he⟩

theorem separable_SNk {k:ℕ}{X:Mat A B}(hk:1≤k)(h:Separable X):schmidtK k X:=by
  obtain ⟨N,w,a,b,hw,hs⟩:=h
  exact ⟨N,w,fun i=>prodVec (a i) (b i),hw,fun i=>rankK_prod k hk _ _,hs⟩

theorem SN2_SNk {k:ℕ}{X:Mat A B}(hk:2≤k)(h:schmidtTwo X):schmidtK k X:=by
  obtain ⟨N,w,z,hw,hz,he⟩:=h
  exact ⟨N,w,z,hw,fun i=>rankTwo_rankK hk (hz i),he⟩

def generatorsK(k:ℕ)(A B:Type*)[Fintype A][Fintype B]:Set (Mat A B):=
  (fun z:A×B→ℂ=>dyad z z) '' unitRankK k A B
theorem generatorsK_compact(k:ℕ):IsCompact (generatorsK k A B):=by
  apply (unitRankK_compact k).image
  apply continuous_matrix;intro i j
  exact (continuous_apply i).mul (continuous_star.comp (continuous_apply j))
theorem generatorsK_nonempty [Nonempty A][Nonempty B](k:ℕ)(hk:1≤k):
    (generatorsK k A B).Nonempty:=by
  let a:A:=Classical.arbitrary A
  let b:B:=Classical.arbitrary B
  let z:=prodVec (Pi.single a 1) (Pi.single b 1)
  refine ⟨dyad z z,z,⟨rankK_prod k hk _ _,?_⟩,rfl⟩
  change mass z=1
  have e:z=Pi.single (a,b) 1:=by
    funext ⟨i,j⟩;by_cases h:i=a <;> by_cases g:j=b <;> simp [z,prodVec,Pi.single_apply,h,g]
  rw [e]
  simp [mass,Pi.single_apply]
theorem generatorK_trace {k:ℕ}{X:Mat A B}(h:X∈generatorsK k A B):X.trace.re=1:=by
  obtain ⟨z,⟨_,hm⟩,rfl⟩:=h
  rw [trace_dyad,linf_mass,Complex.ofReal_re]
  exact hm

def baseParamsK(k:ℕ)(A B:Type*)[Fintype A][Fintype B]:
    Set ((Fin (arity A B)→ℝ)×(Fin (arity A B)→Mat A B)):=
  simplexSet (Fin (arity A B)) ×ˢ Set.pi Set.univ (fun _=>generatorsK k A B)
def baseSetK(k:ℕ)(A B:Type*)[Fintype A][Fintype B]:Set (Mat A B):=
  baseMap '' baseParamsK k A B
theorem baseK_compact(k:ℕ):IsCompact (baseSetK k A B):=by
  apply IsCompact.image _ baseMap_cont
  apply IsCompact.prod (simplex_compact _)
  apply isCompact_univ_pi
  intro i
  exact generatorsK_compact k
private theorem sum_extend_embedding {ι κ E:Type*}[Fintype ι][Fintype κ][AddCommMonoid E]
    (e:ι↪κ)(f:ι→E):(∑j:κ,Function.extend e f 0 j)=∑i:ι,f i:=by
  classical
  calc
    _=∑j∈univ.map e,Function.extend e f 0 j:=by
      symm;apply sum_subset (subset_univ _)
      intro j _ hj
      exact Function.extend_apply' _ _ _ (by simpa only [Finset.mem_map,Finset.mem_univ,true_and,not_exists] using hj)
    _=_:=by rw [sum_map];simp [e.injective.extend_apply]
theorem baseK_eq_convexHull [Nonempty A][Nonempty B](k:ℕ)(hk:1≤k):
    baseSetK k A B=convexHull ℝ (generatorsK k A B):=by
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
    obtain ⟨Y,hY⟩:=generatorsK_nonempty (A:=A) (B:=B) k hk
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

theorem baseK_trace {k:ℕ}{X:Mat A B}(h:X∈baseSetK k A B):X.trace.re=1:=by
  obtain ⟨p,hp,rfl⟩:=h
  simp only [baseMap,Matrix.trace_sum,Complex.re_sum,Matrix.trace_smul,Complex.smul_re]
  change (∑i,p.1 i*(p.2 i).trace.re)=1
  have e:∀i,(p.2 i).trace.re=1:=fun i=>generatorK_trace (hp.2 i (Set.mem_univ i))
  rw [show (fun i=>p.1 i*(p.2 i).trace.re)=p.1 from funext fun i=>by rw [e i,mul_one]]
  exact hp.1.2

def radialConeK(k:ℕ)(X:Mat A B):Prop:=∃r:ℝ,0≤r∧∃Y∈baseSetK k A B,X=r •Y
theorem radialK_zero [Nonempty A][Nonempty B](k:ℕ)(hk:1≤k):radialConeK k (0:Mat A B):=by
  obtain ⟨Y,hY⟩:=generatorsK_nonempty (A:=A) (B:=B) k hk
  refine ⟨0,le_rfl,Y,?_,by simp⟩
  rw [baseK_eq_convexHull k hk]
  exact subset_convexHull ℝ _ hY
theorem radialK_smul {k:ℕ}{X:Mat A B}(h:radialConeK k X)(r:ℝ)(hr:0≤r):radialConeK k (r •X):=by
  obtain ⟨s,hs,Y,hY,rfl⟩:=h
  exact ⟨r*s,mul_nonneg hr hs,Y,hY,by rw [smul_smul]⟩
theorem radialK_add [Nonempty A][Nonempty B]{k:ℕ}(hk:1≤k){X Y:Mat A B}
    (hx:radialConeK k X)(hy:radialConeK k Y):radialConeK k (X+Y):=by
  obtain ⟨r,hr,C,hC,rfl⟩:=hx
  obtain ⟨s,hs,D,hD,rfl⟩:=hy
  by_cases h:r+s=0
  · have r0:r=0:=by linarith
    have s0:s=0:=by linarith
    simpa [r0,s0] using (radialK_zero (A:=A) (B:=B) k hk)
  have p:0<r+s:=lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm h)
  let E:Mat A B:=(r/(r+s)) •C+(s/(r+s)) •D
  have hE:E∈baseSetK k A B:=by
    rw [baseK_eq_convexHull k hk] at hC hD ⊢
    exact (convex_convexHull ℝ (generatorsK k A B)) hC hD (div_nonneg hr p.le) (div_nonneg hs p.le) (by field_simp)
  refine ⟨r+s,p.le,E,hE,?_⟩
  unfold E
  rw [smul_add,smul_smul,smul_smul]
  congr 1 <;> field_simp
theorem radialK_sum [Nonempty A][Nonempty B]{I:Type*}[Fintype I]{k:ℕ}(hk:1≤k)
    (X:I→Mat A B)(h:∀i,radialConeK k (X i)):radialConeK k (∑i,X i):=by
  classical
  exact Finset.sum_induction X (radialConeK k) (fun _ _=>radialK_add hk) (radialK_zero k hk) (fun i _=>h i)

theorem radialK_ray [Nonempty A][Nonempty B]{k:ℕ}(hk:1≤k)(z:A×B→ℂ)(h:rankK k z):
    radialConeK k (dyad z z):=by
  obtain ⟨u,r,hu,hn⟩:=normalized_or_zero z
  rcases hn with ⟨rp,un⟩|⟨r0,u0⟩
  · have rn:(r:ℂ)≠0:=by exact_mod_cast rp.ne'
    have eq:u=((r:ℂ)⁻¹) •z:=by rw [hu,smul_smul,inv_mul_cancel₀ rn,one_smul]
    have hrank:rankK k u:=eq.symm ▸ rankK_smul k _ h
    have mass1:mass u=1:=by rw [linf_mass] at un;exact_mod_cast un
    have hg:dyad u u∈generatorsK k A B:=⟨u,⟨hrank,mass1⟩,rfl⟩
    refine ⟨r^2,sq_nonneg _,dyad u u,?_,?_⟩
    · rw [baseK_eq_convexHull k hk];exact subset_convexHull ℝ _ hg
    · rw [hu]
      ext i j;simp [dyad_apply,Complex.real_smul,Complex.ofReal_pow];ring
  · have z0:z=0:=by rw [hu,r0];simp
    rw [z0]
    have ee:dyad (0:A×B→ℂ) 0=0:=by ext i j;simp [dyad_apply]
    rw [ee]
    exact radialK_zero k hk

theorem radial_iff_SNk [Nonempty A][Nonempty B]{k:ℕ}(hk:1≤k)(X:Mat A B):
    radialConeK k X↔schmidtK k X:=by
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
    exact radialK_sum hk _ (fun i=>radialK_smul (radialK_ray hk _ (hz i)) _ (hw i))

theorem radialK_closed(k:ℕ):IsClosed {X:Mat A B|radialConeK k X}:=by
  letI : FirstCountableTopology (Mat A B):=inferInstanceAs (FirstCountableTopology ((A×B)→(A×B)→ℂ))
  rw [←isSeqClosed_iff_isClosed]
  intro X Q hX hlim
  choose r hr C hC hEq using fun n=>hX n
  have re (n:ℕ):r n=(X n).trace.re:=by
    rw [hEq n,Matrix.trace_smul,Complex.smul_re,baseK_trace (hC n),smul_eq_mul,mul_one]
  obtain ⟨Y,hY,σ,hσ,hl⟩:=(baseK_compact k).tendsto_subseq hC
  have ct:Continuous (fun X:Mat A B=>X.trace.re):=by unfold Matrix.trace;fun_prop
  have tr:Tendsto (fun n=>r (σ n)) atTop (𝓝 Q.trace.re):=by
    simp_rw [re]
    exact ct.continuousAt.tendsto.comp (hlim.comp hσ.tendsto_atTop)
  have p:Tendsto (fun n=>r (σ n) •C (σ n)) atTop (𝓝 (Q.trace.re •Y)):=tr.smul hl
  have eq:Q=Q.trace.re •Y:=by
    apply tendsto_nhds_unique (hlim.comp hσ.tendsto_atTop)
    simpa only [Function.comp_def,←hEq] using p
  exact ⟨Q.trace.re,isClosed_Ici.mem_of_tendsto tr (Eventually.of_forall fun n=>hr (σ n)),Y,hY,eq⟩

def kProperCone(A B:Type*)[Fintype A][Fintype B][DecidableEq A][DecidableEq B][Nonempty A][Nonempty B]
    (k:ℕ)(hk:1≤k):ProperCone ℝ (faceHilb (hermSpace A B)) where
  carrier:={x|radialConeK k ((entry (K:=A×B)).symm x.val)}
  zero_mem':=by simp;exact radialK_zero k hk
  add_mem':=by
    intro x y hx hy
    change radialConeK k ((entry (K:=A×B)).symm (x.val+y.val))
    rw [map_add];exact radialK_add hk hx hy
  smul_mem':=by
    intro r x hx
    change radialConeK k ((entry (K:=A×B)).symm ((r:ℝ) •x.val))
    rw [map_smul];exact radialK_smul hx _ r.property
  isClosed':=(radialK_closed k).preimage ((entry (K:=A×B)).symm.continuous.comp continuous_subtype_val)

/-- Genuine finite-sum cone separation; no generalized witness axiom. -/
theorem strict_kBP_separator [Nonempty A][Nonempty B]{k:ℕ}(hk:1≤k)
    {X:Mat A B}(hx:X.IsHermitian)(hne:¬schmidtK k X):
    ∃H:Mat A B,H.IsHermitian∧kBP k H∧(H*X).trace.re<0:=by
  let F:=hermSpace A B
  let Z:faceHilb F:=⟨entry X,Submodule.mem_map.mpr ⟨X,hx,rfl⟩⟩
  have hZ:Z∉kProperCone A B k hk:=by
    intro h
    apply hne
    apply (radial_iff_SNk hk X).mp
    change radialConeK k (entry.symm (entry X)) at h
    rw [entry.symm_apply_apply] at h
    exact h
  obtain ⟨w,hw,hn⟩:=ProperCone.hyperplane_separation' (E:=↥(faceHilb F)) (x₀:=Z) (kProperCone A B k hk) hZ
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
    have hm:e∈kProperCone A B k hk:=by
      change radialConeK k (entry.symm (entry Y))
      rw [entry.symm_apply_apply]
      exact radialK_ray hk _ hz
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
#print axioms radial_iff_SNk
#print axioms radialK_closed
#print axioms strict_kBP_separator
end
end SchmidtK

