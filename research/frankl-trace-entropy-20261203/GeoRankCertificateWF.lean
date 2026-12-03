import GeoTraceEntropyWF
import FiniteMinmaxWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace FranklGeo
open FranklWeighted
variable {I V:Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Uniform finite profile inequality before finite sampling/minimax. -/
theorem rank_profile_linear (noEmpty:Bool) (c:ℝ) (hc:0<c) (hc1:c<1)
    (hu:UniformBound noEmpty c) (W:I→Finset (Finset V)) (hI:0<Fintype.card I)
    (hV:Nonempty V) (huc:∀ i,UnionClosed (W i)) (hne:∀ i,(W i).Nonempty)
    (M:ℕ) (hM:1<M)
    (hcap:∀ S:Finset I,S.Nonempty→(FranklJoinImage.cross W S).card≤M) :
    ∃ x:V,c-1 ≤ (∑ i:I, (rate (W i) x-Real.log ((W i).card:ℝ)/Real.log (M:ℝ)))/Fintype.card I := by
  classical
  let L:ℝ := (∑ i:I,Real.log ((W i).card:ℝ))/Fintype.card I
  let C:ℝ := Real.log (M:ℝ)
  let f (x:V):ℝ := (∑ i:I,rate (W i) x)/Fintype.card I
  have hC:0<C := Real.log_pos (by exact_mod_cast hM)
  have hIR:0<(Fintype.card I:ℝ) := by exact_mod_cast hI
  have hLC:L≤C := by
    have hr (i:I): (W i).card≤M := by
      have h:=hcap {i} (Finset.singleton_nonempty i)
      rwa [FranklJoinImage.cross_single W hne] at h
    dsimp [L]
    rw [div_le_iff₀ hIR]
    calc
      _ ≤ ∑ i:I,C := Finset.sum_le_sum (fun i _=>Real.log_le_log
        (by exact_mod_cast Finset.card_pos.mpr (hne i)) (by exact_mod_cast hr i))
      _ = _ := by simp [mul_comm]
  obtain ⟨x,hx,hmax⟩:=Finset.univ.exists_max_image f (by let _ := hV; exact Finset.univ_nonempty)
  let p:=f x
  have hp:0≤p := div_nonneg (Finset.sum_nonneg (fun i _=>show 0≤rate (W i) x by unfold rate; positivity)) hIR.le
  have hprof (y:V):(∑ i:I,rate (W i) y)≤p*Fintype.card I :=
    (div_le_iff₀ hIR).mp (hmax y (Finset.mem_univ _))
  have hR : L/C≤1-c+p := by
    by_cases hpc:p<c
    · have h := rank_profile_transfer noEmpty c p hc hc1 hp hpc hu W hI huc hne M hcap hprof
      have h' : L/C≤(1-c)/(1-p) := (div_le_iff₀ hC).mpr (by simpa [L,C] using h)
      exact h'.trans (by rw [div_le_iff₀ (by linarith : 0<1-p)]; nlinarith [mul_nonneg hp (sub_nonneg.mpr hpc.le)])
    · exact ((div_le_one hC).mpr hLC).trans (by linarith)
  refine ⟨x,?_⟩
  rw [Finset.sum_sub_distrib,sub_div]
  have hs : (∑ i:I, Real.log ((W i).card:ℝ)/Real.log (M:ℝ)) =
      (∑ i:I,Real.log ((W i).card:ℝ))/Real.log (M:ℝ) := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [hs]
  change c-1≤p-(∑ i:I,Real.log ((W i).card:ℝ))/C/Fintype.card I
  have he : (∑ i:I,Real.log ((W i).card:ℝ))/C/Fintype.card I=L/C := by dsimp [L]; ring
  rw [he]; linarith

/-- A common entropy-penalized certificate for all labelled UC fibres
of bounded multiway rank, including arbitrary real convex mixtures. -/
theorem rank_profile_certificate (noEmpty:Bool) (c:ℝ) (hc:0<c) (hc1:c<1)
    (hu:UniformBound noEmpty c) (W:I→Finset (Finset V)) (hI:Nonempty I)
    (hV:Nonempty V) (huc:∀ i,UnionClosed (W i)) (hne:∀ i,(W i).Nonempty)
    (M:ℕ) (hM:1<M)
    (hcap:∀ S:Finset I,S.Nonempty→(FranklJoinImage.cross W S).card≤M) :
    ∃ lmb:V→ℝ,(∀ x,0≤lmb x) ∧ (∑ x,lmb x=1) ∧
      ∀ i,Real.log ((W i).card:ℝ)/Real.log (M:ℝ)-(1-c)≤∑ x,lmb x*rate (W i) x := by
  classical
  let r (i:I):ℝ := Real.log ((W i).card:ℝ)/Real.log (M:ℝ)
  let f (i:I) (x:V):ℝ := rate (W i) x-r i
  have hC:0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hr (i:I):0≤r i ∧ r i≤1 := by
    have hpos:1≤(W i).card:=Finset.card_pos.mpr (hne i)
    have h:=hcap {i} (Finset.singleton_nonempty i)
    rw [FranklJoinImage.cross_single W hne] at h
    constructor
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpos)) hC.le
    · exact (div_le_one hC).mpr (Real.log_le_log (by positivity) (by exact_mod_cast h))
  have hp (x:V) (i:I):0≤rate (W i) x ∧ rate (W i) x≤1 := ⟨by unfold rate; positivity,rate_le_one _ (hne i) _⟩
  have hmixed : ∀ w:I→ℝ,(∀ i,0≤w i)→(∑ i,w i=1)→ ∃ x, c-1≤∑ i,w i*f i x := by
    intro w hw hw1
    by_contra! fail
    have hPos : (Finset.univ:Finset V).Nonempty := by let _ := hV; exact Finset.univ_nonempty
    obtain ⟨x,hx,hmax⟩ := Finset.univ.exists_max_image (fun x=>∑ i,w i*f i x) hPos
    let δ := (c-1-(∑ i,w i*f i x))/4
    have hd:0<δ := by dsimp [δ]; linarith [fail x]
    let g (x:V) (i:I):ℝ := (f i x+1)/2
    have hg (x:V) (i:I):0≤g x i ∧ g x i≤1 := by
      dsimp [g,f]
      constructor <;> linarith [(hr i).1,(hr i).2,(hp x i).1,(hp x i).2]
    obtain ⟨m,hm⟩:=exists_nat_gt ((Fintype.card V:ℝ)/δ^2)
    have hmR:0<(m:ℝ) := (div_nonneg (by positivity) (sq_nonneg δ)).trans_lt hm
    have hm0:0<m := by exact_mod_cast hmR
    have hsize:(Fintype.card V:ℝ)≤(m:ℝ)*δ^2 :=
      ((div_lt_iff₀ (sq_pos_of_pos hd)).mp hm).le
    obtain ⟨a,ha⟩ := FranklJoinImage.sample_approx w hw hw1 g hg m hm0 δ hd hsize
    have hcap' (S:Finset (Fin m)) (hS:S.Nonempty): (FranklJoinImage.cross (W∘a) S).card≤M :=
      (Finset.card_le_card (cross_map_subset W huc hne (W∘a) a S (fun _ _=>rfl))).trans
        (hcap (S.image a) (hS.image _))
    obtain ⟨y,hy⟩ := rank_profile_linear noEmpty c hc hc1 hu (W∘a) (by simpa using hm0) hV
      (fun i=>huc (a i)) (fun i=>hne (a i)) M hM hcap'
    have hge := (le_div_iff₀ hmR).mp (show c-1≤(∑ j:Fin m,f (a j) y)/m by simpa [f,r,Function.comp_def] using hy)
    have hh := ha y
    have e1 : (∑ j:Fin m,g y (a j))=((∑ j:Fin m,f (a j) y)+(m:ℝ))/2 := by
      simp [g,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,nsmul_eq_mul]
    have e2 : (∑ i,w i*g y i)=((∑ i,w i*f i y)+1)/2 := by
      simp [g,div_eq_mul_inv,←mul_assoc,←Finset.sum_mul,mul_add,Finset.sum_add_distrib,hw1]
    rw [e1,e2] at hh
    have hbad := hmax y (Finset.mem_univ y)
    have hd' : (∑ i,w i*f i x)+4*δ=c-1 := by dsimp [δ]; ring
    nlinarith [mul_le_mul_of_nonneg_right hbad hmR.le,mul_pos hd hmR]
  obtain ⟨lmb,hlmb,hlmb1,h⟩ := FranklJoinImage.finite_minmax (c-1) f hI hmixed
  refine ⟨lmb,hlmb,hlmb1,fun i=>?_⟩
  have hh:=h i
  simp only [f,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hlmb1,one_mul] at hh
  dsimp [r] at hh
  linarith

/-- One fixed coordinate weighting tests every nonempty UC subfamily of F.
The penalty is precisely the logarithmic relative rank loss. -/
theorem subfamily_rank_certificate (noEmpty:Bool) (c:ℝ) (hc:0<c) (hc1:c<1)
    (hu:UniformBound noEmpty c) (F:Finset (Finset V)) (hF:UnionClosed F)
    (hnt:NontrivialSupport F) (hN:1<F.card) :
    ∃ lmb:V→ℝ,(∀ x,0≤lmb x) ∧ (∑ x,lmb x=1) ∧
      ∀ W:Finset (Finset V),W⊆F→W.Nonempty→UnionClosed W→
        c+Real.log ((W.card:ℝ)/F.card)/Real.log (F.card:ℝ)≤∑ x,lmb x*rate W x := by
  classical
  let I := {W:Finset (Finset V) // W⊆F ∧ W.Nonempty ∧ UnionClosed W}
  have hI : Nonempty I := ⟨⟨F,Finset.Subset.refl F,Finset.card_pos.mp (by omega),hF⟩⟩
  have hV:Nonempty V := by obtain ⟨A,hA,x,hx⟩:=hnt; exact ⟨x⟩
  let W (i:I):Finset (Finset V) := i.val
  have hcap (S:Finset I) (hS:S.Nonempty) : (FranklJoinImage.cross W S).card≤F.card := by
    apply Finset.card_le_card
    intro A hA
    obtain ⟨a,rfl⟩ := FranklJoinImage.mem_cross.mp hA
    exact uc_biUnion F hF S hS (fun i=>(a i).val) (fun i _=>i.prop.1 (a i).prop)
  obtain ⟨lmb,hn,h1,h⟩:=rank_profile_certificate noEmpty c hc hc1 hu W hI hV
    (fun i=>i.prop.2.2) (fun i=>i.prop.2.1) F.card hN hcap
  refine ⟨lmb,hn,h1,fun W' hsub hne huc=>?_⟩
  have hh:=h ⟨W',hsub,hne,huc⟩
  change Real.log (W'.card:ℝ)/Real.log (F.card:ℝ)-(1-c)≤_ at hh
  rw [Real.log_div (by exact_mod_cast (Finset.card_pos.mpr hne).ne') (by exact_mod_cast (show F.card≠0 by omega))]
  have he:Real.log (F.card:ℝ)≠0 := (Real.log_pos (by exact_mod_cast hN)).ne'
  rw [sub_div,div_self he]
  linarith

#print axioms subfamily_rank_certificate
#print axioms rank_profile_certificate
end FranklGeo
