module
public import LatticeLength
public import SharpPolygon
public import SharpRounding
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.GCDMonoid.Finset
@[expose] public section
namespace DouaiSharp
open Finset
variable {I C J:Type*} [DecidableEq I] [DecidableEq C]

def WeightedIndependent (S:Finset I) (u:I→J→ℝ) : Prop :=
  ∀v:I→ℝ, (∑i∈S,v i)=0 → (∀j,(∑i∈S,v i*u i j)=0) → ∀i∈S,v i=0

omit [DecidableEq I] in
theorem tilt_distance {S:Finset I} (b w:I→ℝ) (hb:∀i∈S,0<b i) (hp:∃i∈S,0<w i) :
    ∃ t:ℝ, 0<t ∧ (∀i∈S,0≤b i-t*w i) ∧ ∃i∈S,b i-t*w i=0 := by
  obtain ⟨p,hp',hpw⟩:=hp
  let T:=S.filter (fun i=>0<w i)
  have he:T.Nonempty:=⟨p,mem_filter.mpr ⟨hp',hpw⟩⟩
  obtain ⟨m,hm,hmin⟩:=exists_min_image T (fun i=>b i/w i) he
  obtain ⟨hms,hmw⟩:=mem_filter.mp hm
  let t:=b m/w m
  have ht:0<t:=div_pos (hb m hms) hmw
  refine ⟨t,ht,?_,m,hms,?_⟩
  · intro i hi;by_cases pos:0<w i
    · have h: t≤b i/w i := hmin i (mem_filter.mpr ⟨hi,pos⟩)
      exact sub_nonneg.mpr ((le_div_iff₀ pos).mp h)
    · linarith [mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt pos),hb i hi]
  · dsimp [t];field_simp;simp

omit [DecidableEq I] in
theorem penalty_binary (A:Finset I) (c:I→C) (x y:I→ℝ) {v w:ℝ}
    (hv:0≤v) (hw:0≤w) (h:v+w=1) :
    penalty A c (fun i=>v*x i+w*y i) ≤ v*penalty A c x+w*penalty A c y := by
  let a:=fun t:Bool=>if t then w else v
  let b:=fun t:Bool=>if t then y else x
  have hh:=penalty_mixture A c (univ:Finset Bool) a b (by intro t _;cases t <;> simp [a,hv,hw])
    (by simpa [a,add_comm] using h)
  simpa [a,b,add_comm] using hh

/-- A convex threshold which holds on affinely independent feasible supports
holds on all balanced masses. Proof by eliminating one positive coordinate
with a pair of opposed feasible perturbations. -/
theorem penalty_extremal (A:Finset I) (c:I→C) (u:I→J→ℝ) (B:ℝ)
    (terminal : ∀ b:I→ℝ, (∀i∈A,0≤b i) → (∑i∈A,b i)=1 →
      (∀j,(∑i∈A,b i*u i j)=0) → WeightedIndependent (A.filter (0<b ·)) u →
      penalty A c b < B)
    (b:I→ℝ) (hb:∀i∈A,0≤b i) (ht:(∑i∈A,b i)=1) (hbal:∀j,(∑i∈A,b i*u i j)=0) :
    penalty A c b < B := by
  classical
  let support:=fun b:I→ℝ=>A.filter (0<b ·)
  generalize he:(support b).card=k
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    let S:=support b
    by_cases independent:WeightedIndependent S u
    · exact terminal b hb ht hbal independent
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
    have hx:penalty A c X<B:=ih (support X).card (he ▸ card_lt_card ((ssubset_iff_of_subset Xs).mpr ⟨p,hp,px⟩)) X Xp Xt Xv rfl
    have hy:penalty A c Y<B:=ih (support Y).card (he ▸ card_lt_card ((ssubset_iff_of_subset Ys).mpr ⟨q,hq,py⟩)) Y Yp Yt Yv rfl
    let T:=s/(s+t)
    let U:=t/(s+t)
    have hsum:0<s+t:=by linarith
    have hT':0<T:=div_pos hS hsum
    have hU':0<U:=div_pos hT hsum
    have one:T+U=1:=by dsimp [T,U];field_simp
    have ce (i:I) : T*X i+U*Y i=b i:=by dsimp [T,U,X,Y];field_simp;ring
    have cmp:=penalty_binary A c X Y hT'.le hU'.le one
    simp_rw [ce] at cmp
    calc
      _ ≤ _ := cmp
      _ < T*B+U*B := add_lt_add (mul_lt_mul_of_pos_left hx hT') (mul_lt_mul_of_pos_left hy hU')
      _ = _ := by rw [← add_mul,one,one_mul]


/-- Coordinatewise affine independence on a finite support, reordered by an
arbitrary equivalence to a standard index type. -/
theorem affine_of_weighted {S:Finset I} {K:Type*} [Fintype K] (e:K≃S)
    (u:I→J→ℝ) (h:WeightedIndependent S u) :
    AffineIndependent ℝ (fun i:K=>u (e i)) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w h0 hv i
  rw [univ.weightedVSub_eq_linear_combination h0] at hv
  let v:=fun p:I=>if hp:p∈S then w (e.symm ⟨p,hp⟩) else 0
  have ee (k:K):v (e k)=w k:=by simp [v,(e k).property]
  have sums (f:I→ℝ): (∑j∈S,f j) = ∑k:K,f (e k) :=
    (S.sum_subtype (fun _=>Iff.rfl) f).trans (e.sum_comp (fun j:S=>f j)).symm
  have h1:(∑j∈S,v j)=0:=by rw [sums];simp only [ee];exact h0
  have h2(j:J):(∑p∈S,v p*u p j)=0:=by
    rw [sums];simp only [ee]
    have :=congrFun hv j
    rw [Finset.sum_apply j univ (fun i:K=>w i • u (e i))] at this
    exact this
  have hi:=h v h1 h2 (e i) (e i).property
  simpa only [ee] using hi

theorem greedy_bound_all {d:ℕ} (hd:1≤d) (v:ℝ)
    (h:v≤(∑i∈range (d+1),(model d i)^2)-2*model d 0*model d d) : v<squareSeries := by
  by_cases hh:2≤d
  · exact (greedy_sharp hh v h).trans_le (prefix_le_series _)
  have he:d=1:=by omega
  subst d
  norm_num [sum_range_succ,model,term,den] at h
  have H:=prefix_le_series 1
  norm_num [sum_range_succ,term,den] at H
  linarith

/-- Eliminate unsupported zeros, sort the remaining barycentric coordinates,
pass to the actual integer simplex and transport the parity score back. -/
theorem terminal_sparse {n:ℕ} {V:Type*} (A:Finset I) (u:I→Fin n→ℤ) (x:V→Fin n→ℤ)
    (b:I→ℝ) (hb:∀i∈A,0≤b i) (ht:(∑i∈A,b i)=1)
    (hbal:∀j,(∑i∈A,b i*(u i j:ℝ))=0)
    (indep:WeightedIndependent (A.filter (0<b ·)) (fun i j=>(u i j:ℝ)))
    (hw:∀i∈A,∀v,DouaiVariance.dotZ (u i) (x v)≤1)
    (hu:∀i∈A,u i≠0)
    (hsep:∀z:Fin n→ℤ,z≠0→∃v,0<DouaiVariance.dotZ z (x v)) :
    penalty A (fun i=>fun j=>(u i j:ZMod 2)) b < squareSeries := by
  classical
  let S:=A.filter (0<b ·)
  have incl:S⊆A:=filter_subset _ _
  have ssum (f:I→ℝ) (hf:∀i∈A,b i=0→f i=0):(∑i∈S,f i)=∑i∈A,f i:=by
    apply sum_filter_of_ne;intro i hi hne
    exact lt_of_le_of_ne (hb i hi) (fun he=>hne (hf i hi he.symm))
  have pos(i)(hi:i∈S):0<b i:=(mem_filter.mp hi).2
  have sm : (∑i∈S,b i)=1:=(ssum b (fun _ _ h=>h)).trans ht
  have sb(j:Fin n):(∑i∈S,b i*(u i j:ℝ))=0:=(ssum _ (fun _ _ h=>by rw [h,zero_mul])).trans (hbal j)
  have nn:S.Nonempty:=by by_contra! h;simp [h] at sm
  have size:2≤S.card:=by
    by_contra! h
    obtain ⟨p,hp⟩:=card_eq_one.mp (show S.card=1 by have :=card_pos.mpr nn;omega)
    have hbp:b p=1:=by simpa [hp] using sm
    have hpS:p∈S:=by simp [hp]
    apply hu p (incl hpS)
    funext j
    have hh:=sb j;simpa [hp,hbp] using hh
  let d:=S.card-1
  have hd:1≤d:=by dsimp [d];omega
  have hN:d+1=S.card:=by dsimp [d];omega
  let t:Fin (d+1)≃S:=Fintype.equivOfCardEq (by simpa using hN)
  let e:Fin (d+1)≃S:=(Tuple.sortDesc (fun i=>b (t i))).trans t
  let pick:=fun i:ℕ=>(e (Fin.ofNat (d+1) i):I)
  have pfin (i:Fin (d+1)):pick i=(e i:I):=by simp [pick,Fin.ofNat_eq_cast]
  have pp(i):pick i∈S:=(e _).property
  have sr(f:I→ℝ):(∑i∈S,f i)=∑j∈range (d+1),f (pick j):=by
    rw [← Fin.sum_univ_eq_sum_range (fun j=>f (pick j))]
    simp only [pfin]
    exact (S.sum_subtype (fun _=>Iff.rfl) f).trans (e.sum_comp (fun j:S=>f j)).symm
  let a:= fun i=>b (pick i)
  let N:=fun i=>u (pick i)
  have pa(i)(hi:i≤d):0<a i:=pos _ (pp _)
  have po(i)(hi:i<d):a (i+1)≤a i:=by
    have h1:(Fin.ofNat (d+1) i) ≤ Fin.ofNat (d+1) (i+1) := by
      apply Fin.le_iff_val_le_val.mpr
      simp only [Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];omega
    exact Tuple.antitone_sortDesc (fun i=>b (t i)) h1
  have atot:pref a (d+1)=1:=(sr b).symm.trans sm
  have abal(j:Fin n):(∑i∈range (d+1),a i*(N i j:ℝ))=0:=(sr _).symm.trans (sb j)
  have ha:AffineIndependent ℝ (fun i:Fin (d+1)=>fun j:Fin n=>(N i j:ℝ)):=by
    simp only [N,pfin];exact affine_of_weighted e _ indep
  have Huni:=DouaiVariance.strictUnique_of_vertices (I:=Fin (d+1)) (fun i=>N i) x (fun i=>a i)
    ((Fin.sum_univ_eq_sum_range a (d+1)).trans atot)
    (fun j=>(Fin.sum_univ_eq_sum_range (fun i=>a i*(N i j:ℝ)) _).trans (abal j))
    (fun i v=>hw _ (incl (pp _)) v) hsep
  have hsq:(∑i∈A,(b i)^2)=∑i∈range (d+1),(a i)^2:= (ssum _ (fun _ _ h=>by simp [h])).symm.trans (sr _)
  rcases greedy_or_small hd a pa po atot (rounding_of_simplex N a atot abal ha Huni) with sml|eq
  · exact (penalty_le _ _ hb).trans_lt (hsq ▸ sml)
  have heq:(∑i∈range (d+1),(a i)^2)=∑i∈range (d+1),(model d i)^2:=by
    apply sum_congr rfl;intro i hi;rw [eq i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have mb(j:Fin n):(∑i∈range (d+1),model d i*(N i j:ℝ))=0:=by
    rw [←abal j];apply sum_congr rfl;intro i hi;rw [eq i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have lab:(fun j=>(u (pick 0) j:ZMod 2))=fun j=>(u (pick d) j:ZMod 2):=
    funext (fun j=> greedy_collision_of_balance (d:=d) (by omega) (fun i=>N i j) (mb j))
  have neq:pick 0≠pick d:=by
    intro same
    have h:=e.injective (Subtype.ext same)
    have hh:=congrArg Fin.val h
    simp at hh
    omega
  have hp:=penalty_pair (fun i=>fun j=>(u i j:ZMod 2)) b hb (incl (pp 0)) (incl (pp d)) neq lab
  apply greedy_bound_all hd
  rw [hsq,heq] at hp
  change _ ≤ _ - 2*a 0*a d at hp
  simpa only [eq 0 (by omega),eq d (le_refl d)] using hp



/-- Sharp variance reduction for the actual complete finite lattice-normal
configuration. Uses neither simplex index/volume bounds nor a simplex cover
as hypotheses. Only the two external analytic and Ehrhart bridges remain. -/
theorem sharp_lattice_ridge_bound {n:ℕ} {V:Type*} (A:Finset I) (u:I→Fin n→ℤ) (x:V→Fin n→ℤ)
    (a:I→ℝ) (M:I→I→ℝ)
    (ha:∀i∈A,0≤a i) (ht:(∑i∈A,a i)=1) (hbal:∀j,(∑i∈A,a i*(u i j:ℝ))=0)
    (hw:∀i∈A,∀v,DouaiVariance.dotZ (u i) (x v)≤1)
    (hu:∀i∈A,u i≠0) (hdist:∀i∈A,∀j∈A,i≠j→u i≠u j)
    (hsep:∀z:Fin n→ℤ,z≠0→∃v,0<DouaiVariance.dotZ z (x v))
    (hm:∀i∈A,∀j∈A,i≠j→0≤M i j) (mass:(∑i∈A,∑j∈A,M i j)=1)
    (psd:∀y:I→ℝ,(∑i∈A,∑j∈A,M i j*(y i*y j))≤(∑i∈A,a i*y i)^2) :
    sharpConstant < (∑i∈A,∑j∈A,if i=j then 0 else
        M i j*(latticeLength (u i) (u j):ℝ)^2)/12 := by
  classical
  let c:=fun i=>fun j=>(u i j:ZMod 2)
  have he:=penalty_extremal A c (fun i j=>(u i j:ℝ)) squareSeries
    (fun b hb ht hv hi=>terminal_sparse A u x b hb ht hv hi hw hu hsep) a ha ht hbal
  have g:=variance_ge_one_sub_penalty A c a M (fun i j=>(latticeLength (u i) (u j):ℝ)) ha hm mass psd (by
    intro i hi j hj hij _
    have hl := length_pos (hdist i hi j hj hij)
    by_cases h:c i=c j
    · simp [h]
      have hdvd := even_length (u:=u i) (v:=u j) (fun k=>congrFun h k)
      have h2: 2≤latticeLength (u i) (u j) := Nat.le_of_dvd hl hdvd
      have h2':(2:ℝ)≤latticeLength (u i) (u j):=by exact_mod_cast h2
      nlinarith [sq_nonneg ((latticeLength (u i) (u j):ℝ)-1)]
    · simp [h]
      have h1:(1:ℝ)≤latticeLength (u i) (u j):=by exact_mod_cast hl
      nlinarith [sq_nonneg ((latticeLength (u i) (u j):ℝ)-1)])
  dsimp [sharpConstant];linarith

end DouaiSharp
#print axioms DouaiSharp.penalty_extremal

#print axioms DouaiSharp.terminal_sparse
#print axioms DouaiSharp.sharp_lattice_ridge_bound
