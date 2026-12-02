module
public import MonotoneGeometry
public import DangerousFull
public import ResidualRidge
public import PenaltyReindex
@[expose] public section
namespace DouaiSharp
open Finset DouaiBarycentric DouaiStellar DouaiStar Matrix

theorem sorted_terminal {m:ℕ} (hm:2≤m) (P:ReflexiveHV (Fin (m+2)))
    (exp:∀ u∈P.normals,exposedAt P.normals u)
    (b:(Fin (m+2)→ℤ)→ℝ)
    (hb:∀ i∈P.normals,0≤b i)
    (ht:(∑i∈P.normals,b i)=1)
    (hbal:∀j,∑i∈P.normals,b i*(i j:ℝ)=0)
    (indep:WeightedIndependent (P.normals.filter (0<b ·)) (fun i j=>(i j:ℝ)))
    (fullscore:∀ (u:ℕ→Fin (m+2)→ℤ) (a:ℕ→ℝ),
       (∀i≤m+2,u i∈P.normals) →
       (∀i≤m+2,0<a i) →
       (∀i<m+2,a (i+1)≤a i) →
       pref a (m+3)=1 →
       (∀j,∑ i∈range (m+3),a i*(u i j:ℝ)=0) →
       AffineIndependent ℝ (fun i:Fin (m+3)=>fun j:Fin (m+2)=>(u i j:ℝ)) →
       cut (m+1)<penalty (range (m+3)) (residue u) a →
       penalty (range (m+3)) (residue u) a-cut (m+1)≤edgeSurplus P.normals (ridgeMatrix P.normals)) :
    penalty P.normals parityClass b≤cut (m+1)+edgeSurplus P.normals (ridgeMatrix P.normals) := by
  classical
  let A:=P.normals
  let S:=A.filter (0<b ·)
  obtain ⟨_,_,_,_,off⟩:=hv_weights_normalized P A (Subset.refl _) rfl exp
  have es0:0≤edgeSurplus A (ridgeMatrix A):=edgeSurplus_nonneg A _ off
  by_cases high:cut (m+1)<penalty A parityClass b
  · have incl:S⊆A:=filter_subset _ _
    have ssum (f:(Fin (m+2)→ℤ)→ℝ) (hf:∀i∈A,b i=0→f i=0):(∑i∈S,f i)=∑i∈A,f i:=by
      apply sum_filter_of_ne;intro i hi hne
      exact lt_of_le_of_ne (hb i hi) (fun he=>hne (hf i hi he.symm))
    have pos(i)(hi:i∈S):0<b i:=(mem_filter.mp hi).2
    have sm : (∑i∈S,b i)=1:=(ssum b (fun _ _ h=>h)).trans ht
    have sb(j:Fin (m+2)):(∑i∈S,b i*(i j:ℝ))=0:=(ssum _ (fun _ _ h=>by rw [h,zero_mul])).trans (hbal j)
    have nn:S.Nonempty:=by by_contra! h;simp [h] at sm
    have size:2≤S.card:=by
      by_contra! h
      obtain ⟨p,hp⟩:=card_eq_one.mp (show S.card=1 by have :=card_pos.mpr nn;omega)
      have hbp:b p=1:=by simpa [hp] using sm
      have hpS:p∈S:=by simp [hp]
      have pe:p=0:=by
        funext j
        have hh:=sb j;simpa [hp,hbp] using hh
      obtain ⟨x,hx,_⟩:=exp p (incl hpS)
      subst p
      have H:(castVec (0:Fin (m+2)→ℤ))=0:=by ext;simp [castVec]
      rw [H,zero_dotProduct] at hx
      norm_num at hx
    let d:=S.card-1
    have hd:1≤d:=by dsimp [d];omega
    have hN:d+1=S.card:=by dsimp [d];omega
    let t:Fin (d+1)≃S:=Fintype.equivOfCardEq (by simpa using hN)
    let e:Fin (d+1)≃S:=(Tuple.sortDesc (fun i=>b (t i))).trans t
    let pick:=fun i:ℕ=>(e (Fin.ofNat (d+1) i):Fin (m+2)→ℤ)
    have pfin (i:Fin (d+1)):pick i=(e i:Fin (m+2)→ℤ):=by simp [pick,Fin.ofNat_eq_cast]
    have pp(i):pick i∈S:=(e _).property
    have sr(f:(Fin (m+2)→ℤ)→ℝ):(∑i∈S,f i)=∑j∈range (d+1),f (pick j):=by
      rw [← Fin.sum_univ_eq_sum_range (fun j=>f (pick j))]
      simp only [pfin]
      exact (S.sum_subtype (fun _=>Iff.rfl) f).trans (e.sum_comp (fun j:S=>f j)).symm
    let a:= fun i=>b (pick i)
    have pa(i)(hi:i≤d):0<a i:=pos _ (pp _)
    have po(i)(hi:i<d):a (i+1)≤a i:=by
      have h1:(Fin.ofNat (d+1) i) ≤ Fin.ofNat (d+1) (i+1) := by
        apply Fin.le_iff_val_le_val.mpr
        simp only [Fin.val_ofNat]
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)];omega
      exact Tuple.antitone_sortDesc (fun i=>b (t i)) h1
    have atot:pref a (d+1)=1:=(sr b).symm.trans sm
    have abal(j:Fin (m+2)):(∑i∈range (d+1),a i*(pick i j:ℝ))=0:=(sr _).symm.trans (sb j)
    have ha:AffineIndependent ℝ (fun i:Fin (d+1)=>fun j:Fin (m+2)=>(pick i j:ℝ)):=by
      simp only [pfin];exact affine_of_weighted e _ indep
    have hdn:d≤m+2:=by
      have H:=((affineIndependent_iff_linearIndependent_vsub ℝ _ (Fin.last d)).mp ha).fintype_card_le_finrank
      simpa [Fintype.card_subtype_compl] using H
    have Hpen:penalty A parityClass b=penalty (range (d+1)) (residue pick) a :=
      penalty_reindex_positive A parityClass b hb d e
    rw [Hpen] at high
    have hw:∀i≤d,∀v:↥P.vertices,DouaiVariance.dotZ (pick i) v.val≤1:=by
      intro i hi v
      have H:=P.vertex_bound (pick i) (incl (pp i)) v.val v.property
      change (∑j,(pick i j:ℝ)*(v.val j:ℝ))≤1 at H
      exact_mod_cast H
    have hsep:∀z:Fin (m+2)→ℤ,z≠0→∃v:↥P.vertices,0<DouaiVariance.dotZ z v.val:=by
      intro z nz;obtain ⟨v,hv,gt⟩:=hv_separating_vertices P z nz;exact ⟨⟨v,hv⟩,gt⟩
    have hfull:=dangerous_circuit_full (k:=m+1) (by omega) hd (by omega) pick
      (fun v:↥P.vertices=>v.val) a pa po atot abal ha hw hsep high
    have he:d=m+2:=by omega
    have hr:d+1=m+3:=by omega
    have hA:∀ i≤m+2,pick i∈P.normals:=fun i _=>incl (pp i)
    have hpos:∀ i≤m+2,0<a i:=fun i hi=>pa i (by omega)
    have hdesc:∀ i<m+2,a (i+1)≤a i:=fun i hi=>po i (by omega)
    have htot:pref a (m+3)=1:=by rw [←hr];exact atot
    have hbal':∀j,∑i∈range (m+3),a i*(pick i j:ℝ)=0:=by rw [←hr];exact abal
    have ha':AffineIndependent ℝ (fun i:Fin (m+3)=>fun j:Fin (m+2)=>(pick i j:ℝ)):=by
      rw [←hr];exact ha
    have high':cut (m+1)<penalty (range (m+3)) (residue pick) a:=by rw [←hr];exact high
    have hg:=fullscore pick a hA hpos hdesc htot hbal' ha' high'
    rw [←hr,←Hpen] at hg
    change penalty A parityClass b≤cut (m+1)+edgeSurplus A (ridgeMatrix A)
    linarith
  · have hle:penalty A parityClass b≤cut (m+1):=le_of_not_gt high
    change penalty A parityClass b≤cut (m+1)+edgeSurplus A (ridgeMatrix A)
    linarith
end DouaiSharp
#print axioms DouaiSharp.sorted_terminal
