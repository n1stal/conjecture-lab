module
public import MonotoneProduct
@[expose] public section
namespace DouaiSharp
open Finset
variable {I:Type*} [DecidableEq I]
def GoodCircuit {n:ℕ}(A:Finset I)(u:I→Fin n→ℤ):Prop:=
 ∃ p:Fin (n+1)→I, ∃ b:Fin (n+1)→ℝ,
 (∀i,p i∈A) ∧ (∀i,0<b i) ∧ (∑i,b i)=1 ∧ (∀j,∑i,b i*(u (p i) j:ℝ)=0) ∧
 AffineIndependent ℝ (fun i=>fun j=>(u (p i) j:ℝ)) ∧ 1/(2*(den n:ℝ))≤∏i:Fin n,b i.castSucc
theorem greedy_cut_all {d:ℕ}(hd:1≤d)(v:ℝ)
  (h:v≤(∑i∈range (d+1),(model d i)^2)-2*model d 0*model d d) : v≤cut d:=by
  rw [model_square_sum] at h
  have e:model d 0=1/2:=by norm_num [model,show 0<d by omega,term,den]
  rw [e] at h
  simp only [model,lt_self_iff_false,ite_false] at h
  have dd:(2:ℝ)≤den d:=by exact_mod_cast den_mono hd
  have ddpos:(0:ℝ)<den d:=by exact_mod_cast den_pos d
  have he:2/(den d:ℝ)^2≤1/(den d:ℝ):=by
    apply (div_le_div_iff₀ (by positivity) ddpos).mpr
    nlinarith [mul_nonneg ddpos.le (sub_nonneg.mpr dd)]
  unfold cut pref; dsimp only; ring_nf at h he ⊢; linarith
theorem terminal_high_circuit {n:ℕ} {V:Type*} (A:Finset I) (u:I→Fin n→ℤ) (x:V→Fin n→ℤ)
    (b:I→ℝ) (hb:∀i∈A,0≤b i) (ht:(∑i∈A,b i)=1)
    (hbal:∀j,(∑i∈A,b i*(u i j:ℝ))=0)
    (indep:WeightedIndependent (A.filter (0<b ·)) (fun i j=>(u i j:ℝ)))
    (hw:∀i∈A,∀v,DouaiVariance.dotZ (u i) (x v)≤1)
    (hu:∀i∈A,u i≠0)
    (hsep:∀z:Fin n→ℤ,z≠0→∃v,0<DouaiVariance.dotZ z (x v))
    (hn:2≤n)(hh:cut n<penalty A (fun i=>fun j=>(u i j:ZMod 2)) b) :
    GoodCircuit A u := by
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
  have hdn:d≤n:=by
    have H:=((affineIndependent_iff_linearIndependent_vsub ℝ _ (Fin.last d)).mp ha).fintype_card_le_finrank
    simpa [Fintype.card_subtype_compl] using H
  have hs:cut n<∑i∈range (d+1),(a i)^2 := by rw [←hsq];exact hh.trans_le (penalty_le _ _ hb)
  rcases cut_rigidity hd hn hdn a pa po atot (rounding_of_simplex N a atot abal ha Huni) hs with eq|⟨full,win⟩
  ·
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
    apply False.elim (not_lt_of_ge ((greedy_cut_all hd _ _).trans (cut_mono hdn)) hh)
    rw [hsq,heq] at hp
    change _ ≤ _ - 2*a 0*a d at hp
    simpa only [eq 0 (by omega),eq d (le_refl d)] using hp
  
  · subst n
    refine ⟨fun i=>pick i,fun i=>a i,fun i=>incl (pp _),fun i=>pa _ (by omega),
      (Fin.sum_univ_eq_sum_range a (d+1)).trans atot, fun j=>(Fin.sum_univ_eq_sum_range (fun i=>a i*(N i j:ℝ)) _).trans (abal j), ha,?_⟩
    change 1/(2*(den d:ℝ)) ≤ ∏ i:Fin d,a i.val
    rw [Fin.prod_univ_eq_prod_range a d]
    exact window_product hn a pa po atot win
end DouaiSharp
#print axioms DouaiSharp.terminal_high_circuit
