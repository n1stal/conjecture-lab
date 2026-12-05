module
public import RootSumSharp

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Finset
open scoped BigOperators

/-- All scalar factors in angular_separation are exact positive
identities, so equality transfers to the complex kernel. -/
theorem angular_equality_kernel {n : ℕ} (hn : 0<n) (u : Fin n→ℂ) (l : Fin n→ℝ)
    (hu : ∀i,‖u i‖=1) (hl : ∀i,0<l i)
    (heq : pairProd (fun i j=>‖u i-u j‖^2+regU (l i) (l j))=
      ∏i,sinhRatio n (l i)) :
    let z : Fin n→ℂ := fun i=>(exp (-l i):ℂ)*u i
    (∏i,∏j,‖1-z i*star (z j)‖)=∏ i, (1-‖z i‖^(2*n)) := by
  let z : Fin n→ℂ := fun i=>(exp (-l i):ℂ)*u i
  let D := ∏ i, (1-exp (-2*l i))
  let N := ∏ i, (1-exp (-2*(n:ℝ)*l i))
  let E := ∏ i,exp (l i)^(n-1)
  let K := pairProd (fun i j=>‖1-z i*star (z j)‖^2)
  have hzNorm (i : Fin n) : ‖z i‖=exp (-l i) := by
    change ‖(↑(exp (-l i)):ℂ)*u i‖=exp (-l i)
    rw [norm_mul, hu i, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hz (i : Fin n) : ‖z i‖<1 := by
    rw [hzNorm]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hl i))
  have hd (i : Fin n) : ‖1-z i*star (z i)‖=1-exp (-2*l i) := by
    rw [kernel_diagonal _ (hz i),hzNorm,pow_two,←Real.exp_add]
    congr 2 <;> ring
  have hnprod (i : Fin n) : ‖z i‖^(2*n)=exp (-2*(n:ℝ)*l i) := by
    rw [hzNorm,←Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hden : 0<D := by
    apply prod_pos
    intro i _
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    linarith [hl i]
  have hE : 0<E := prod_pos fun i _=>pow_pos (exp_pos _) _
  have hgeom : pairProd (fun i j=>‖u i-u j‖^2+regU (l i) (l j))=E*K := by
    calc
      _=pairProd (fun i j=>exp (l i)*exp (l j)*‖1-z i*star (z j)‖^2) := by
        apply pairProd_congr
        intro i j _
        rw [norm_contracted_pair _ _ _ _ (hu i) (hu j),Real.exp_add]
      _=_ := by rw [pairProd_mul,pairProd_radial]
  have hratio : (∏i,sinhRatio n (l i))=E*(N/D) := by
    symm
    dsimp [E,N,D]
    rw [←prod_div_distrib,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [←Real.exp_nat_mul,Nat.cast_sub (show 1≤n by omega),Nat.cast_one,sinh_exp_ratio (hl i)]
    rfl
  rw [hgeom,hratio] at heq
  have hK : K=N/D := (mul_left_cancel₀ hE.ne') heq
  change (∏i,∏j,‖1-z i*star (z j)‖)=∏ i, (1-‖z i‖^(2*n))
  rw [prod_all_split]
  have hp : pairProd (fun i j=>‖1-z i*star (z j)‖*‖1-z j*star (z i)‖)=K := by
    apply pairProd_congr
    intro i j _
    rw [kernel_symm (z j) (z i),pow_two]
  rw [hp]
  simp_rw [hd,hnprod]
  change D*K=N
  rw [hK,mul_div_cancel₀ _ hden.ne']

/-- At uniform displacements on actual unit roots, equality of the
total sharp bound forces equality of the FIRST angular pair product
without replacing these roots by any auxiliary tuple. -/
theorem uniform_level_equality_angular {n : ℕ} (hn : 0<n) (a b : Fin n→ℂ)
    {β t : ℝ} (hβ : 0<β) (ht : 0<t) (ha : ∀i,‖a i‖=1)
    (hdis : ∀i,‖b i-a i‖=distanceFactor β)
    (hlevel : ∀i,(∏j,‖b i-a j‖)=t)
    (hT : t=distanceFactor ((n:ℝ)*β)) :
    pairProd (fun i j=>‖a i-a j‖^2+regU β β)=∏i:Fin n,sinhRatio n β := by
  let A := pairProd (fun i j=>‖a i-a j‖^2+regU β β)
  let B := pairProd (fun i j=>‖b i-b j‖^2+regV β β β β)
  let D := ∏i:Fin n,distanceFactor β^2
  let R := ∏i:Fin n,sinhRatio n β
  let E := ∏i:Fin n,radial β^(n-1)
  have hm : β*adaptive (β/β)=β := by rw [div_self hβ.ne',adaptive_one,mul_one]
  have hV : 0<regV β β β β := by
    have h := regV_pos hβ hβ hβ
    simpa only [hm] using h
  have hbase := matched_level_bound a b (fun _=>β) β t hβ (fun _=>hβ) hdis hlevel
  simp only [hm] at hbase
  change t^(2*n)≤D*A*B at hbase
  have hBdisk (i : Fin n) : ‖b i‖≤radial β := by
    have h := norm_add_le (b i-a i) (a i)
    rw [sub_add_cancel,hdis i,ha i,distanceFactor_eq_radial] at h
    linarith
  obtain ⟨v,hv,hB,_⟩ := boundary_pair_product (fun _=>radial β) (fun _ _=>regV β β β β)
    (fun _=>radial_pos _) (fun _ _ _=>hV) b hBdisk
  have hBgeom :
      pairProd (fun i j=>‖(radial β:ℂ)*v i-(radial β:ℂ)*v j‖^2+
        regV β β β β) =
        E*pairProd (fun i j=>‖v i-v j‖^2+regU β β) := by
    calc
      _=pairProd (fun i j=>radial β*radial β*(‖v i-v j‖^2+regU β β)) := by
        apply pairProd_congr
        intro i j _
        exact scaled_regularizer _ _ _ _ _ _ (hv i) (hv j)
      _=_ := by rw [pairProd_mul,pairProd_radial]
  rw [hBgeom] at hB
  have hE : 0<E := prod_pos fun _ _=>pow_pos (radial_pos β) _
  have hR : 0<R := prod_pos fun _ _=>sinhRatio_pos hn hβ
  have hD : 0<D := prod_pos fun _ _=>sq_pos_of_pos (distanceFactor_pos hβ)
  have hA0 : 0<A := pairProd_pos _ fun _ _ _=>by
    have := regU_pos hβ hβ; positivity
  have hB0 : 0<B := pairProd_pos _ fun _ _ _=>by positivity
  have hB' : B≤E*R := hB.trans
    (mul_le_mul_of_nonneg_left (angular_separation hn v (fun _=>β) hv (fun _=>hβ)) hE.le)
  have hA : A≤R := angular_separation hn a (fun _=>β) ha (fun _=>hβ)
  have hconst : distanceFactor β^2*radial β^(n-1)*sinhRatio n β*sinhRatio n β=t^2 := by
    have h := factor_exp_identity hn hβ hβ
    rw [hm,div_self hβ.ne',factorLog_one hβ (mul_pos (by exact_mod_cast hn) hβ)] at h
    rw [h,hT]
    have hN : 0<(n:ℝ)*β := mul_pos (by exact_mod_cast hn) hβ
    have hse : exp (2*log (sinh ((n:ℝ)*β)))=sinh ((n:ℝ)*β)^2 := by
      calc
        _ = (exp (log (sinh ((n:ℝ)*β))))^2 := by
          rw [←Real.exp_nat_mul]; norm_num
        _ = _ := by rw [Real.exp_log (sinh_pos_iff.mpr hN)]
    have he : exp (2*(n:ℝ)*β)=exp ((n:ℝ)*β)^2 := by
      rw [←Real.exp_nat_mul]; congr 1 <;> norm_num <;> ring
    rw [hse,he]
    unfold distanceFactor
    ring
  have htotal : D*R*(E*R)=t^(2*n) := by
    calc
      _=∏i:Fin n,distanceFactor β^2*radial β^(n-1)*sinhRatio n β*sinhRatio n β := by
        simp_rw [prod_mul_distrib]
        unfold D R E
        ac_rfl
      _=_ := by simp_rw [hconst]; rw [prod_const,card_univ,Fintype.card_fin,←pow_mul]
  change A=R
  by_contra hne
  have hlt : A<R := lt_of_le_of_ne hA hne
  have hh : D*A*B<D*R*(E*R) := by
    calc
      _<D*R*B:=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hD) hB0
      _≤_:=mul_le_mul_of_nonneg_left hB' (mul_nonneg hD.le hR.le)
  rw [htotal] at hh
  linarith

end Erdos1976RootSum
