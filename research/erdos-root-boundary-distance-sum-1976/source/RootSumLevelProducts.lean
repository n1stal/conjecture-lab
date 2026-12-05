module
public import RootSumSeparation
public import RootSumBoundary

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Finset
open scoped BigOperators

/-- The product estimate with full individual displacements, as well as
the strict inequality when an actual root is interior to its disk. -/
theorem level_factor_bound {n : ℕ} (hn : 0<n) (a b : Fin n→ℂ)
    (β : Fin n→ℝ) (m t : ℝ) (hm : 0<m) (hβ : ∀i,0<β i)
    (ha : ∀i,‖a i‖≤1) (hdis : ∀i,‖b i-a i‖=distanceFactor (β i))
    (hlevel : ∀i,(∏ j,‖b i-a j‖)=t) :
    let R := ∏ i,(distanceFactor (β i))^2*radial (β i)^(n-1)*
      sinhRatio n (β i)*sinhRatio n (m*adaptive (β i/m))
    t^(2*n)≤R ∧ (2≤n→(∃i,‖a i‖<1)→t^(2*n)<R) := by
  let μ : Fin n→ℝ := fun i=>m*adaptive (β i/m)
  let U : Fin n→Fin n→ℝ := fun i j=>regU (β i) (β j)
  let V : Fin n→Fin n→ℝ := fun i j=>regV (β i) (β j) (μ i) (μ j)
  let r : Fin n→ℝ := fun i=>radial (β i)
  have hμ (i : Fin n) : 0<μ i := mul_pos hm (adaptive_pos (div_pos (hβ i) hm))
  have hU (i j : Fin n) : 0<U i j := regU_pos (hβ i) (hβ j)
  have hV (i j : Fin n) : 0<V i j := regV_pos hm (hβ i) (hβ j)
  have hb (i : Fin n) : ‖b i‖≤r i := by
    have he : b i=b i-a i+a i := by ring
    rw [he]
    have h := norm_add_le (b i-a i) (a i)
    rw [hdis i,distanceFactor_eq_radial] at h
    dsimp [r]
    linarith [ha i]
  obtain ⟨u,hu,haB,haS⟩ := boundary_pair_product (fun _=>(1:ℝ)) U
    (fun _=>one_pos) (fun i j _=>hU i j) a ha
  obtain ⟨v,hv,hbB,hbS⟩ := boundary_pair_product r V
    (fun i=>radial_pos _) (fun i j _=>hV i j) b hb
  have hβS := angular_separation hn u β hu hβ
  have hμS := angular_separation hn v μ hv hμ
  have hA : pairProd (fun i j=>‖a i-a j‖^2+U i j)≤∏ i,sinhRatio n (β i) := by
    apply le_trans haB
    simpa [U] using hβS
  have hAS : 2≤n→(∃i,‖a i‖<1)→
      pairProd (fun i j=>‖a i-a j‖^2+U i j)<∏ i,sinhRatio n (β i) := by
    intro hN hi
    apply lt_of_lt_of_le (haS hN hi)
    simpa [U] using hβS
  have hBgeom :
      pairProd (fun i j=>‖(r i:ℂ)*v i-(r j:ℂ)*v j‖^2+V i j)=
        (∏ i,r i^(n-1))*pairProd (fun i j=>‖v i-v j‖^2+regU (μ i) (μ j)) := by
    calc
      _=pairProd (fun i j=>r i*r j*(‖v i-v j‖^2+regU (μ i) (μ j))) := by
        apply pairProd_congr
        intro i j _
        exact scaled_regularizer _ _ _ _ _ _ (hv i) (hv j)
      _=_ := by rw [pairProd_mul,pairProd_radial]
  have hB : pairProd (fun i j=>‖b i-b j‖^2+V i j)≤
      (∏ i,r i^(n-1))*(∏ i,sinhRatio n (μ i)) := by
    apply hbB.trans
    rw [hBgeom]
    exact mul_le_mul_of_nonneg_left hμS
      (prod_nonneg fun i _=>pow_nonneg (radial_pos _).le _)
  have hD : 0<∏ i,(distanceFactor (β i))^2 :=
    prod_pos fun i _=>pow_pos (distanceFactor_pos (hβ i)) _
  have hA0 : 0<pairProd (fun i j=>‖a i-a j‖^2+U i j) :=
    pairProd_pos _ (fun i j _=>by have := hU i j; positivity)
  have hB0 : 0<pairProd (fun i j=>‖b i-b j‖^2+V i j) :=
    pairProd_pos _ (fun i j _=>by have := hV i j; positivity)
  have hAR : 0<∏ i,sinhRatio n (β i) := prod_pos fun i _=>sinhRatio_pos hn (hβ i)
  have hbase := matched_level_bound a b β m t hm hβ hdis hlevel
  change t^(2*n)≤(∏ i,(distanceFactor (β i))^2)*
      pairProd (fun i j=>‖a i-a j‖^2+U i j)*
      pairProd (fun i j=>‖b i-b j‖^2+V i j) at hbase
  have hP : (∏ i,(distanceFactor (β i))^2)*(∏ i,sinhRatio n (β i))*
      ((∏ i,r i^(n-1))*(∏ i,sinhRatio n (μ i)))=
      ∏ i,(distanceFactor (β i))^2*radial (β i)^(n-1)*
        sinhRatio n (β i)*sinhRatio n (μ i) := by
    simp_rw [prod_mul_distrib]
    dsimp [r]
    ac_rfl
  dsimp only
  rw [←hP]
  constructor
  · exact hbase.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hA hD.le) hB hB0.le (mul_nonneg hD.le hAR.le))
  · intro hN hi
    apply hbase.trans_lt
    calc
      _ < (∏ i,distanceFactor (β i)^2)*(∏ i,sinhRatio n (β i))*
          pairProd (fun i j=>‖b i-b j‖^2+V i j) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hAS hN hi) hD) hB0
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (mul_nonneg hD.le hAR.le)

#print axioms level_factor_bound

end Erdos1976RootSum
