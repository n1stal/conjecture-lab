module
public import TileAddress
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology Metric
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
def sectionPoints (G:AddSubgroup (UnitAddTorus ι))(a:Fin r→ℤ)(C:Set (freeIndex s→ℝ)):=
  {v:freeIndex s→ℝ // v∈C ∧ reduceTor ((adaptEquiv s).symm (zcast a,v))∈G}
theorem sum_tile_counts (G:AddSubgroup (UnitAddTorus ι)) [Fintype G](sub:G≤annihilator M)
    (a:Fin r→ℤ)(C:Set (freeIndex s→ℝ))(T:Finset (freeIndex s→ℤ))
    (bound:∀v∈C,tileAddress v∈T):
    Nat.card (sectionPoints s G a C)=∑t∈T,Nat.card (tilePoints s G a (zcast t) C):=by
  classical
  let V:=fun t:↥T=>tilePoints s G a (zcast t.val) C
  let (t:↥T):Finite (V t):=by
    let _:Finite (tileClasses s G a (zcast t.val) C):=by unfold tileClasses;infer_instance
    exact Finite.of_injective _ (tileBijection s G a (zcast t.val) C sub).injective
  let h:(x:sectionPoints s G a C)→↥T:=fun x=>⟨tileAddress x.val,bound _ x.property.1⟩
  let E:sectionPoints s G a C ≃ Sigma V:=
    { toFun:=fun x=>⟨h x,⟨x.val,x.property.1,(tile_address_iff _ _).mpr rfl,x.property.2⟩⟩
      invFun:=fun p=>⟨p.2.val,p.2.property.1,p.2.property.2.2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun p=>by
        rcases p with ⟨⟨t,ht⟩,⟨x,hx,hb,hg⟩⟩
        have eq:= (tile_address_iff x t).mp hb
        subst t
        rfl }
  rw [Nat.card_congr E,Nat.card_sigma]
  exact Finset.sum_coe_sort T (fun t=>Nat.card (tilePoints s G a (zcast t) C))
/-- An entire bounded physical layer converges to mixed-volume mass, with
no one-period containment assumption. -/
theorem whole_section_count_limit [Nonempty (freeIndex s)]
    (G:ℕ→AddSubgroup (UnitAddTorus ι)) [∀n,Fintype (G n)]
    (inM:∀ᶠ n in atTop,G n≤annihilator M)
    (test:∀f:C(UnitAddTorus ι,ℂ),Tendsto (fun n=>torusAverage (G n) 0 f) atTop
      (𝓝 (imageIntegral (embedMixed s) (embedMixedContinuous s) (mixedLaw s) f)))
    (a:Fin r→ℤ)(C:Set (freeIndex s→ℝ))(S:ℕ→Set (freeIndex s→ℝ))
    (cp:IsCompact C)(cv:Convex ℝ C)(cs:∀n,IsCompact (S n))(cn:∀n,Convex ℝ (S n))
    (tr:∀u:ℝ,0<u→∀ᶠ n in atTop,(∀x∈S n,∃y∈C,dist x y≤u)∧
      (∀y∈C,∃x∈S n,dist y x≤u)):
    Tendsto (fun n=>(Nat.card (sectionPoints s (G n) a (S n)):ℝ)/Fintype.card (G n)) atTop
      (𝓝 (volume.real C/(Nat.card (baseLayers s):ℝ))) :=by
  classical
  obtain ⟨R,hR⟩:=cp.isBounded.exists_norm_le
  let K:=closedBall (0:freeIndex s→ℝ) (|R|+1)
  have sup:C⊆K:=fun v hv=>by change dist v 0≤_;rw [dist_zero_right];linarith [hR v hv,le_abs_self R]
  have en:∀ᶠ n in atTop,S n⊆K:=by
    filter_upwards [tr 1 one_pos] with n hn
    intro x hx
    obtain ⟨y,hy,hd⟩:=hn.1 x hx
    change dist x 0≤_
    linarith [dist_triangle x y 0,hR y hy,dist_zero_right y,le_abs_self R]
  let T:=(tile_address_finite K (isCompact_closedBall _ _)).toFinset
  have B(v)(hv:v∈K):tileAddress v∈T:=by simpa [T] using (Set.mem_image_of_mem tileAddress hv)
  let z:freeIndex s→ℝ:=fun _=>|R|+2
  have out:z∉K:=by
    intro h
    let j:=Classical.arbitrary (freeIndex s)
    have H:=norm_le_pi_norm z j
    have H':|(|R|+2)|≤‖z‖:=H
    rw [abs_of_nonneg (by positivity)] at H'
    change dist z 0≤_ at h
    rw [dist_zero_right] at h;linarith
  have SUM:=tendsto_finsetSum T (fun t _=>tile_count_weak_limit s G inM test a (zcast t) z C S cp cv
    (fun h=>out (sup h)) cs cn (en.mono fun _ ele h=>out (ele h)) tr)
  rw [←Finset.sum_div,tile_volume_sum T C cp (fun v hv=>B v (sup hv))] at SUM
  apply SUM.congr'
  filter_upwards [inM,en] with n hn kn
  rw [sum_tile_counts s (G n) hn a (S n) T (fun v hv=>B v (kn hv)),Nat.cast_sum,Finset.sum_div]
#print axioms whole_section_count_limit
end EhrhartCluster
