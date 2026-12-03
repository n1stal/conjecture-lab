module
public import PairedForcing
public import GraphLeverage
@[expose] public section
namespace GillBell.Forcing
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]
abbrev EE (E:Type) [Fintype E] := EuclideanSpace ℝ E
def col (U:Submodule ℝ (EE E)) (e:E) : U := U.orthogonalProjectionOnto (EuclideanSpace.single e 1)
def P (U:Submodule ℝ (EE E)) (e f:E) : ℝ := (col U e:EE E) f

theorem reproduce (U:Submodule ℝ (EE E)) (e:E) (g:U) :
    (∑ j,P U e j*(g:EE E) j)=(g:EE E) e:=by
  have h:=Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K:=U) g (EuclideanSpace.single e (1:ℝ))
  rw [EuclideanSpace.inner_single_left] at h
  change @inner ℝ (EE E) _ (col U e) g = _ at h
  simpa [P,PiLp.inner_apply,mul_comm] using h

theorem norm_col (U:Submodule ℝ (EE E)) (e:E) : (∑ j,(P U e j)^2)=P U e e :=by
  simpa [pow_two,P] using reproduce U e (col U e)
theorem sym_col (U:Submodule ℝ (EE E)) (e f:E) : P U e f=P U f e:=by
  have h:=reproduce U e (col U f)
  have h':=reproduce U f (col U e)
  dsimp [P] at h h' ⊢
  exact (h.symm.trans (by simpa only [mul_comm] using h')).symm

theorem trace_proj (U:Submodule ℝ (EE E)) :
   (∑ e,P U e e)=(Module.finrank ℝ U:ℝ):=by
  let b:=stdOrthonormalBasis ℝ U
  have hcol (e:E):P U e e=∑ i,((b i:EE E) e)^2:=by
    change ((U.orthogonalProjectionOnto (EuclideanSpace.single e (1:ℝ))):EE E) e=_
    rw [b.orthogonalProjectionOnto_apply_eq_sum]
    simp [EuclideanSpace.inner_single_right,pow_two]
  simp_rw [hcol]
  rw [Finset.sum_comm]
  have horth (i:Fin (Module.finrank ℝ U)): (∑ e,((b i:EE E) e)^2)=1 := by
    have hh:=orthonormal_iff_ite.mp b.orthonormal i i
    change @inner ℝ (EE E) _ (b i) (b i) = _ at hh
    rw [PiLp.inner_apply] at hh
    simpa [pow_two] using hh
  simp [horth]

theorem diagonal_half_of_eq (U:Submodule ℝ (EE E))
    (h:∀ z:U,∀ e:E,2*((z:EE E) e)^2≤∑ f,((z:EE E) f)^2)
    (heq:2*Module.finrank ℝ U=Fintype.card E) (e:E):P U e e=1/2:=by
  classical
  have hle (f:E) : P U f f≤1/2:=by
    have hh:=h (col U f) f
    change 2*(P U f f)^2≤∑ j,(P U f j)^2 at hh
    rw [norm_col] at hh
    nlinarith
  apply le_antisymm (hle e)
  by_contra! hz
  have hh:∑ f,P U f f<∑ _f:E,(1/2:ℝ) :=
    Finset.sum_lt_sum (fun f _=>hle f) ⟨e,Finset.mem_univ _,hz⟩
  rw [trace_proj] at hh
  simp at hh
  have heq': (2:ℝ)*(Module.finrank ℝ U:ℝ)=(Fintype.card E:ℝ):=by exact_mod_cast heq
  linarith

section
variable {X Y:Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
abbrev GU (M:X→Y→ℝ) := (weightedGradient M).range
abbrev edge (M:X→Y→ℝ) := ↥(positiveEdges M)
theorem nonincident (M:X→Y→ℝ) (e:edge M) (hd:P (GU M) e e=1/2) :
    ∃ f:edge M, e.val.1≠f.val.1 ∧ e.val.2≠f.val.2 ∧ P (GU M) e f≠0:=by
  classical
  by_contra! h
  have sgpos (f:edge M):0<Real.sqrt (M f.val.1 f.val.2):=Real.sqrt_pos.mpr (Finset.mem_filter.mp f.property).2
  have erase (f:edge M) (ne:f≠e) : P (GU M) e f=0:=by
    by_cases hr:e.val.1=f.val.1
    · have hc:e.val.2≠f.val.2:=fun he=>ne (Subtype.ext (Prod.ext hr.symm he.symm))
      let t:((X→ℝ)×(Y→ℝ)) :=(fun _=>0,fun j=>if j=f.val.2 then -1 else 0)
      let g:GU M:=⟨weightedGradient M t,t,rfl⟩
      have ev (k:edge M):(g:EE (edge M)) k=if k.val.2=f.val.2 then Real.sqrt (M k.val.1 k.val.2) else 0:=by
        change weightedGradient M t k=_
        by_cases q:k.val.2=f.val.2 <;>simp [weightedGradient_apply,t,q]
      have ort:=reproduce (GU M) e g
      rw [Finset.sum_eq_single f,ev,ev] at ort
      · simp [hc] at ort; exact ort.resolve_right (sgpos f).ne'
      · intro k _ kf;rw [ev];split_ifs with eq
        · have nk:e.val.1≠k.val.1:=fun q=>kf (Subtype.ext (Prod.ext (q.symm.trans hr) eq))
          simp [h k nk (fun q=>hc (q.trans eq))]
        · simp
      · simp
    · by_cases hc:e.val.2=f.val.2
      · let t:((X→ℝ)×(Y→ℝ)) :=(fun i=>if i=f.val.1 then 1 else 0,fun _=>0)
        let g:GU M:=⟨weightedGradient M t,t,rfl⟩
        have ev (k:edge M):(g:EE (edge M)) k=if k.val.1=f.val.1 then Real.sqrt (M k.val.1 k.val.2) else 0:=by
          change weightedGradient M t k=_
          by_cases q:k.val.1=f.val.1 <;>simp [weightedGradient_apply,t,q]
        have ort:=reproduce (GU M) e g
        rw [Finset.sum_eq_single f,ev,ev] at ort
        · simp [hr] at ort;exact ort.resolve_right (sgpos f).ne'
        · intro k _ kf;rw [ev];split_ifs with eq
          · have nk:e.val.2≠k.val.2:=fun q=>kf (Subtype.ext (Prod.ext eq (q.symm.trans hc)))
            simp [h k (fun q=>hr (q.trans eq)) nk]
          · simp
        · simp
      · exact h f hr hc
  have hh:=norm_col (GU M) e
  rw [Finset.sum_eq_single e,hd] at hh
  · norm_num at hh
  · intro k _ ne;simp [erase k ne]
  · simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in theorem weights_nonneg (W:X→Y→Bool→Bool→ℝ) (i:X) (j:Y) : 0≤cap W i j:=div_nonneg (abs_nonneg _) (by norm_num)
theorem half_on_gradient (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L) (hn:NoQ W L)
    (z:GU (cap W)) (e:edge (cap W)):
    2*((z:EE (edge (cap W))) e)^2≤∑k,((z:EE (edge (cap W))) k)^2:=by
  obtain ⟨u,hu⟩:=z.property
  obtain ⟨t,ht⟩:=adverse_orient W e.val.1 e.val.2
  have h:=no_advantage_facet_leverage W L hf hn (cap W) (cap_all W) e.val.1 e.val.2 _ _ _ _ (ht false) u.1 u.2
  change weightedGradient (cap W) u=(z:EE (edge (cap W))) at hu
  rw [←hu,weightedGradient_energy _ (weights_nonneg W),weightedGradient_apply,mul_pow,Real.sq_sqrt (weights_nonneg ..)]
  linarith

theorem rayleigh_force (M:X→Y→ℝ) (hm:∀ x y,0≤M x y) (e f:edge M)
    (h:(∑ j,(P (GU M) e j)^2)<2*(P (GU M) e e)^2+(P (GU M) e f)^2) :
    forces M e.val f.val:=by
  obtain ⟨u,hu⟩:=(col (GU M) e).property
  have he (k:edge M):P (GU M) e k=Real.sqrt (M k.val.1 k.val.2)*(u.1 k.val.1-u.2 k.val.2):=by
    change (col (GU M) e:EE (edge M)) k=_
    change weightedGradient M u=(col (GU M) e:EE (edge M)) at hu
    rw [←hu,weightedGradient_apply]
  have hsum:∑ j,(P (GU M) e j)^2=lapQ M u.1 u.2:=by
    simp_rw [he,←weightedGradient_apply]
    exact weightedGradient_energy M hm u
  refine ⟨u.1,u.2,?_⟩
  rw [hsum,he,he,mul_pow,mul_pow,Real.sq_sqrt (hm ..),Real.sq_sqrt (hm ..)] at h
  linarith

/-- Every proper binary facet with at most twice as many active interactions
as the rank of its weighted incidence map admits an actual real two-qubit
violation. No bounds on the numbers of settings or bias coefficients. -/
theorem rank_threshold_violation (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hne:(positiveEdges (cap W)).Nonempty)
    (hs:(positiveEdges (cap W)).card≤2*Module.finrank ℝ (GU (cap W))) :
    ∃a₀ a₁ b₀ b₁ ε u v,0<ε ∧ L<restrictedBornScore W a₀ a₁ b₀ b₁ ε u v:=by
  by_contra! hn
  let M:=cap W
  have hb:=half_on_gradient W L hf hn
  have heq:2*Module.finrank ℝ (GU M)=Fintype.card (edge M):=by
    apply le_antisymm (half_leverage_subspace _ hb)
    simpa [M,edge] using hs
  have half:=diagonal_half_of_eq (GU M) hb heq
  obtain ⟨e,he⟩:=hne
  let i:edge M:=⟨e,he⟩
  obtain ⟨j,hx,hy,hp⟩:=nonincident M i (half i)
  have make (a b:edge M) (nz:P (GU M) a b≠0):forces M a.val b.val:=by
    apply rayleigh_force M (weights_nonneg W)
    rw [norm_col,half];nlinarith [sq_pos_of_ne_zero nz]
  have r:=mutual_forcing_violation W L hf i.val.1 j.val.1 i.val.2 j.val.2 hx hy
    (make i j hp) (make j i (by rw [sym_col];exact hp))
  obtain ⟨a₀,a₁,b₀,b₁,ε,u,v,hε,h⟩:=r
  exact (not_lt.mpr (hn a₀ a₁ b₀ b₁ ε u v hε)) h

#print axioms rank_threshold_violation
end
end
end GillBell.Forcing
