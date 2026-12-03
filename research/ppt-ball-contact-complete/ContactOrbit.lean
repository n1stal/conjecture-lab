import ContactNecessity
open Matrix Finset Complex Filter
open scoped Topology ComplexOrder ComplexConjugate BigOperators Kronecker Matrix.Norms.Elementwise
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
theorem base_std (i:A) (j:B) : prodVec (Pi.single i 1) (Pi.single j 1)=
    (Pi.single (i,j) 1 : A×B→ℂ) := by
  funext ⟨k,l⟩;by_cases h:k=i <;> by_cases g:l=j <;> simp [prodVec,Pi.single_apply,h,g]
theorem hole_eq_complement (a:Fin 3↪A) (b:Fin 3↪B) :
    hole a b=rayHole (Pi.single (key a b 0 0) 1) := by
  ext p r
  by_cases h:p=r <;> by_cases z:p=key a b 0 0 <;> by_cases w:r=key a b 0 0 <;>
    simp_all [hole,rayHole,diagonal_apply,dyad_apply,Pi.single_apply,Matrix.one_apply]
theorem kron_prodVec (U:Matrix A A ℂ) (V:Matrix B B ℂ) (x:A→ℂ) (y:B→ℂ) :
    (U⊗ₖV)*ᵥ(prodVec x y)=prodVec (U*ᵥx) (V*ᵥy) := by
  ext p
  simp only [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,prodVec,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm (s:=(univ:Finset B)) (t:=(univ:Finset A))]
  apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _;ring
theorem hole_frame (U:unitary (Matrix A A ℂ)) (V:unitary (Matrix B B ℂ))
    (q:A×B→ℂ) (r:ℝ) :
    frame U V (r • rayHole q)=r • rayHole (((U:Matrix A A ℂ)⊗ₖ(V:Matrix B B ℂ))*ᵥq) := by
  let K:Matrix (A×B) (A×B) ℂ := (U:Matrix A A ℂ)⊗ₖ(V:Matrix B B ℂ)
  have hk : K∈unitary (Matrix (A×B) (A×B) ℂ) := kronecker_mem_unitary U.property V.property
  have k1 : K*Kᴴ=1:=hk.2
  change K*(r • (1-dyad q q))*Kᴴ=r • (1-dyad (K*ᵥq) (K*ᵥq))
  simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one,k1]
  rw [show K*dyad q q*Kᴴ=dyad (K*ᵥq) (K*ᵥq) from frame_dyad _ _ _]
theorem unitary_linf {K:Type*} [Fintype K] [DecidableEq K]
    (U:unitary (Matrix K K ℂ)) (v:K→ℂ) :
    linf ((U:Matrix K K ℂ)*ᵥv) ((U:Matrix K K ℂ)*ᵥv)=linf v v := by
  have hu : (U:Matrix K K ℂ)ᴴ*(U:Matrix K K ℂ)=1:=U.property.1
  simp [linf,Matrix.star_mulVec,←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hu]
theorem std_linf {K:Type*} [Fintype K] [DecidableEq K] (p:K) :
    linf (Pi.single p 1) (Pi.single p 1)=1 := by simp [linf,Pi.single_apply,dotProduct]

variable {m n:ℕ}
local notation "M" => Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ

theorem product_hole_closure (hm:3≤m) (hn:3≤n) {q:Fin m×Fin n→ℂ} (hq:linf q q=1)
    (hp:isProduct q) : (((m*n:ℕ):ℝ)-1)⁻¹ • rayHole q ∈ closure {X:M | strictPPTEntangled X} := by
  obtain ⟨x,y,hxy⟩:=hp
  have qne:q≠0 := by rintro rfl;simp [linf] at hq
  have nx:x≠0 := fun e=>qne (by rw [hxy,e];ext p;simp [prodVec])
  have ny:y≠0 := fun e=>qne (by rw [hxy,e];ext p;simp [prodVec])
  obtain ⟨U,i,c,hx⟩:=vector_unitary_column nx
  obtain ⟨V,j,d,hy⟩:=vector_unitary_column ny
  let a := (Fin.castLEEmb hm).trans (Equiv.swap ((Fin.castLEEmb hm) 0) i).toEmbedding
  let b := (Fin.castLEEmb hn).trans (Equiv.swap ((Fin.castLEEmb hn) 0) j).toEmbedding
  have a0:a 0=i:=by simp [a]
  have b0:b 0=j:=by simp [b]
  let K : unitary M := ⟨_,kronecker_mem_unitary U.property V.property⟩
  let w:Fin m×Fin n→ℂ := (K:M)*ᵥPi.single (i,j) 1
  have hw:linf w w=1 := (unitary_linf K _).trans (std_linf _)
  have wd:q=(c*d) • w := by
    rw [hxy,hx,hy]
    change _=(c*d) • (((U:Matrix (Fin m) (Fin m) ℂ)⊗ₖ(V:Matrix (Fin n) (Fin n) ℂ))*ᵥPi.single (i,j) 1)
    rw [←base_std,kron_prodVec];ext p;simp [prodVec];ring
  have he:rayHole q=rayHole w := (same_unit_hole hq hw (by rw [wd];simp [hole_mulVec,linf_smul,hw])).1
  obtain ⟨ρ,hρ,hr⟩:=product_hole_orbit_is_strictPPT_entangled_limit a b U V
  rw [hole_eq_complement,hole_frame] at hr
  have id:key a b 0 0=(i,j) := Prod.ext a0 b0
  rw [id] at hr
  have tl:Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 ((((m*n:ℕ):ℝ)-1)⁻¹ • rayHole q)) := by
    rw [he];simpa only [Fintype.card_prod,Fintype.card_fin] using hr
  apply mem_closure_of_tendsto tl
  filter_upwards [self_mem_nhdsWithin,(show Set.Iio (1/2:ℝ)∈𝓝[>] (0:ℝ) from
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))] with t ht hu
  have h1:0<t:=ht;have h2:t<1/2:=hu
  exact hρ t h1 (by linarith)
end
end PPTBoundary
