module
public import BipyramidCount
public import BipyramidMultiplicity
public import Mathlib.LinearAlgebra.Span.Basic
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def raySet {d:ℕ} (V:Finset (Fin d→ℤ)):Set (Fin d→ℝ):=
  {x | ∃v∈V,∀j,x j=(v j:ℝ)}

structure ValidInvolution {d:ℕ} (V:Finset (Fin d→ℤ)) (height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ):Prop where
  nonempty:V.Nonempty
  heightOne:∀v∈V,v height=1
  square:σ*σ=1
  heightPreserving:∀z,(σ.mulVec z) height=z height
  invariant:∀v∈V,σ.mulVec v∈V
  full:Submodule.span ℝ (raySet V)=⊤

def realEmbed {d:ℕ} : (Fin d→ℝ)→ₗ[ℝ](Fin (d+1)→ℝ) where
  toFun z:=Fin.snoc z 0
  map_add' x y:=by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  map_smul' r x:=by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp

theorem bipyramid_full {d:ℕ}(V:Finset (Fin d→ℤ))(v u:Fin d→ℤ)
    (hf:Submodule.span ℝ (raySet V)=⊤):
    Submodule.span ℝ (raySet (bipyramidVertices V v u))=⊤:=by
  classical
  let S:=Submodule.span ℝ (raySet (bipyramidVertices V v u))
  have he:∀z:Fin d→ℝ,realEmbed z∈S:=by
    have H:Submodule.span ℝ (raySet V)≤S.comap realEmbed:=by
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨y,hy,he⟩:=hx
      apply Submodule.subset_span
      refine ⟨embedVec y,Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_image.mpr ⟨y,hy,rfl⟩)))),?_⟩
      intro j
      refine Fin.lastCases ?_ (fun i=>?_) j
      · simp [realEmbed,embedVec]
      · simp [realEmbed,embedVec,he]
    rw [hf] at H
    intro z
    exact H (Submodule.mem_top : z∈(⊤:Submodule ℝ (Fin d→ℝ)))
  have ha:(Fin.snoc (fun j=>(v j:ℝ)) 1)∈S:=by
    apply Submodule.subset_span
    refine ⟨apexUp v,Finset.mem_insert_self _ _,?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i=>?_) j <;> simp [apexUp]
  apply top_unique
  intro z _
  have H:=S.add_mem (he (fun j=>Fin.init z j-z (Fin.last d)*(v j:ℝ)))
    (S.smul_mem (z (Fin.last d)) ha)
  have heq:realEmbed (fun j=>Fin.init z j-z (Fin.last d)*(v j:ℝ))+
      z (Fin.last d) • Fin.snoc (fun j=>(v j:ℝ)) 1=z:=by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [realEmbed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.init]
  rw [heq] at H
  exact H

theorem bipyramid_valid {d:ℕ}(V:Finset (Fin d→ℤ))(v:Fin d→ℤ)(height:Fin d)
    (σ:Matrix (Fin d) (Fin d) ℤ)(h:ValidInvolution V height σ)(hv:v∈V):
    ValidInvolution (bipyramidVertices V v (σ.mulVec v)) height.castSucc (extendMatrix σ):=by
  refine ⟨⟨apexUp v,Finset.mem_insert_self _ _⟩,
    bipyramid_heights V v (σ.mulVec v) height hv (h.invariant _ hv) h.heightOne,
    extendMatrix_involutive σ h.square,
    extendMatrix_height σ height h.heightPreserving,
    extendMatrix_stable V v σ hv h.square h.invariant,
    bipyramid_full V v (σ.mulVec v) h.full⟩

end
end ClarkeDilates
