module
public import DualFlag
public import CircuitFlag
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
namespace QMatroidConnectivity
noncomputable section
abbrev F := ZMod 2
abbrev V := Fin 4→F
def standardDot : LinearMap.BilinForm F V := dotProductBilin F F
def axis (i:Fin 4):V := Pi.single i 1
def line (v:V):Submodule F V := Submodule.span F {v}

theorem axis_nonzero (i:Fin 4):axis i≠0 := by
  intro h
  have hh:=congrArg (fun v:V=>v i) h
  simp [axis] at hh

theorem line_axis_dim (i:Fin 4):dim (line (axis i))=1 :=
  finrank_span_singleton (axis_nonzero i)

theorem standardDot_symm : standardDot.IsSymm := by
  constructor
  intro x y
  exact dotProduct_comm x y

theorem standardDot_nd : standardDot.Nondegenerate := by
  constructor
  · intro x hx
    funext i
    have h:=hx (axis i)
    change x ⬝ᵥ Pi.single i 1=0 at h
    simpa using h
  · intro x hx
    funext i
    have h:=hx (axis i)
    change Pi.single i 1 ⬝ᵥ x=0 at h
    simpa using h

theorem mem_line (v:V):v∈line v:=Submodule.subset_span (Set.mem_singleton v)

theorem mem_axis_orth (i:Fin 4)(v:V):v∈standardDot.orthogonal (line (axis i)) ↔ v i=0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    have hh:=h (axis i) (mem_line _)
    change Pi.single i 1 ⬝ᵥ v=0 at hh
    simpa using hh
  · intro h w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨c,rfl⟩
    rw [map_smul,LinearMap.smul_apply]
    change c • (Pi.single i 1 ⬝ᵥ v)=0
    simp [h]

theorem axis_eval (i j:Fin 4):axis i j=if j=i then 1 else 0:=by
  simp [axis,Pi.single_apply]

theorem line_le_orth (a:Fin 4)(v:V)(h:v a=0):line v≤standardDot.orthogonal (line (axis a)) :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr ((mem_axis_orth a v).mpr h)

theorem axis_coordinate_zero {i j:Fin 4}(h:j≠i) {v:V}(hv:v∈line (axis i)):v j=0 :=by
  rcases Submodule.mem_span_singleton.mp hv with ⟨c,rfl⟩
  simp [axis_eval,h]

theorem line_join_dim {v w:V}(hv:v≠0)(hw:w≠0)(hne:line v≠line w):dim (line v⊔line w)=2 :=by
  have h1:dim (line v)=1:=finrank_span_singleton hv
  have h2:dim (line w)=1:=finrank_span_singleton hw
  have hnot:¬line w≤line v:=by
    intro h
    have hh:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h (Ne.symm hne))
    change dim (line w)<dim (line v) at hh
    omega
  have hh:=gap_eq_dim_of_not_le (F:=F) (V:=V) h2 hnot
  rw [gap_eq_sup] at hh
  omega

#print axioms standardDot_nd
end
end QMatroidConnectivity
