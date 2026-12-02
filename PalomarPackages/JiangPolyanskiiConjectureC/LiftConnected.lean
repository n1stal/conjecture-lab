module
public import LiftSpectrum
@[expose] public section
namespace JiangPolyanskii
variable {N:ℕ} (σ:LiftSample N)

def blockHom (b:Bool) : blockGraph σ b →g liftGraph σ where
  toFun w := ((b,w.1),w.2)
  map_rel' := fun h=>h

theorem lift_connected (hN:0<N)(he:∀b,Expands (blockGraph σ b) 200) :
    (liftGraph σ).Connected:=by
  let x:BlockV N:=(0,⟨0,hN⟩)
  let :Nonempty (BlockV N):=⟨x⟩
  have hblock:∀b,(blockGraph σ b).Connected:=fun b=>expands_connected (blockGraph σ b) 200 (by norm_num) (he b)
  refine ((liftGraph σ).connected_iff_exists_forall_reachable).mpr ⟨blockHom σ false x,?_⟩
  rintro ⟨⟨b,i⟩,j⟩
  cases b
  · exact ((hblock false).preconnected x (i,j)).map (blockHom σ false)
  · have hcross:(liftGraph σ).Adj (blockHom σ false x) (blockHom σ true (crossEquiv σ x)):=by
      exact (cross_forward σ x (crossEquiv σ x)).mpr rfl
    exact hcross.reachable.trans (((hblock true).preconnected (crossEquiv σ x) (i,j)).map (blockHom σ true))

#print axioms lift_connected
end JiangPolyanskii
