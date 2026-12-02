module
public import QuantumSubspaceCount
public import QuantumGramFiber

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
set_option linter.unusedSectionVars false
variable {d:ℕ}

def badProjection (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) : Prop :=
  ¬ 1000*min d T.card≤1000*projRank O i T+d

def imgFiberExp (d:ℕ) : ℕ := gramExp d d+gramExp (2*d) (2*d)

def frameFiberExp (d a:ℕ) : ℕ := gramExp d d+(gramExp (2*d) (2*d)-gramExp (2*d) a)

def projectionExp (d:ℕ) : ℕ := (2*d*d+d-(d/1000)^2)+imgFiberExp d

def balancedGramExp (d a:ℕ) : ℕ := 2*a*(d/100)+2*a+2*((d+a+1)^2/6)

def balancedExp (d:ℕ) : ℕ := 441*d*d/100+6*d

theorem rank_restrict_inf (C:Submodule K (Vec (Site d))) (T:Finset (Site d)) :
    Module.finrank K (C.map (restrictLin T))+
      Module.finrank K (C⊓supportSpace Tᶜ : Submodule K (Vec (Site d)))=
      Module.finrank K C := by
  let f := (restrictLin T).domRestrict C
  have hrange : LinearMap.range f=C.map (restrictLin T) := by
    change LinearMap.range ((restrictLin T).comp C.subtype)=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hker:(LinearMap.ker f).map C.subtype=C⊓supportSpace Tᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y.property,?_⟩
      apply (mem_supportSpace _ _).mpr
      intro v hv
      have hvT:v∈T:=by simpa using hv
      exact congrFun (LinearMap.mem_ker.mp hy) ⟨v,hvT⟩
    · intro hx
      refine Submodule.mem_map.mpr ⟨⟨x,hx.1⟩,?_,rfl⟩
      apply LinearMap.mem_ker.mpr
      ext v
      exact (mem_supportSpace _ _).mp hx.2 v.val (by simp [v.property])
  have hdim:=congrArg (fun Q:Submodule K (Vec (Site d))=>Module.finrank K Q) hker
  rw [Submodule.finrank_map_subtype_eq] at hdim
  have h:=LinearMap.finrank_range_add_finrank_ker f
  rw [hrange,hdim] at h
  exact h

theorem badProjection_intersect (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d))
    (h:badProjection O i T) :
    d-min d T.card+d/1000≤Module.finrank K
      (imageBlock O i⊓supportSpace Tᶜ : Submodule K (Vec (Site d))) := by
  have hr:=rank_restrict_inf (imageBlock O i) T
  change projRank O i T+Module.finrank K (imageBlock O i⊓supportSpace Tᶜ : Submodule K (Vec (Site d)))=Module.finrank K (imageBlock O i) at hr
  rw [imageBlock_finrank] at hr
  unfold badProjection at h
  omega

theorem intersection_exp_scalar (d t s:ℕ) (ht:t≤3*d) (hsd:s≤d)
    (hsU:s≤3*d-t) (hs:d-min d t+d/1000≤s) :
    s*(3*d-t-s)+s+(d-s)*(3*d-d)+(d-s)≤2*d*d+d-(d/1000)^2 := by
  let w:=d/1000
  have hw:w≤s := by omega
  have hts : d+w≤t+s := by omega
  have hineq : w*w≤s*(t+s-d) :=
    Nat.mul_le_mul hw (by omega)
  have ht' : 3*d-t-s+s+t=3*d:=by omega
  have hs' : d-s+s=d:=by omega
  have ht'' : 3*d-d=2*d:=by omega
  have htd:t+s-d+d=t+s:=by omega
  have hgeom : s*(3*d-t-s)+s+(d-s)*(3*d-d)+(d-s)+s*(t+s-d)=2*d*d+d := by
    rw [ht'']
    nlinarith [congrArg (fun k:ℕ=>s*k) ht',
      congrArg (fun k:ℕ=>2*d*k) hs',
      congrArg (fun k:ℕ=>s*k) htd]
  have he : s*(3*d-t-s)+s+(d-s)*(3*d-d)+(d-s)+w*w≤2*d*d+d := by omega
  change s*(3*d-t-s)+s+(d-s)*(3*d-d)+(d-s)≤2*d*d+d-w^2
  simpa [pow_two] using (show s*(3*d-t-s)+s+(d-s)*(3*d-d)+(d-s)≤2*d*d+d-w*w by omega)

theorem projection_event_count (i:Fin 3) (T:Finset (Site d))
    (hF:∀ C:Submodule K (Vec (Site d)),
      Nat.card {O:DotIso (Site d) // imageBlock O i=C}≤2^(imgFiberExp d)) :
    Nat.card {O:DotIso (Site d) // badProjection O i T}≤2^(projectionExp d) := by
  classical
  let A := {O:DotIso (Site d) // badProjection O i T}
  by_cases hA:Nonempty A
  · let O₀:=Classical.choice hA
    let s:=d-min d T.card+d/1000
    let U:=supportSpace Tᶜ
    have hbound:=badProjection_intersect O₀.val i T O₀.property
    have hsd:s≤d := hbound.trans ((Submodule.finrank_mono inf_le_left).trans_eq (imageBlock_finrank O₀.val i))
    have hsU:s≤Module.finrank K U:=hbound.trans (Submodule.finrank_mono inf_le_right)
    have ht:T.card≤3*d:=by
      have h:=card_le_univ T
      simpa [Site] using h
    let B:Type _:={C:DimSpace (Vec (Site d)) d //
      s≤Module.finrank K (C.val⊓U : Submodule K (Vec (Site d)))}
    let f:A→B:=fun O=>⟨⟨imageBlock O.val i,imageBlock_finrank O.val i⟩,
      badProjection_intersect O.val i T O.property⟩
    have hfib:∀ C:B,Nat.card {O:A // f O=C}≤2^(imgFiberExp d) := by
      intro C
      let g:{O:A // f O=C}→{O:DotIso (Site d) // imageBlock O i=C.val.val}:=fun O=>⟨O.val.val,
        congrArg (fun c:B=>c.val.val) O.property⟩
      have hi:Function.Injective g:=by
        intro O O' h
        have he:O.val.val=O'.val.val:=congrArg (fun x:{O:DotIso (Site d) // imageBlock O i=C.val.val}=>x.val) h
        exact Subtype.ext (Subtype.ext he)
      exact (Nat.card_le_card_of_injective g hi).trans (hF _)
    have hcount:=card_fiber_le f (2^(imgFiberExp d)) hfib
    have hB:=intersection_count_upper U d s hsd hsU (by rw [ambient_rank];omega)
    rw [support_finrank,card_compl,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hB hsU
    rw [ambient_rank] at hB
    have he:=intersection_exp_scalar d T.card s ht hsd hsU (by rfl)
    have hb':Nat.card B≤2^(2*d*d+d-(d/1000)^2):=
      hB.trans (Nat.pow_le_pow_right (by decide) he)
    exact hcount.trans (by unfold projectionExp;rw [pow_add];exact Nat.mul_le_mul_right _ hb')
  · have hzero:Nat.card A=0:=Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hA))
    change Nat.card A≤_
    simp [hzero]

end
end QuantumCover
