module
public import WholeSectionLimit
@[expose] public section
set_option linter.unusedVariables false
open Set Matrix Module Finset MeasureTheory
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
def bodyPoints (G:AddSubgroup (UnitAddTorus ι))(P:Set (ι→ℝ)):={x:ι→ℝ //x∈P ∧ reduceTor x∈G}
/-- Without a period box the normalized body still counts actual integer
vectors exactly, but multiple lifts must be retained. -/
noncomputable def actualGridEquiv (A:Matrix ι ι ℤ)(hn:A.det≠0)(P:Set (ι→ℝ)):
    latticePoints (transformedBody A P)≃bodyPoints (annihilator (rowLattice A)) P:=by
  let e:=realMatrixEquiv A hn
  let f:(p:latticePoints (transformedBody A P))→bodyPoints (annihilator (rowLattice A)) P:=fun p=>
    ⟨e.symm (castPoint p.val),⟨by
      obtain ⟨y,hy,he⟩:=p.property
      rw [show e.symm (castPoint p.val)=y from e.symm_apply_eq.mpr he.symm]
      exact hy,(inverse_lattice_mem A _).mpr ⟨p.val,e.apply_symm_apply _⟩⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p z eq
    have H:=congrArg (fun y=>e (Subtype.val y)) eq
    change e (e.symm (castPoint p.val))=e (e.symm (castPoint z.val)) at H
    rw [e.apply_symm_apply,e.apply_symm_apply] at H
    apply Subtype.ext;funext i;exact_mod_cast (show (p.val i:ℝ)=(z.val i:ℝ) from congrFun H i)
  · intro x
    obtain ⟨z,hz⟩:=(inverse_lattice_mem A _).mp x.property.2
    exact ⟨⟨z,x.val,x.property.1,hz⟩,Subtype.ext (e.symm_apply_eq.mpr hz.symm)⟩
theorem finite_sectionPoints (G:AddSubgroup (UnitAddTorus ι))[Fintype G](sub:G≤annihilator M)
    (a:Fin r→ℤ)(C:Set (freeIndex s→ℝ))(cp:IsCompact C):Finite (sectionPoints s G a C):=by
  classical
  let T:=(tile_address_finite C cp).toFinset
  let f:(x:sectionPoints s G a C)→(↥T×G):=fun x=>
    (⟨tileAddress x.val,by simpa [T] using Set.mem_image_of_mem tileAddress x.property.1⟩,
      ⟨reduceTor ((adaptEquiv s).symm (zcast a,x.val)),x.property.2⟩)
  apply Finite.of_injective f
  intro x y he
  have add:tileAddress x.val=tileAddress y.val:=congrArg (fun p:↥T×G=>p.1.val) he
  have E:reduceTor ((adaptEquiv s).symm (zcast a,x.val))=reduceTor ((adaptEquiv s).symm (zcast a,y.val)):=
    congrArg (fun p:↥T×G=>p.2.val) he
  rw [adapt_reduce,adapt_reduce] at E
  have ev:=congrArg Prod.snd ((emb_injective s) E)
  have byy:y.val∈boxIoc (zcast (tileAddress x.val)):=(tile_address_iff _ _).mpr add.symm
  apply Subtype.ext
  exact (cubeLift_reduce _ _ ((tile_address_iff _ _).mpr rfl)).symm.trans
    ((congrArg (cubeLift (zcast (tileAddress x.val))) ev).trans (cubeLift_reduce _ _ byy))
theorem actual_count_layers (A:Matrix ι ι ℤ)(hn:A.det≠0)(H:annihilator (rowLattice A)≤annihilator M)
    (P:Set (ι→ℝ))(T:Finset (Fin r→ℤ))(C:(Fin r→ℤ)→Set (freeIndex s→ℝ))
    (cp:∀a∈T,IsCompact (C a))
    (eq:∀a v, (adaptEquiv s).symm (zcast a,v)∈P ↔ a∈T ∧ v∈C a):
    Nat.card (latticePoints (transformedBody A P))=
      ∑a∈T,Nat.card (sectionPoints s (annihilator (rowLattice A)) a (C a)):=by
  classical
  let G:=annihilator (rowLattice A)
  let _:Finite G:=ann_row_finite A hn
  let _:Fintype G:=Fintype.ofFinite _
  let Y:=fun a:↥T=>sectionPoints s G a.val (C a.val)
  let (a:↥T):Finite (Y a):=finite_sectionPoints s G H a.val _ (cp a.val a.property)
  let X:=bodyPoints G P
  have xb(x:X):∃b:Fin r→ℤ,zcast b=(adaptEquiv s x.val).1:=adapt_lattice_base s x.val (H x.property.2)
  let b:=fun x:X=>(xb x).choose
  let v:=fun x:X=>(adaptEquiv s x.val).2
  have E(x:X):(adaptEquiv s).symm (zcast (b x),v x)=x.val:=by
    rw [show zcast (b x)=(adaptEquiv s x.val).1 from (xb x).choose_spec]
    exact (adaptEquiv s).symm_apply_apply _
  have B(x:X):b x∈T ∧ v x∈C (b x):=(eq _ _).mp ((E x).symm ▸ x.property.1)
  let f:X→Sigma Y:=fun x=>⟨⟨b x,(B x).1⟩,⟨v x,(B x).2,(E x).symm ▸ x.property.2⟩⟩
  apply (Nat.card_congr (actualGridEquiv A hn P)).trans
  have bj:Function.Bijective f:=by
    constructor
    · intro x y h
      have e1:b x=b y:=congrArg (fun p:Sigma Y=>p.1.val) h
      have e2:v x=v y:=congrArg (fun p:Sigma Y=>p.2.val) h
      have pair:(zcast (b x),v x)=(zcast (b y),v y):=by rw [e1,e2]
      exact Subtype.ext ((E x).symm.trans ((congrArg (fun p=>(adaptEquiv s).symm p) pair).trans (E y)))
    · rintro ⟨⟨a,ha⟩,⟨w,hw,hg⟩⟩
      let x:X:=⟨(adaptEquiv s).symm (zcast a,w),(eq _ _).mpr ⟨ha,hw⟩,hg⟩
      have ex:adaptEquiv s x.val=(zcast a,w):=(adaptEquiv s).apply_symm_apply _
      have bx:b x=a:=by
        funext i
        have h1:zcast (b x)=zcast a:=(xb x).choose_spec.trans (congrArg Prod.fst ex)
        exact_mod_cast (show ((b x) i:ℝ)=(a i:ℝ) from congrFun h1 i)
      have vx:v x=w:=congrArg Prod.snd ex
      refine ⟨x,?_⟩
      apply Sigma.ext (Subtype.ext bx)
      apply (Subtype.heq_iff_coe_eq (fun z=>?p)).mpr vx
      change (z∈C (b x) ∧ reduceTor ((adaptEquiv s).symm (zcast (b x),z))∈G) ↔ _
      rw [bx]
  rw [Nat.card_congr (Equiv.ofBijective f bj),Nat.card_sigma]
  exact Finset.sum_coe_sort T (fun a=>Nat.card (sectionPoints s G a (C a)))
#print axioms actual_count_layers
end EhrhartCluster
