module
public import QuantumDotGroup
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
variable {E:Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite E]
theorem extend_prefix {a k:ℕ} (ha:a≤k) (hk:k≤Module.finrank K E)
    {x:Fin a→E} (hx:LinearIndependent K x) :
    ∃ y:Fin k→E,LinearIndependent K y ∧ ∀ i:Fin a,y (Fin.castLE ha i)=x i := by
  induction k with
  | zero =>
    have h:a=0:=by omega
    subst a
    exact ⟨x,hx,fun i=>Fin.elim0 i⟩
  | succ k ih =>
    by_cases h:a=k+1
    · subst a
      exact ⟨x,hx,fun i=>rfl⟩
    · have ha':a≤k:=by omega
      obtain ⟨y,hy,hp⟩:=ih ha' (by omega)
      obtain ⟨z,hz⟩:=exists_linearIndependent_snoc_of_lt_finrank hy (by omega)
      refine ⟨Fin.snoc y z,hz,?_⟩
      intro i
      have he:Fin.castLE ha i=(Fin.castLE ha' i).castSucc:=rfl
      rw [he,Fin.snoc_castSucc,hp]
def subspaceFrame (B:LinearMap.BilinForm K E) (P:Submodule K E) {k:ℕ}
    (b:Fin k→P) (hb:LinearIndependent K b) (O:FormIso B)
    (hm:∀ y∈P,O.1 y∈P) :
    GramFrame (B.restrict P) (fun i j=>B.restrict P (b i) (b j)) := by
  let f:Fin k→P:=fun i=>⟨O.1 (b i),hm _ (b i).2⟩
  refine ⟨f,?_,?_⟩
  · apply LinearIndependent.of_comp P.subtype
    have hi:LinearIndependent K (fun i=>(b i:E)):=
      hb.map' P.subtype (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
    exact hi.map' O.1.toLinearMap (LinearMap.ker_eq_bot_of_injective O.1.injective)
  · intro i j
    exact O.2 _ _
def StabilizerPrefix (B:LinearMap.BilinForm K E) (P:Submodule K E) {a:ℕ}
    (x:Fin a→B.orthogonal P) :=
  {R:FormIso B // (∀ y∈P,R.1 y∈P) ∧
    (∀ y∈B.orthogonal P,R.1 y∈B.orthogonal P) ∧
    ∀ i:Fin a,R.1 (x i)=x i}
theorem stabilizerPrefix_card (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate)
    (hR:B.IsRefl) (P:Submodule K E) (hP:(B.restrict P).Nondegenerate)
    {a:ℕ} (x:Fin a→B.orthogonal P) (hx:LinearIndependent K x)
    (ha:a≤Module.finrank K (B.orthogonal P)) :
    Nat.card (StabilizerPrefix B P x) ≤
     2^(gramExp (Module.finrank K P) (Module.finrank K P) +
      (gramExp (Module.finrank K (B.orthogonal P)) (Module.finrank K (B.orthogonal P))-
       gramExp (Module.finrank K (B.orthogonal P)) a)) := by
  let W:=B.orthogonal P
  let k:=Module.finrank K P
  let l:=Module.finrank K W
  let bp:=Module.finBasis K P
  have hbp:LinearIndependent K bp:=bp.linearIndependent
  obtain ⟨bw,hbw,hprefix⟩:=extend_prefix (E:=W) ha (le_refl l) hx
  have hsp:Submodule.span K (Set.range (fun i:Fin k=>bp i))=⊤:=bp.span_eq
  have hsw:Submodule.span K (Set.range bw)=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hbw,Fintype.card_fin]
  let G:Fin k→Fin k→K:=fun i j=>B.restrict P (bp i) (bp j)
  let H:Fin l→Fin l→K:=fun i j=>B.restrict W (bw i) (bw j)
  let f:StabilizerPrefix B P x→
      GramFrame (B.restrict P) G × FixedPrefixFrame (B.restrict W) H ha x :=
    fun O=>⟨subspaceFrame B P bp hbp O.1 O.2.1,
      ⟨subspaceFrame B W bw hbw O.1 O.2.2.1,fun i=>by
        apply Subtype.ext
        change O.1.1 (bw (Fin.castLE ha i):E)=x i
        rw [hprefix]
        exact O.2.2.2 i⟩⟩
  have hi:Function.Injective f:=by
    intro R S he
    have hp:=congrArg Prod.fst he
    have hw:=congrArg Prod.snd he
    have hp_eq:(R.1.1.toLinearMap.comp P.subtype)=(S.1.1.toLinearMap.comp P.subtype):=by
      apply LinearMap.ext_on hsp
      rintro _ ⟨j,rfl⟩
      exact congrArg Subtype.val (congrFun (congrArg Subtype.val hp) j)
    have hw_eq:(R.1.1.toLinearMap.comp W.subtype)=(S.1.1.toLinearMap.comp W.subtype):=by
      apply LinearMap.ext_on hsw
      rintro _ ⟨j,rfl⟩
      exact congrArg Subtype.val (congrFun (congrArg Subtype.val (congrArg Subtype.val hw)) j)
    apply Subtype.ext
    apply Subtype.ext
    ext y
    let hC:=B.isCompl_orthogonal_of_restrict_nondegenerate hR hP
    let e:=Submodule.prodEquivOfIsCompl P W hC
    let z:=e.symm y
    have hy:(z.1:E)+(z.2:E)=y:=e.apply_symm_apply y
    have hp':R.1.1 (z.1:E)=S.1.1 z.1:=DFunLike.congr_fun hp_eq z.1
    have hw':R.1.1 (z.2:E)=S.1.1 z.2:=DFunLike.congr_fun hw_eq z.2
    rw [←hy,map_add,map_add,hp',hw']
  have hcard:=Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at hcard
  have h1:=gramFrame_count (B.restrict P) hP k G
  have h2:=fixedPrefix_count (B.restrict W) (complement_nd B hB hR P hP) l a H ha x
  rw [pow_add]
  exact hcard.trans (Nat.mul_le_mul h1 h2)
#print axioms stabilizerPrefix_card
end
end QuantumCover
