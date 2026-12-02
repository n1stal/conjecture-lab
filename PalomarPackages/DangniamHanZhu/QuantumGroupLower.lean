module
public import QuantumSympCount
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
variable {E:Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite E]
def PairingOne (B:LinearMap.BilinForm K E) (x:E) := {y:E // B x y=1}
instance pairingOneFinite (B:LinearMap.BilinForm K E) (x:E) : Finite (PairingOne B x) :=
  Finite.of_injective Subtype.val Subtype.val_injective
lemma pairingOne_card (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate) {x:E} (hx:x≠0) :
    Nat.card (PairingOne B x)=2^(Module.finrank K E-1) := by
  obtain ⟨z,hz⟩:=pairing_one_exists B hB hx
  let f:(LinearMap.ker (B x)) ≃ PairingOne B x := {
    toFun:=fun y=>⟨y.1+z,by simp [LinearMap.BilinForm.add_right,LinearMap.mem_ker.mp y.2,hz]⟩
    invFun:=fun y=>⟨y.1-z,by simp [LinearMap.BilinForm.sub_right,LinearMap.mem_ker,y.2,hz]⟩
    left_inv:=fun y=>Subtype.ext (add_sub_cancel_right y.1 z)
    right_inv:=fun y=>Subtype.ext (sub_add_cancel y.1 z) }
  have hr:LinearMap.range (B x)=⊤:=by
    apply top_unique
    intro a _
    exact ⟨a • z,by simp [hz]⟩
  have hdim:=LinearMap.finrank_range_add_finrank_ker (B x)
  rw [hr,finrank_top,Module.finrank_self] at hdim
  rw [Nat.card_congr f.symm,card_vec_dim]
  congr 1
  omega
lemma formPair_card_lower (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate) (hr:0<Module.finrank K E) :
    2^(2*(Module.finrank K E-1))≤Nat.card (FormPair B) := by
  obtain ⟨e,he⟩:=(Module.finrank_pos_iff_exists_ne_zero (R:=K) (M:=E)).mp hr
  let F:PairingOne B e→Type _:=fun x=>PairingOne B x.1
  let f:(Σ x:PairingOne B e,F x)→FormPair B := fun p=>⟨(p.1.1,p.2.1),p.2.2⟩
  have hinj:Function.Injective f:=by
    intro a b h
    obtain ⟨x,y⟩:=a
    obtain ⟨u,v⟩:=b
    have heq:=congrArg Subtype.val h
    have hx:x=u:=Subtype.ext (congrArg Prod.fst heq)
    subst u
    have hy:y=v:=Subtype.ext (congrArg Prod.snd heq)
    subst v
    rfl
  have hf:=card_sigma_lower (B:=F) (2^(Module.finrank K E-1)) (fun x=>by
    rw [pairingOne_card B hB]
    intro h
    have hp:=x.2
    rw [h,LinearMap.BilinForm.zero_right] at hp
    exact zero_ne_one hp)
  rw [pairingOne_card B hB he,←pow_add] at hf
  have h:=hf.trans (Nat.card_le_card_of_injective f hinj)
  simpa [two_mul] using h
def evalPair (B:LinearMap.BilinForm K E) {e f:E} (h:B e f=1) : FormIso B→FormPair B :=
  fun O=>⟨(O.1 e,O.1 f),by rw [O.2,h]⟩
lemma evalPair_fiber_lower (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate) (ha:B.IsAlt)
    {e f:E} (hef:B e f=1) (p:FormPair B) :
    Nat.card (FormIso (B.restrict (B.orthogonal (pairSpace e f)))) ≤
    Nat.card {O:FormIso B // evalPair B hef O=p} := by
  obtain ⟨O,hOe,hOf⟩:=symp_transitive_pair B hB ha hef p.2
  let ext:=extendOrthIso B ha.isRefl (pairSpace e f) (pairSpace_nd B ha hef)
  let F:FormIso (B.restrict (B.orthogonal (pairSpace e f)))→{Q:FormIso B // evalPair B hef Q=p}:=
    fun Q=>⟨isoTrans (ext Q) O,by
      apply Subtype.ext
      change ((isoTrans (ext Q) O).1 e,(isoTrans (ext Q) O).1 f)=p.1
      rw [isoTrans_apply,isoTrans_apply]
      have he:=extendOrthIso_left B ha.isRefl (pairSpace e f) (pairSpace_nd B ha hef) Q ⟨e,pairSpace_left e f⟩
      have hf:=extendOrthIso_left B ha.isRefl (pairSpace e f) (pairSpace_nd B ha hef) Q ⟨f,pairSpace_right e f⟩
      change (ext Q).1 e=e at he
      change (ext Q).1 f=f at hf
      rw [he,hf,hOe,hOf]⟩
  have hinj:Function.Injective F:=by
    intro Q R h
    have he:ext Q=ext R:=by
      apply Subtype.ext
      ext x
      apply O.1.injective
      have hh:=congrArg (fun z:{Q:FormIso B // evalPair B hef Q=p}=>z.1.1 x) h
      exact hh
    exact extendOrthIso_injective B ha.isRefl (pairSpace e f) (pairSpace_nd B ha hef) he
  exact Nat.card_le_card_of_injective F hinj
universe u
theorem symp_group_lower (m:ℕ) :
    ∀ {E:Type u} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite E]
      (B:LinearMap.BilinForm K E) (_hB:B.Nondegenerate) (_ha:B.IsAlt)
      (_hr:Module.finrank K E=2*m), 2^(2*m*m)≤Nat.card (FormIso B) := by
  induction m with
  | zero =>
    intro E _ _ _ _ B _ _ _
    have h:Nonempty (FormIso B):=⟨isoId B⟩
    have hp:0<Nat.card (FormIso B):=Nat.card_pos
    simp only [mul_zero,pow_zero]
    omega
  | succ m ih =>
    intro E _ _ _ _ B hB ha hr
    obtain ⟨e,he⟩:=(Module.finrank_pos_iff_exists_ne_zero (R:=K) (M:=E)).mp (by omega)
    obtain ⟨f,hf⟩:=pairing_one_exists B hB he
    let P:=pairSpace e f
    let W:=B.orthogonal P
    let B':=B.restrict W
    have hW:Module.finrank K W=2*m:=by
      dsimp [W,P]
      rw [LinearMap.BilinForm.finrank_orthogonal hB,pairSpace_dim B ha hf,hr]
      omega
    have hn':B'.Nondegenerate:=complement_nd B hB ha.isRefl P (pairSpace_nd B ha hf)
    have ha':B'.IsAlt:=fun x=>ha.self_eq_zero x.1
    have hlo:=ih B' hn' ha' hW
    have hfib:∀ p:FormPair B,2^(2*m*m)≤Nat.card {O:FormIso B // evalPair B hf O=p}:=
      fun p=>hlo.trans (evalPair_fiber_lower B hB ha hf p)
    have hsum:=card_fiber_lower (evalPair B hf) (2^(2*m*m)) hfib
    have hp:=formPair_card_lower B hB (by omega)
    have hh:2^(2*(Module.finrank K E-1))*2^(2*m*m)≤Nat.card (FormIso B):=
      (Nat.mul_le_mul_right _ hp).trans hsum
    rw [←pow_add,hr] at hh
    have hExp:2*(2*(m+1)-1)+2*m*m=2*(m+1)*(m+1):=by
      have h:2*(m+1)-1=2*m+1:=by omega
      rw [h]
      ring
    rwa [hExp] at hh
#print axioms symp_group_lower
end
end QuantumCover
