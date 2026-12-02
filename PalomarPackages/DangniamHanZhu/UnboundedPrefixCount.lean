module
public import QuantumGramFiber
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
variable {E:Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite E]
variable {A:Type*} [Finite A] {a:ℕ}
abbrev PrefixRange (f:A→Fin a→E) {t:ℕ} (ht:t≤a) :=
  Set.range (fun x:A=>fun i:Fin t=>f x (Fin.castLE ht i))
def prefixRestrict (f:A→Fin a→E) {t:ℕ} (ht:t+1≤a) :
    PrefixRange f ht→PrefixRange f (show t≤a by omega) := fun x=>
  ⟨fun i=>x.1 i.castSucc,by
    obtain ⟨w,hw⟩:=x.2
    refine ⟨w,?_⟩
    funext i
    exact congrFun hw i.castSucc⟩
theorem prefix_fixed_card (f:A→Fin a→E) {l:ℕ} (hl:l≤a)
    (hprefix:∀x y:A,∀i:Fin l,f x (Fin.castLE hl i)=f y (Fin.castLE hl i)) :
    Nat.card (PrefixRange f hl)≤1 := by
  have h:Subsingleton (PrefixRange f hl):=by
    constructor
    intro x y
    obtain ⟨u,hu⟩:=x.2
    obtain ⟨v,hv⟩:=y.2
    apply Subtype.ext
    funext i
    exact (congrFun hu i).symm.trans ((hprefix u v i).trans (congrFun hv i))
  simpa using Nat.card_le_card_of_injective (fun _ :PrefixRange f hl=>()) (fun _ _ _=>h.elim _ _)
theorem prefix_fiber_count (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate)
    (f:A→Fin a→E) (S:Submodule K E) {t q:ℕ} (ht:t+1≤a)
    (hgram:∀x y:A,∀i j,B (f x i) (f x j)=B (f y i) (f y j))
    (hpair:∀x y:A,∀v∈S,∀i:Fin a,B v (f x i)=B v (f y i))
    (p:PrefixRange f (show t≤a by omega))
    (hrank:t+q≤Module.finrank K (↥(S⊔Submodule.span K (Set.range p.1) : Submodule K E))) :
    Nat.card {x:PrefixRange f ht // prefixRestrict f ht x=p}≤2^(Module.finrank K E-q-t) := by
  let F:Type _:={x:PrefixRange f ht // prefixRestrict f ht x=p}
  by_cases hF:Nonempty F
  · let z:=Classical.choice hF
    let R:=S⊔Submodule.span K (Set.range p.1)
    have hpre (x:F) (i:Fin t) : x.1.1 i.castSucc=p.1 i :=
      congrFun (congrArg Subtype.val x.2) i
    have hmem (x:F) : x.1.1 (Fin.last t)-z.1.1 (Fin.last t)∈B.orthogonal R := by
      obtain ⟨u,hu⟩:=x.1.2
      obtain ⟨v,hv⟩:=z.1.2
      let L:=B.flip (x.1.1 (Fin.last t)-z.1.1 (Fin.last t))
      have hS:S≤LinearMap.ker L:=by
        intro w hw
        apply LinearMap.mem_ker.mpr
        change B w (x.1.1 (Fin.last t)-z.1.1 (Fin.last t))=0
        rw [LinearMap.BilinForm.sub_right,←congrFun hu (Fin.last t),←congrFun hv (Fin.last t),hpair u v w hw,sub_self]
      have hP:Submodule.span K (Set.range p.1)≤LinearMap.ker L:=by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        apply LinearMap.mem_ker.mpr
        change B (p.1 i) (x.1.1 (Fin.last t)-z.1.1 (Fin.last t))=0
        rw [LinearMap.BilinForm.sub_right]
        have hxi:= (congrFun hu i.castSucc).trans (hpre x i)
        have hzi:= (congrFun hv i.castSucc).trans (hpre z i)
        have hxl:=congrFun hu (Fin.last t)
        have hzl:=congrFun hv (Fin.last t)
        change f u (Fin.castLE ht i.castSucc)=p.1 i at hxi
        change f v (Fin.castLE ht i.castSucc)=p.1 i at hzi
        change f u (Fin.castLE ht (Fin.last t))=x.1.1 (Fin.last t) at hxl
        change f v (Fin.castLE ht (Fin.last t))=z.1.1 (Fin.last t) at hzl
        have he:B (p.1 i) (x.1.1 (Fin.last t))=B (p.1 i) (z.1.1 (Fin.last t)):=by
          calc
            _=B (f u (Fin.castLE ht i.castSucc)) (f u (Fin.castLE ht (Fin.last t))) := by rw [hxi,hxl]
            _=B (f v (Fin.castLE ht i.castSucc)) (f v (Fin.castLE ht (Fin.last t))) := hgram u v _ _
            _=_ := by rw [hzi,hzl]
        rw [he,sub_self]
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro w hw
      exact LinearMap.mem_ker.mp ((sup_le hS hP) hw)
    let g:F→B.orthogonal R:=fun x=>⟨x.1.1 (Fin.last t)-z.1.1 (Fin.last t),hmem x⟩
    have hg:Function.Injective g:=by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · exact sub_left_injective (congrArg Subtype.val hxy)
      · exact (hpre x j).trans (hpre y j).symm
    have hcard:=Nat.card_le_card_of_injective g hg
    rw [card_vec_dim (E:=B.orthogonal R),LinearMap.BilinForm.finrank_orthogonal hB] at hcard
    have hexp:Module.finrank K E-Module.finrank K R≤Module.finrank K E-q-t:=by
      change t+q≤Module.finrank K R at hrank
      omega
    exact hcard.trans (Nat.pow_le_pow_right (by decide) hexp)
  · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hF))]
    exact Nat.zero_le _
theorem partial_gram_prefix_count (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate)
    (f:A→Fin a→E) (S:Submodule K E) (l q:ℕ) (hl:l≤a)
    (_ha:a+q≤Module.finrank K E)
    (hprefix:∀x y:A,∀i:Fin l,f x (Fin.castLE hl i)=f y (Fin.castLE hl i))
    (hgram:∀x y:A,∀i j,B (f x i) (f x j)=B (f y i) (f y j))
    (hpair:∀x y:A,∀v∈S,∀i:Fin a,B v (f x i)=B v (f y i))
    (hrank:∀x:A,∀ (t:ℕ) (ht:t≤a),l≤t→
      t+q≤Module.finrank K (↥(S⊔Submodule.span K
        (Set.range (fun i:Fin t=>f x (Fin.castLE ht i))) : Submodule K E))) :
    Nat.card (Set.range f) ≤
      2^(gramExp (Module.finrank K E-q) a-gramExp (Module.finrank K E-q) l) := by
  let n:=Module.finrank K E-q
  have hcount : ∀ (t:ℕ) (ht:t≤a),l≤t→
      Nat.card (PrefixRange f ht)≤2^(gramExp n t-gramExp n l) := by
    intro t
    induction t with
    | zero =>
      intro ht hlt
      have he:l=0:=by omega
      subst l
      simpa only [Nat.sub_self,pow_zero] using prefix_fixed_card f ht hprefix
    | succ t ih =>
      intro ht hlt
      by_cases he:l=t+1
      · subst l
        simpa only [Nat.sub_self,pow_zero] using prefix_fixed_card f ht hprefix
      · have hlt':l≤t:=by omega
        have ht':t≤a:=by omega
        have hfib:∀ p:PrefixRange f ht',
            Nat.card {x:PrefixRange f ht // prefixRestrict f ht x=p}≤2^(n-t):=by
          intro p
          have hr:t+q≤Module.finrank K (↥(S⊔Submodule.span K (Set.range p.1) : Submodule K E)):=by
            obtain ⟨x,hx⟩:=p.2
            rw [←hx]
            exact hrank x t ht' hlt'
          exact prefix_fiber_count B hB f S ht hgram hpair p hr
        have hc:=card_fiber_le (prefixRestrict f ht) (2^(n-t)) hfib
        have hprev:=ih ht' hlt'
        have hm:=gramExp_mono n hlt'
        rw [gramExp_succ,show gramExp n t+(n-t)-gramExp n l=
          gramExp n t-gramExp n l+(n-t) by omega,pow_add]
        exact hc.trans (Nat.mul_le_mul_right _ hprev)
  have h:=hcount a (le_refl _) hl
  change Nat.card (Set.range f)≤_ at h
  exact h
#print axioms partial_gram_prefix_count
end
end QuantumCover
