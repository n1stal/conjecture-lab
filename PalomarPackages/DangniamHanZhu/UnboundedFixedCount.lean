module
public import UnboundedFrames
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {d a l:ℕ}

def RadFrame (i j:Fin 3) (C:Submodule K (Vec (Site d))) (T S:Finset (Site d))
    (u:Fin a→fixedSpace C T) (hl:l≤a) (e:ℕ) :=
  {O:DotIso (Site d) // imageBlock O i=C ∧ SlackGood O e ∧
      ∀ t:Fin l,∀v:fixedSpace C T,
        fixedCompression O j S (fixedSpace C T) (u (Fin.castLE hl t)) v=0}

instance {i j:Fin 3} {C:Submodule K (Vec (Site d))} {T S:Finset (Site d)}
    {u:Fin a→fixedSpace C T} {hl:l≤a} {e:ℕ} :
    Finite (RadFrame i j C T S u hl e) := Finite.of_injective Subtype.val Subtype.val_injective

theorem fixedFrameCount (i j k:Fin 3) (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (C:Submodule K (Vec (Site d))) (T S:Finset (Site d))
    (u:Fin a→fixedSpace C T) (hu:LinearIndependent K u) (hl:l≤a)
    (e:ℕ) (hT:T.card≤2*d) (ha:a≤2*d) (hld:2*l≤d) (he:3*e≤l) :
    Nat.card (RadFrame i j C T S u hl e)≤
      2^(2*(l+gramExp d l)+(gramExp (2*d-(l-3*e)) a-gramExp (2*d-(l-3*e)) l)+frameFiberExp d a) := by
  classical
  let A:=RadFrame i j C T S u hl e
  let w:A→Fin a→OrthBlock (d:=d) i:=fun O=>invFrame i C T u O.val O.property.1
  let Gj:Fin l→Fin l→K:=fun t b=> -dotForm (maskLin S (u (Fin.castLE hl t)).val) (u (Fin.castLE hl b)).val
  let Gk:Fin l→Fin l→K:=fun t b=>dotForm (u (Fin.castLE hl t)).val (u (Fin.castLE hl b)).val+
    dotForm (maskLin S (u (Fin.castLE hl t)).val) (u (Fin.castLE hl b)).val
  let B:=GramVectors (dotForm (V:=Fin d)) Gj × GramVectors (dotForm (V:=Fin d)) Gk
  let f:A→B:=fun O=>⟨
    ⟨fun t=>readBlock (w O (Fin.castLE hl t)).val j,fun t b=>
      (radical_prefix_pair i j k hij hik hjk C T S u hl O.val O.property.1 O.property.2.2 t (Fin.castLE hl b)).1⟩,
    ⟨fun t=>readBlock (w O (Fin.castLE hl t)).val k,fun t b=>
      (radical_prefix_pair i j k hij hik hjk C T S u hl O.val O.property.1 O.property.2.2 t (Fin.castLE hl b)).2⟩⟩
  have hn:2*l≤Module.finrank K (Vec (Fin d)):=by simpa [dot_vec_dim] using hld
  have hB:Nat.card B≤2^(2*(l+gramExp d l)):=by
    rw [Nat.card_prod]
    have h1:=gramVectors_small_count dotForm dot_nondegenerate Gj hn
    have h2:=gramVectors_small_count dotForm dot_nondegenerate Gk hn
    rw [dot_vec_dim,Fintype.card_fin] at h1 h2
    calc
      _ ≤ 2^(l+gramExp d l)*2^(l+gramExp d l):=Nat.mul_le_mul h1 h2
      _ = _ := by rw [←pow_add]; congr 1; omega
  let q:=l-3*e
  have hfib:∀ b:B,Nat.card {O:A // f O=b}≤2^((gramExp (2*d-q) a-gramExp (2*d-q) l)+frameFiberExp d a) := by
    intro b
    let F:Type _:={O:A // f O=b}
    by_cases hF:Nonempty F
    · let O₀:=Classical.choice hF
      let E:=OrthBlock (d:=d) i
      let wF:F→Fin a→E:=fun O=>w O.val
      let D:=Submodule.span K (Set.range (fun t:Fin l=>wF O₀ (Fin.castLE hl t)))
      let P:=D.map (orthMask i j hij)⊔D.map (orthMask i k hik)
      have hrj (O O':F) (t:Fin l) :
          readBlock (wF O (Fin.castLE hl t)).val j=readBlock (wF O' (Fin.castLE hl t)).val j:=by
        exact congrFun (congrArg (fun z:B=>z.1.val) (O.property.trans O'.property.symm)) t
      have hrk (O O':F) (t:Fin l) :
          readBlock (wF O (Fin.castLE hl t)).val k=readBlock (wF O' (Fin.castLE hl t)).val k:=by
        exact congrFun (congrArg (fun z:B=>z.2.val) (O.property.trans O'.property.symm)) t
      have hpre : ∀O O':F,∀t:Fin l,wF O (Fin.castLE hl t)=wF O' (Fin.castLE hl t):=by
        intro O O' t
        apply Subtype.ext
        ext v
        have hv:v.1=i∨v.1=j∨v.1=k:=by omega
        rcases hv with hv|hv|hv
        · have h1:=congrFun (orth_mask_zero i (wF O (Fin.castLE hl t)).property) v
          have h2:=congrFun (orth_mask_zero i (wF O' (Fin.castLE hl t)).property) v
          simp [blockMask_apply,hv] at h1 h2
          exact h1.trans h2.symm
        · have h:=congrFun (hrj O O' t) v.2
          have hv':(j,v.2)=v:=Prod.ext hv.symm rfl
          simpa [readBlock,hv'] using h
        · have h:=congrFun (hrk O O' t) v.2
          have hv':(k,v.2)=v:=Prod.ext hv.symm rfl
          simpa [readBlock,hv'] using h
      have hgram : ∀O O':F,∀s t,(dotForm.restrict E) (wF O s) (wF O t)=
          (dotForm.restrict E) (wF O' s) (wF O' t):=by
        intro O O' s t
        change dotForm (O.val.val.val.symm (u s).val) (O.val.val.val.symm (u t).val)=
          dotForm (O'.val.val.val.symm (u s).val) (O'.val.val.val.symm (u t).val)
        rw [dot_inverse,dot_inverse]
      have hpj (O O':F) (s:Fin l) (t:Fin a) :
          (dotForm.restrict E) (orthMask i j hij (wF O₀ (Fin.castLE hl s))) (wF O t)=
          (dotForm.restrict E) (orthMask i j hij (wF O₀ (Fin.castLE hl s))) (wF O' t):=by
        change dotForm (blockMask d j (wF O₀ (Fin.castLE hl s)).val) (wF O t).val=
          dotForm (blockMask d j (wF O₀ (Fin.castLE hl s)).val) (wF O' t).val
        rw [dot_blockMask,dot_blockMask,hrj O₀ O s]
        have h1:dotForm (readBlock (wF O (Fin.castLE hl s)).val j) (readBlock (wF O t).val j)=_ :=
          (radical_prefix_pair i j k hij hik hjk C T S u hl O.val.val O.val.property.1 O.val.property.2.2 s t).1
        rw [h1,hrj O O' s]
        exact (radical_prefix_pair i j k hij hik hjk C T S u hl O'.val.val O'.val.property.1 O'.val.property.2.2 s t).1.symm
      have hpk (O O':F) (s:Fin l) (t:Fin a) :
          (dotForm.restrict E) (orthMask i k hik (wF O₀ (Fin.castLE hl s))) (wF O t)=
          (dotForm.restrict E) (orthMask i k hik (wF O₀ (Fin.castLE hl s))) (wF O' t):=by
        change dotForm (blockMask d k (wF O₀ (Fin.castLE hl s)).val) (wF O t).val=
          dotForm (blockMask d k (wF O₀ (Fin.castLE hl s)).val) (wF O' t).val
        rw [dot_blockMask,dot_blockMask,hrk O₀ O s]
        have h1:dotForm (readBlock (wF O (Fin.castLE hl s)).val k) (readBlock (wF O t).val k)=_ :=
          (radical_prefix_pair i j k hij hik hjk C T S u hl O.val.val O.val.property.1 O.val.property.2.2 s t).2
        rw [h1,hrk O O' s]
        exact (radical_prefix_pair i j k hij hik hjk C T S u hl O'.val.val O'.val.property.1 O'.val.property.2.2 s t).2.symm
      have hpair : ∀O O':F,∀v∈P,∀t:Fin a,(dotForm.restrict E) v (wF O t)=
          (dotForm.restrict E) v (wF O' t):=by
        intro O O' v hv t
        let L: E→ₗ[K] K := (dotForm.restrict E).flip (wF O t-wF O' t)
        have hj:D.map (orthMask i j hij)≤ LinearMap.ker L:=by
          apply Submodule.map_le_iff_le_comap.mpr
          apply Submodule.span_le.mpr
          rintro _ ⟨s,rfl⟩
          change (orthMask i j hij) (wF O₀ (Fin.castLE hl s))∈LinearMap.ker L
          rw [LinearMap.mem_ker]
          change (dotForm.restrict E) _ (wF O t-wF O' t)=0
          rw [LinearMap.BilinForm.sub_right,hpj O O' s t,sub_self]
        have hk:D.map (orthMask i k hik)≤ LinearMap.ker L:=by
          apply Submodule.map_le_iff_le_comap.mpr
          apply Submodule.span_le.mpr
          rintro _ ⟨s,rfl⟩
          change (orthMask i k hik) (wF O₀ (Fin.castLE hl s))∈LinearMap.ker L
          rw [LinearMap.mem_ker]
          change (dotForm.restrict E) _ (wF O t-wF O' t)=0
          rw [LinearMap.BilinForm.sub_right,hpk O O' s t,sub_self]
        have hz:=LinearMap.mem_ker.mp ((sup_le hj hk) hv)
        change (dotForm.restrict E) v (wF O t-wF O' t)=0 at hz
        rw [LinearMap.BilinForm.sub_right,sub_eq_zero] at hz
        exact hz
      have hrank:∀O:F,∀t:ℕ,(ht:t≤a)→l≤t→t+q≤Module.finrank K
          (P⊔Submodule.span K (Set.range (fun s:Fin t=>wF O (Fin.castLE ht s))) : Submodule K E):=by
        intro O t ht hlt
        have hD:D=Submodule.span K (Set.range (fun b:Fin l=>wF O (Fin.castLE hl b))):=by
          have h : (fun b:Fin l=>wF O₀ (Fin.castLE hl b)) = (fun b:Fin l=>wF O (Fin.castLE hl b)) := funext (hpre O₀ O)
          exact congrArg (fun g=>Submodule.span K (Set.range g)) h
        have hh:=invFrame_prefixRank i j k hij hik hjk C T u hu hl O.val.val O.val.property.1 e O.val.property.2.1 hT t ht
        dsimp only at hh
        change t+l≤Module.finrank K (Submodule.span K (Set.range (fun s:Fin t=>wF O (Fin.castLE ht s)))⊔
          ((Submodule.span K (Set.range (fun b:Fin l=>wF O (Fin.castLE hl b)))).map (orthMask i j hij)⊔
          (Submodule.span K (Set.range (fun b:Fin l=>wF O (Fin.castLE hl b)))).map (orthMask i k hik)) : Submodule K E)+3*e at hh
        rw [←hD,sup_comm] at hh
        change t+l≤Module.finrank K (P⊔_ : Submodule K E)+3*e at hh
        omega
      have hnd:(dotForm.restrict E).Nondegenerate:=complement_nd dotForm dot_nondegenerate dot_refl (blockSpace d i) (support_nd (block d i))
      have ha':a+q≤Module.finrank K E:=(hrank O₀ a le_rfl hl).trans (Submodule.finrank_le _)
      have hcount:=partial_gram_prefix_count (dotForm.restrict E) hnd wF P l q hl ha' hpre hgram hpair hrank
      change Nat.card (Set.range wF)≤_ at hcount
      rw [block_orth_dim] at hcount
      let g:F→Set.range wF:=fun O=>⟨wF O,⟨O,rfl⟩⟩
      have hframes:∀ z:Set.range wF,Nat.card {O:F //g O=z}≤2^(frameFiberExp d a):=by
        intro z
        let v:Fin a→Vec (Site d):=fun t=>(z.val t).val
        let φ:{O:F //g O=z}→BlockFrameFiber i C (fun t=>(u t).val) v:=fun O=>⟨O.val.val.val,
          O.val.val.property.1,fun t=>congrArg Subtype.val (congrFun (congrArg Subtype.val O.property) t)⟩
        have hi:Function.Injective φ:=by
          intro x y h
          exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z:BlockFrameFiber i C (fun t=>(u t).val) v=>z.val) h)))
        have huli:LinearIndependent K (fun t=>(u t).val):=
          hu.map' (fixedSpace C T).subtype (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
        exact (Nat.card_le_card_of_injective φ hi).trans (imageBlock_inverse_frame_fiber_le i C _ huli (fun t=>(u t).property.2) v ha)
      exact (card_fiber_le g _ hframes).trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ hcount)
    · change Nat.card F≤_
      rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hF))]
      exact Nat.zero_le _
  refine (card_fiber_le f _ hfib).trans ?_
  have hh:=Nat.mul_le_mul_right (2^((gramExp (2*d-q) a-gramExp (2*d-q) l)+frameFiberExp d a)) hB
  rw [←pow_add] at hh
  simpa [q,Nat.add_assoc] using hh
end
end QuantumCover
