module
public import QuantumEventCount

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
set_option linter.unusedSectionVars false
variable {d:ℕ}

def readBlock (x:Vec (Site d)) (i:Fin 3) : Vec (Fin d) := fun v=>x (i,v)

theorem dot_blockMask (i:Fin 3) (x y:Vec (Site d)) :
    dotForm (blockMask d i x) y=dotForm (readBlock x i) (readBlock y i) := by
  rw [dot_apply,dot_apply,Fintype.sum_prod_type]
  have h : ∀ j:Fin 3,(∑ v:Fin d,(blockMask d i x) (j,v)*y (j,v)) =
      if j=i then ∑ v:Fin d,x (i,v)*y (i,v) else 0 := by
    intro j
    by_cases hj:j=i
    · subst j
      simp [blockMask_apply]
    · simp [blockMask_apply,hj]
  rw [sum_congr rfl (fun j _=>h j)]
  simp [readBlock]

theorem dot_split_two (i j k:Fin 3) (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (x y:Vec (Site d)) (hx:blockMask d i x=0) :
    dotForm x y=dotForm (readBlock x j) (readBlock y j)+dotForm (readBlock x k) (readBlock y k) := by
  have hs:=erase_eq_pair j k i hjk (Ne.symm hij) (Ne.symm hik) x
  rw [hx,add_zero] at hs
  calc
    _ = dotForm (blockMask d j x+blockMask d k x) y:=by rw [←hs]
    _ = _:=by rw [LinearMap.BilinForm.add_left,dot_blockMask,dot_blockMask]

theorem dot_inverse_block (O:DotIso (Site d)) (j:Fin 3) (u v:Vec (Site d)) :
    dotForm (readBlock (O.val.symm u) j) (readBlock (O.val.symm v) j) =
      dotForm (projectBlock O j u) v := by
  rw [←dot_blockMask,projectBlock_apply]
  conv_rhs=>rw [←O.val.apply_symm_apply v,O.property]

theorem dot_inverse (O:DotIso (Site d)) (u v:Vec (Site d)) :
    dotForm (O.val.symm u) (O.val.symm v)=dotForm u v := by
  rw [←O.property,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def fixedCompression (O:DotIso (Site d)) (j:Fin 3) (S:Finset (Site d))
    (U:Submodule K (Vec (Site d))) : LinearMap.BilinForm K U :=
  dotForm.comp ((projectBlock O j+maskLin S).comp U.subtype) U.subtype

theorem fixedCompression_apply (O:DotIso (Site d)) (j:Fin 3) (S:Finset (Site d))
    (U:Submodule K (Vec (Site d))) (u v:U) :
    fixedCompression O j S U u v =
      dotForm (projectBlock O j u.val) v.val+dotForm (maskLin S u.val) v.val := by
  simp [fixedCompression,LinearMap.BilinForm.comp_apply]

theorem fixedCompression_rank (O:DotIso (Site d)) (i j:Fin 3) (T S:Finset (Site d))
    (U:Submodule K (Vec (Site d))) (hU:U=compSpace O i T) :
    Module.finrank K (LinearMap.range (fixedCompression O j S U))=compRank O i j T S := by
  subst U
  rfl

theorem projRank_le_dim (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) :
    projRank O i T≤d := by
  have h:=(restrictionBlockMap O i T).finrank_range_le
  rw [restrictionBlockMap_range,block_finrank] at h
  exact h

theorem gramExp_tail_double (n a:ℕ) (ha:a≤n) :
    2*(gramExp n n-gramExp n a)=(n-a)*(n-a+1) := by
  have h1:=gramExp_double n n (by omega)
  have h2:=gramExp_double n a ha
  have hmono:=gramExp_mono n ha
  have hna:n-a+a=n:=by omega
  have hn1:n*(n-1)+n=n*n:=by
    by_cases hz:n=0
    · simp [hz]
    · calc
        _ = n*(n-1)+n*1:=by simp
        _ = n*(n-1+1):=by rw [Nat.mul_add]
        _ = _:=by rw [Nat.sub_add_cancel (by omega)]
  have ha1:a*(a-1)+a=a*a:=by
    by_cases hz:a=0
    · simp [hz]
    · calc
        _ = a*(a-1)+a*1:=by simp
        _ = a*(a-1+1):=by rw [Nat.mul_add]
        _ = _:=by rw [Nat.sub_add_cancel (by omega)]
  have hsub : gramExp n n-gramExp n a+gramExp n a=gramExp n n:=Nat.sub_add_cancel hmono
  nlinarith [congrArg (fun x:ℕ=>x*x) hna]

theorem balanced_exp_scalar (d a:ℕ) (hd:100≤d) (hal:990*d≤1000*a)
    (hau:1000*a≤1001*d) (ha:a≤2*d) :
    balancedGramExp d a+frameFiberExp d a≤241*d*d/100+5*d := by
  have haU:100*a≤101*d:=by omega
  have haL:99*d≤100*a:=by omega
  have hlin:100*(d+a+1)≤202*d:=by omega
  have hsq : (100*(d+a+1))^2≤(202*d)^2:=Nat.pow_le_pow_left hlin _
  have hq:6*((d+a+1)^2/6)≤(d+a+1)^2:=by omega
  have hk:100*(d/100)≤d:=by omega
  have hkprod:=Nat.mul_le_mul_left (2*a) hk
  have haprod:=Nat.mul_le_mul_right (2*d) haU
  have hZ:100*balancedGramExp d a≤139*d*d+300*d:=by
    unfold balancedGramExp
    nlinarith [hsq,hq,hkprod,haprod]
  have hdd:=gramExp_tail_double d 0 (by omega)
  have hz:gramExp d 0=0:=by simp [gramExp]
  simp only [hz,Nat.sub_zero] at hdd
  have htail:=gramExp_tail_double (2*d) a ha
  have htailL:100*(2*d-a)≤101*d:=by omega
  have htailSq : (100*(2*d-a))^2≤(101*d)^2:=Nat.pow_le_pow_left htailL _
  have hH:100*frameFiberExp d a≤102*d*d+200*d:=by
    unfold frameFiberExp
    nlinarith [hdd,htail,htailSq]
  have hsum:100*(balancedGramExp d a+frameFiberExp d a)≤241*d*d+500*d:=by nlinarith
  have hdvd:241*d*d+500*d=100*(241*d*d/100+5*d)+(241*d*d)%100 := by omega
  omega

def FrameFiberBound (d:ℕ) : Prop :=
  ∀ (i:Fin 3) (C:Submodule K (Vec (Site d))) (a:ℕ)
    (u v:Fin a→Vec (Site d)),
    LinearIndependent K u →
    (∀ k,u k∈dotForm.orthogonal C) →
    a≤2*d →
    Nat.card {O:DotIso (Site d) // imageBlock O i=C ∧ ∀ k,O.val.symm (u k)=v k}≤
      2^(frameFiberExp d a)

set_option maxHeartbeats 0 in
theorem balanced_fixed_block_count (hd:100≤d) (m:Setting (Site d)) (i j:Fin 3)
    (C:Submodule K (Vec (Site d))) (hF:FrameFiberBound d) :
    Nat.card {O:DotIso (Site d) // BalancedEvent O m i j ∧ imageBlock O i=C}≤
      2^(241*d*d/100+5*d) := by
  classical
  let A:Type _ := {O:DotIso (Site d) // BalancedEvent O m i j ∧ imageBlock O i=C}
  by_cases hA:Nonempty A
  · let O₀:=Classical.choice hA
    let T:=changed m i
    let S:=typeClass m j
    let U:Submodule K (Vec (Site d)):=supportSpace T⊓dotForm.orthogonal C
    let a:=Module.finrank K U
    have hU (x:A):U=compSpace x.val i T := by
      simp [U,compSpace,x.property.2]
    have hdim:=compSpace_dim O₀.val i T
    rw [←hU O₀] at hdim
    change a=T.card-projRank O₀.val i T at hdim
    have hij:i≠j:=O₀.property.1.1
    have ht:T.card≤2*d:=O₀.property.1.2.1
    have htl:1990*d≤1000*T.card:=O₀.property.1.2.2.1
    have hrl:999*d≤1000*projRank O₀.val i T:=O₀.property.1.2.2.2.1
    have hru:=projRank_le_dim O₀.val i T
    have hal:990*d≤1000*a:=by omega
    have hau:1000*a≤1001*d:=by omega
    have ha:a≤2*d:=by omega
    have hthird : ∀ i j:Fin 3,i≠j→∃ k:Fin 3,i≠k∧j≠k := by decide
    obtain ⟨k,hik,hjk⟩:=hthird i j hij
    let b:Module.Basis (Fin a) K U := Module.finBasis K U
    let u:Fin a→Vec (Site d):=fun l=>(b l).val
    have hu:LinearIndependent K u:=b.linearIndependent.map' U.subtype U.ker_subtype
    have horth : ∀ l,u l∈dotForm.orthogonal C := fun l=>(b l).property.2
    let B:= {f:LinearMap.BilinForm K U // Module.finrank K (LinearMap.range f)≤d/100}
    have : Finite (LinearMap.BilinForm K U) :=
      Finite.of_injective
        (fun f:LinearMap.BilinForm K U=>fun x y:U=>f x y)
        (fun f g h=>by ext x y;exact congrFun (congrFun h x) y)
    let BO (x:A):B:=⟨fixedCompression x.val j S U,by
      have h:=fixedCompression_rank x.val i j T S U (hU x)
      have hcr:=x.property.1.2.2.2.2
      change 1000*compRank x.val i j T S≤10*d at hcr
      rw [h]
      omega⟩
    let Q (x:A):Fin a→Vec (Fin d):=fun l=>readBlock (x.val.val.symm (u l)) j
    let H (x:A):Fin a→Vec (Fin d):=fun l=>readBlock (x.val.val.symm (u l)) k
    let GQ (B':B):Fin a→Fin a→K:=fun l l'=>B'.val (b l) (b l')+
      dotForm (maskLin S (u l)) (u l')
    let GH (B':B):Fin a→Fin a→K:=fun l l'=>dotForm (u l) (u l')+GQ B' l l'
    have hQ (x:A) (l l':Fin a) :
        dotForm (Q x l) (Q x l')=GQ (BO x) l l' := by
      change dotForm (readBlock (x.val.val.symm (u l)) j) (readBlock (x.val.val.symm (u l')) j)=_
      rw [dot_inverse_block]
      change dotForm (projectBlock x.val j (u l)) (u l') =
        fixedCompression x.val j S U (b l) (b l')+dotForm (maskLin S (u l)) (u l')
      rw [fixedCompression_apply]
      change dotForm (projectBlock x.val j (u l)) (u l') =
        dotForm (projectBlock x.val j (u l)) (u l')+dotForm (maskLin S (u l)) (u l')+
          dotForm (maskLin S (u l)) (u l')
      rw [add_assoc,zmod2_add_self,add_zero]
    have hmask (x:A) (l:Fin a):blockMask d i (x.val.val.symm (u l))=0 := by
      apply (orthogonal_image_iff x.val i _).mp
      rw [x.property.2]
      exact horth l
    have hH (x:A) (l l':Fin a) :
        dotForm (H x l) (H x l')=GH (BO x) l l' := by
      have hh:=dot_split_two i j k hij hik hjk (x.val.val.symm (u l))
        (x.val.val.symm (u l')) (hmask x l)
      rw [dot_inverse] at hh
      change dotForm (u l) (u l')=dotForm (Q x l) (Q x l')+dotForm (H x l) (H x l') at hh
      change dotForm (H x l) (H x l')=dotForm (u l) (u l')+GQ (BO x) l l'
      rw [←hQ,hh,add_comm (dotForm (Q x l) (Q x l')) (dotForm (H x l) (H x l')),
        add_assoc,zmod2_add_self,add_zero]
    let F:B→Type _:=fun B'=>GramVectors (dotForm (V:=Fin d)) (GQ B')×
      GramVectors (dotForm (V:=Fin d)) (GH B')
    let D:=Σ B':B,F B'
    let enc:A→D:=fun x=>⟨BO x,⟨⟨Q x,hQ x⟩,⟨H x,hH x⟩⟩⟩
    have hD : Nat.card D≤2^(balancedGramExp d a) := by
      have hGa : ∀ B':B,Nat.card (F B')≤2^(2*a+2*((d+a+1)^2/6)) := by
        intro B'
        have h1:=gramVectors_count (dotForm (V:=Fin d)) dot_nondegenerate (GQ B')
        have h2:=gramVectors_count (dotForm (V:=Fin d)) dot_nondegenerate (GH B')
        have h1':Nat.card (GramVectors (dotForm (V:=Fin d)) (GQ B'))≤2^(a+(d+a+1)^2/6):=by simpa using h1
        have h2':Nat.card (GramVectors (dotForm (V:=Fin d)) (GH B'))≤2^(a+(d+a+1)^2/6):=by simpa using h2
        change Nat.card (GramVectors _ (GQ B')×GramVectors _ (GH B'))≤_
        rw [Nat.card_prod]
        have hh:=Nat.mul_le_mul h1' h2'
        rw [←pow_add] at hh
        convert hh using 2
        omega
      have hsum:=card_sigma_upper (B:=F) _ hGa
      have hb:Nat.card B≤2^(2*a*(d/100)):=lowRank_bilin_count (E:=U) (d/100)
      have hh:Nat.card D≤2^(2*a*(d/100))*2^(2*a+2*((d+a+1)^2/6)):=
        hsum.trans (Nat.mul_le_mul_right _ hb)
      rw [←pow_add] at hh
      simpa [balancedGramExp,Nat.add_assoc] using hh
    have hfib : ∀ z:D,Nat.card {x:A // enc x=z}≤2^(frameFiberExp d a) := by
      intro z
      let qdata:D→Fin a→Vec (Fin d):=fun p=>p.2.1.val
      let hdata:D→Fin a→Vec (Fin d):=fun p=>p.2.2.val
      let w:Fin a→Vec (Site d):=fun l v=>
        if v.1=j then qdata z l v.2 else if v.1=k then hdata z l v.2 else 0
      have hw (x:{x:A // enc x=z}) : ∀ l,x.val.val.val.symm (u l)=w l := by
        intro l
        funext v
        have hq:Q x.val=qdata z:=congrArg qdata x.property
        have hh:H x.val=hdata z:=congrArg hdata x.property
        have htypes:v.1=i ∨ v.1=j ∨ v.1=k:=by omega
        rcases htypes with hvi|hvj|hvk
        · have hz:=congrFun (hmask x.val l) v
          have hzero:x.val.val.val.symm (u l) v=0:=by simpa [blockMask_apply,hvi] using hz
          simp [w,hvi,hij,hik,hzero]
        · rw [show v=(j,v.2) by exact Prod.ext hvj rfl]
          change Q x.val l v.2=w l (j,v.2)
          simp [w,hq]
        · rw [show v=(k,v.2) by exact Prod.ext hvk rfl]
          change H x.val l v.2=w l (k,v.2)
          simp [w,hh,Ne.symm hjk]
      let g:{x:A // enc x=z}→{O:DotIso (Site d) // imageBlock O i=C ∧ ∀ l,O.val.symm (u l)=w l}:=
        fun x=>⟨x.val.val,x.val.property.2,hw x⟩
      have hi : Function.Injective g:=by
        intro x y he
        have hv:x.val.val=y.val.val:=congrArg (fun p:{O:DotIso (Site d) //
          imageBlock O i=C ∧ ∀ l,O.val.symm (u l)=w l}=>p.val) he
        exact Subtype.ext (Subtype.ext hv)
      exact (Nat.card_le_card_of_injective g hi).trans (hF i C a u w hu horth ha)
    have hsum:=card_fiber_le enc (2^(frameFiberExp d a)) hfib
    have hcard:=hsum.trans (Nat.mul_le_mul_right _ hD)
    rw [←pow_add] at hcard
    exact hcard.trans (Nat.pow_le_pow_right (by decide) (balanced_exp_scalar d a hd hal hau ha))
  · have hz:Nat.card A=0:=Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hA))
    change Nat.card A≤_
    simp [hz]

theorem balanced_event_count (hd:100≤d) (m:Setting (Site d)) (i j:Fin 3)
    (hF:FrameFiberBound d) :
    Nat.card {O:DotIso (Site d) // BalancedEvent O m i j}≤2^(balancedExp d) := by
  classical
  let A:Type _ := {O:DotIso (Site d) // BalancedEvent O m i j}
  let f:A→DimSpace (Vec (Site d)) d:=fun O=>⟨imageBlock O.val i,imageBlock_finrank O.val i⟩
  have hfib : ∀ C:DimSpace (Vec (Site d)) d,Nat.card {O:A // f O=C}≤2^(241*d*d/100+5*d) := by
    intro C
    let g:{O:A // f O=C}→{O:DotIso (Site d) // BalancedEvent O m i j ∧ imageBlock O i=C.val}:=
      fun O=>⟨O.val.val,O.val.property,congrArg Subtype.val O.property⟩
    have hi:Function.Injective g:=by
      intro O O' he
      have hh:O.val.val=O'.val.val:=congrArg (fun p:{O:DotIso (Site d) //
        BalancedEvent O m i j ∧ imageBlock O i=C.val}=>p.val) he
      exact Subtype.ext (Subtype.ext hh)
    exact (Nat.card_le_card_of_injective g hi).trans (balanced_fixed_block_count hd m i j C.val hF)
  have hcard:=card_fiber_le f (2^(241*d*d/100+5*d)) hfib
  have hC:=dimSpace_upper (E:=Vec (Site d)) d (by rw [ambient_rank];omega)
  rw [ambient_rank] at hC
  have hC':Nat.card (DimSpace (Vec (Site d)) d)≤2^(2*d*d+d) := by
    convert hC using 2
    have hh:3*d-d=2*d:=by omega
    rw [hh]
    ring
  have hh:=hcard.trans (Nat.mul_le_mul_right _ hC')
  rw [←pow_add] at hh
  have hExp:(2*d*d+d)+(241*d*d/100+5*d)=balancedExp d := by
    unfold balancedExp
    have h1:441*d*d=241*d*d+100*(2*d*d):=by ring
    rw [h1,Nat.add_mul_div_left _ _ (by decide:0<100)]
    omega
  rwa [hExp] at hh

#print axioms balanced_event_count
end
end QuantumCover
