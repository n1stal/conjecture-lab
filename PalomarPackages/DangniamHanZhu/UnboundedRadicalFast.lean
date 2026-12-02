module
public import UnboundedFixedCount
public import UnboundedExistence

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem radical_fixedblock_margin (d e l a:ℕ)
    (he:1≤e) (hed:100*e≤d) (ha:a≤d+e) (hla:l≤a)
    (hl2:2*l≤d) (hel:3*e≤l) (hls:100*d*e≤l*l) :
    l*(a-l)+l+(2*(l+gramExp d l)+(gramExp (2*d-(l-3*e)) a-gramExp (2*d-(l-3*e)) l)+frameFiberExp d a)
    ≤ radicalExp d e-(2*d*d+d) := by
  have hscalar:=radical_exponent_bound d e l a he hed ha hla hl2 hel hls
  apply Nat.le_sub_of_add_le
  omega

theorem dimspace_independent_prefix {E:Type*} [AddCommGroup E] [Module K E]
    [Module.Finite K E] (l:ℕ) (D:DimSpace E l) :
    ∃ v:Fin l→E, LinearIndependent K v ∧ ∀t,v t∈D.val := by
  have h:l≤Module.finrank K D.val:=le_of_eq D.property.symm
  obtain ⟨b,hb⟩:=exists_linearIndependent_of_le_finrank (R:=K) (M:=D.val) h
  refine ⟨fun t=>(b t).val,?_,fun t=>(b t).property⟩
  exact hb.map' D.val.subtype D.val.ker_subtype

theorem radical_fixed_block_count (e l:ℕ) (he:1≤e) (hed:100*e≤d) (hl2:2*l≤d)
    (hel:3*e≤l) (hls:100*d*e≤l*l)
    (m:Setting (Site d)) (i j:Fin 3) (C:Submodule K (Vec (Site d))) :
    Nat.card {O:DotIso (Site d) // RadicalBad O e l m i j ∧ imageBlock O i=C}≤
      2^(radicalExp d e-(2*d*d+d)) := by
  classical
  let A:Type _:={O:DotIso (Site d) // RadicalBad O e l m i j ∧ imageBlock O i=C}
  by_cases hA:Nonempty A
  · let O₀:=Classical.choice hA
    let T:=changed m i
    let S:=typeClass m j
    let U:=fixedSpace C T
    let a:=Module.finrank K U
    have hU (x:A):U=compSpace x.val i T:=by simp [U,fixedSpace,compSpace,x.property.2]
    have hdim:=compSpace_dim O₀.val i T
    rw [←hU O₀] at hdim
    change a=T.card-projRank O₀.val i T at hdim
    have hij:i≠j:=O₀.property.1.1
    have ht:T.card≤2*d:=O₀.property.1.2.1
    have hs:SlackGood O₀.val e:=O₀.property.1.2.2.1
    have hproj:=hs i T
    have har:a≤d+e:=by
      clear hU
      omega
    have ha:a≤2*d:=by omega
    have hthird : ∀ i j:Fin 3,i≠j→∃ k:Fin 3,i≠k∧j≠k := by decide
    obtain ⟨k,hik,hjk⟩:=hthird i j hij
    have hker (x:A):l≤Module.finrank K (LinearMap.ker (fixedCompression x.val j S U)):=by
      rw [hU x]
      exact x.property.1.2.2.2
    have hl:l≤a:=(hker O₀).trans (Submodule.finrank_le _)
    have hchoose (x:A):∃ D:Submodule K U,D≤ LinearMap.ker (fixedCompression x.val j S U) ∧ Module.finrank K D=l :=
      exists_dim_subspace _ l (hker x)
    let f:A→DimSpace U l:=fun x=>⟨Classical.choose (hchoose x),(Classical.choose_spec (hchoose x)).2⟩
    have hfib:∀ D:DimSpace U l,Nat.card {x:A //f x=D}≤
        2^(2*(l+gramExp d l)+(gramExp (2*d-(l-3*e)) a-gramExp (2*d-(l-3*e)) l)+frameFiberExp d a):=by
      intro D
      obtain ⟨v,hv,hvD⟩:=dimspace_independent_prefix l D
      obtain ⟨u,hu,hprefix⟩:=extend_prefix hl (le_refl a) hv
      let g:{x:A //f x=D}→RadFrame i j C T S u hl e:=fun x=>⟨x.val.val,x.val.property.2,x.val.property.1.2.2.1,by
        intro t z
        rw [hprefix]
        have hD:D.val≤ LinearMap.ker (fixedCompression x.val.val j S U):=by
          have hval : Classical.choose (hchoose x.val) = D.val := congrArg (fun z:DimSpace U l=>z.val) x.property
          exact hval ▸ (Classical.choose_spec (hchoose x.val)).1
        have hzero:fixedCompression x.val.val j S U (v t)=0 := by
          have hm:v t∈LinearMap.ker (fixedCompression x.val.val j S U):=hD (hvD t)
          rw [LinearMap.mem_ker] at hm
          exact hm
        exact DFunLike.congr_fun hzero z⟩
      have hi:Function.Injective g:=by
        intro x y h
        exact Subtype.ext (Subtype.ext (congrArg (fun y:RadFrame i j C T S u hl e=>y.val) h))
      exact (Nat.card_le_card_of_injective g hi).trans (fixedFrameCount i j k hij hik hjk C T S u hu hl e ht ha hl2 hel)
    have hh:=card_fiber_le f _ hfib
    have hD:=dimSpace_upper (E:=U) l hl
    have hmul:=hh.trans (Nat.mul_le_mul_right _ hD)
    rw [←pow_add] at hmul
    exact hmul.trans (Nat.pow_le_pow_right (by decide) (radical_fixedblock_margin d e l a he hed har hl hl2 hel hls))
  · change Nat.card A≤_
    rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hA))]
    exact Nat.zero_le _

theorem radical_event_count (e l:ℕ) (he:1≤e) (hed:100*e≤d) (hl2:2*l≤d)
    (hel:3*e≤l) (hls:100*d*e≤l*l)
    (m:Setting (Site d)) (i j:Fin 3) :
    Nat.card {O:DotIso (Site d) // RadicalBad O e l m i j}≤2^(radicalExp d e) := by
  let A:Type _:={O:DotIso (Site d) // RadicalBad O e l m i j}
  let f:A→DimSpace (Vec (Site d)) d:=fun x=>⟨imageBlock x.val i,imageBlock_finrank x.val i⟩
  have hfib:∀ C:DimSpace (Vec (Site d)) d,Nat.card {x:A // f x=C}≤2^(radicalExp d e-(2*d*d+d)):=by
    intro C
    let g:{x:A // f x=C}→{O:DotIso (Site d) // RadicalBad O e l m i j ∧ imageBlock O i=C.val}:=
      fun x=>⟨x.val.val,x.val.property,congrArg (fun c:DimSpace (Vec (Site d)) d=>c.val) x.property⟩
    have hi:Function.Injective g:=fun x y h=>Subtype.ext (Subtype.ext (congrArg (fun z:{O:DotIso (Site d) // RadicalBad O e l m i j ∧ imageBlock O i=C.val}=>z.val) h))
    exact (Nat.card_le_card_of_injective g hi).trans (radical_fixed_block_count e l he hed hl2 hel hls m i j C.val)
  have hh:=card_fiber_le f _ hfib
  have hD:=dimSpace_upper (E:=Vec (Site d)) d (by rw [ambient_rank];omega)
  rw [ambient_rank,show 3*d-d=2*d by omega] at hD
  by_cases hA:Nonempty A
  · have hbase:2*d*d+d≤radicalExp d e:=by
      have hh:=radical_exponent_bound d e l l he hed (by omega) le_rfl hl2 hel hls
      omega
    have hmul:=hh.trans (Nat.mul_le_mul_right _ hD)
    rw [←pow_add] at hmul
    have hbaseEq:d*(2*d)+d=2*d*d+d:=by ring
    rw [hbaseEq,show 2*d*d+d+(radicalExp d e-(2*d*d+d))=radicalExp d e by omega] at hmul
    exact hmul
  · change Nat.card A≤_
    rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hA))]
    exact Nat.zero_le _
end
end QuantumCover
