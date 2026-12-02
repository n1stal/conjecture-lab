module
public import Flag

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Two positive descending flags in any original fan cones representing
the same geometric point coincide including every coefficient. -/
theorem GeneralFan.flag_unique (F:GeneralFan D) {s z:Finset (LV D)}
    (hs:s∈F.cones) (hz:z∈F.cones) {x:RV D}
    {l m:List (Finset (LV D)×ℝ)} {x':RV D}
    (h:FlagRep s x l) (g:FlagRep z x' m) (heq:x=x') : l=m := by
  classical
  obtain ⟨ls,hls⟩ := F.pointed s hs
  obtain ⟨lz,hlz⟩ := F.pointed z hz
  induction h generalizing m x' with
  | nil =>
    cases g with
    | nil => rfl
    | @cons f t y l hf hn ht hrest hnest =>
      have hact := FlagRep.active_cons (FlagRep.cons hf hn ht hrest hnest)
      have hz0 := FlagRep.active_nil lz hlz
      rw [←hact,←heq] at hn
      rw [hz0] at hn
      exact (Finset.not_nonempty_empty hn).elim
  | @cons f a y l hf hfn ha hrest hnest ih =>
    cases g with
    | nil =>
      have hact := FlagRep.active_cons (FlagRep.cons hf hfn ha hrest hnest)
      have hs0 := FlagRep.active_nil ls hls
      rw [←hact,heq] at hfn
      rw [hs0] at hfn
      exact (Finset.not_nonempty_empty hfn).elim
    | @cons f' b y' m hf' hf'n hb hrest' hnest' =>
      have h1 := FlagRep.cons hf hfn ha hrest hnest
      have h2 := FlagRep.cons hf' hf'n hb hrest' hnest'
      have hsame := F.active_eq hs hz h1.inCone (heq.symm ▸ h2.inCone)
      have hfg : f=f' := (h1.active_cons.symm.trans hsame).trans ((congrArg (active z) heq).trans h2.active_cons)
      subst f'
      have hyf := hrest.inCone_super f (fun p hp=>(hnest p hp).1)
      have hyf' := hrest'.inCone_super f (fun p hp=>(hnest' p hp).1)
      have hbound := hrest.active_bound hfn ls hls hnest
      have hbound' := hrest'.active_bound hf'n lz hlz hnest'
      have hab : a=b := by
        apply le_antisymm
        · by_contra! hba
          have hy' : y'=(a-b) • castVec (bary f)+y := by
            ext i
            have hh := congrFun ‹a • castVec (bary f)+y=b • castVec (bary f)+y'› i
            simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
            nlinarith
          have he := active_of_positive_face hf' (bary_add_pos (sub_pos.mpr hba) hyf)
          rw [←hy'] at he
          rw [he] at hbound'
          exact (ssubset_irrefl _ hbound')
        · by_contra! hab
          have hy : y=(b-a) • castVec (bary f)+y' := by
            ext i
            have hh := congrFun ‹a • castVec (bary f)+y=b • castVec (bary f)+y'› i
            simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
            nlinarith
          have he := active_of_positive_face hf (bary_add_pos (sub_pos.mpr hab) hyf')
          rw [←hy] at he
          rw [he] at hbound
          exact (ssubset_irrefl _ hbound)
      subst b
      have hyy : y=y' := add_left_cancel ‹a • castVec (bary f)+y=a • castVec (bary f)+y'›
      exact congrArg (List.cons (f,a)) (ih hrest' hyy)

#print axioms GeneralFan.flag_unique
end DouaiBarycentric


