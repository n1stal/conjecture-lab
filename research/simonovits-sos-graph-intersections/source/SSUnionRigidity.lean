module
public import SSUnionRecovery
public import Mathlib.Data.Fin.Rev

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

lemma line_perm_increasing {q : ℕ} (f : Fin ((4*q+6))→Fin ((4*q+6)))
    (hinj:Function.Injective f)
    (hstep:∀ i : Fin ((4*q+6)),∀ hi:i.val+1<(4*q+6),
      (f i).val+1=(f ⟨i.val+1,hi⟩).val ∨ (f ⟨i.val+1,hi⟩).val+1=(f i).val)
    (hfirst:(f 0).val+1=(f 1).val) : ∀ i,(f i).val=i.val := by
  have hrun : ∀ m (hm:m<(4*q+6)),(f ⟨m,hm⟩).val=(f 0).val+m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero => simp
      | succ j =>
        cases j with
        | zero => simpa using hfirst.symm
        | succ k =>
          have hk1:k+1<(4*q+6) := by omega
          have hk:k<(4*q+6) := by omega
          have hprev:=ih (k+1) (by omega) hk1
          have hprev2:=ih k (by omega) hk
          change (f ⟨k+2,hm⟩).val=(f 0).val+(k+2)
          rcases hstep ⟨k+1,hk1⟩ hm with h|h
          · change (f ⟨k+1,hk1⟩).val+1=(f ⟨k+2,hm⟩).val at h
            omega
          · change (f ⟨k+2,hm⟩).val+1=(f ⟨k+1,hk1⟩).val at h
            have he : f ⟨k+2,hm⟩=f ⟨k,hk⟩ := Fin.ext (by omega)
            have hf:=congrArg Fin.val (hinj he)
            change k+2=k at hf
            omega
  have hl : (4*q+6)-1<(4*q+6) := by omega
  have hlast:=hrun ((4*q+6)-1) hl
  have hlast' := (f ⟨(4*q+6)-1,hl⟩).isLt
  have hzero:(f 0).val=0 := by omega
  intro i
  have h:=hrun i.val i.isLt
  change (f i).val=(f 0).val+i.val at h
  omega

/-- An injective map of a whole finite path into itself preserving its
adjacent-pair relation is identity or reversal. -/
lemma line_perm {q : ℕ} (f : Fin ((4*q+6))→Fin ((4*q+6)))
    (hinj:Function.Injective f)
    (hstep:∀ i : Fin ((4*q+6)),∀ hi:i.val+1<(4*q+6),
      (f i).val+1=(f ⟨i.val+1,hi⟩).val ∨ (f ⟨i.val+1,hi⟩).val+1=(f i).val) :
    (∀ i,f i=i) ∨ (∀ i,(f i).val=(4*q+6)-1-i.val) := by
  have h01:(f 0).val+1=(f 1).val ∨ (f 1).val+1=(f 0).val := hstep 0 (by change 0+1<4*q+6;omega)
  rcases h01 with h|h
  · exact Or.inl (fun i=>Fin.ext (line_perm_increasing f hinj hstep h i))
  · let g : Fin ((4*q+6))→Fin ((4*q+6)) := fun i=>(f i).rev
    have hginj : Function.Injective g := by
      intro a b he
      apply hinj
      exact Fin.rev_inj.mp he
    have hgstep (i : Fin ((4*q+6))) (hi:i.val+1<(4*q+6)) :
        (g i).val+1=(g ⟨i.val+1,hi⟩).val ∨ (g ⟨i.val+1,hi⟩).val+1=(g i).val := by
      have ha:=(f i).isLt
      have hb:=(f ⟨i.val+1,hi⟩).isLt
      rcases hstep i hi with he|he <;> simp only [g,Fin.val_rev] <;> omega
    have hgfirst:(g 0).val+1=(g 1).val := by
      have h0:=(f 0).isLt
      have h1:=(f 1).isLt
      simp only [g,Fin.val_rev];omega
    have hg:=line_perm_increasing g hginj hgstep hgfirst
    right
    intro i
    have hi:=i.isLt
    have hf:=(f i).isLt
    have he:=hg i
    simp only [g,Fin.val_rev] at he
    omega

/-- Two copies of the same-scale native gadget in a degree-three row
with the same core vertices have **the same labelled slots**. The
asymmetric port attachment forbids reversal of the clique path. -/
theorem common_core_labels {q n : ℕ} {G : Graph n} {e d : Node q ↪ Vtx n}
    {T U : Finset (Slot q)} (he : ContainsCopy G e T) (hd : ContainsCopy G d U)
    (hdeg : ∀v,deg G v≤3) (hcore : coreImage e=coreImage d) :
    ∀ p : Port q,e (Sum.inr p)=d (Sum.inr p) := by
  classical
  have hmc : ∀ c : Core q,∃ c' : Core q,d (Sum.inl c')=e (Sum.inl c) := by
    intro c
    apply mem_coreImage.mp
    rw [←hcore]
    exact mem_coreImage.mpr ⟨c,rfl⟩
  choose mc hmc using hmc
  have hci : Function.Injective mc := by
    intro a b h
    apply Sum.inl.inj
    apply e.injective
    rw [←hmc a,←hmc b,h]
  have mapRel {a b : Core q} (h : NativeRel T (Sum.inl a) (Sum.inl b)) :
      NativeRel U (Sum.inl (mc a)) (Sum.inl (mc b)) := by
    apply (actual_core_adj_iff hd hdeg (mc a) _).mp
    rw [hmc a,hmc b]
    exact he _ _ h
  let f (i : Fin ((4*q+6))) := (mc (i,0)).1
  have hcl (i : Fin ((4*q+6))) (j : Fin 3) : (mc (i,j)).1=f i := by
    have h01 : NativeRel T (Sum.inl (i,0)) (Sum.inl (i,1)) := Or.inl ⟨rfl,by change (0:Fin 3)≠1;decide⟩
    have h12 : NativeRel T (Sum.inl (i,1)) (Sum.inl (i,2)) := Or.inl ⟨rfl,by change (1:Fin 3)≠2;decide⟩
    have h20 : NativeRel T (Sum.inl (i,2)) (Sum.inl (i,0)) := Or.inl ⟨rfl,by change (2:Fin 3)≠0;decide⟩
    obtain ⟨h₁,h₂⟩:=native_core_triangle (mapRel h01) (mapRel h12) (mapRel h20)
    fin_cases j
    · rfl
    · exact h₁.symm
    · exact h₂.symm.trans h₁.symm
  have hfi : Function.Injective f := by
    intro i j hij
    let z : Fin 3→Fin 3:=fun k=>(mc (j,k)).2
    have hzi : Function.Injective z := by
      intro a b hh
      have hfirst : (mc (j,a)).1=(mc (j,b)).1 := (hcl j a).trans (hcl j b).symm
      have heq:=hci (Prod.ext hfirst hh)
      exact congrArg Prod.snd heq
    obtain ⟨k,hk⟩:=Finite.surjective_of_injective hzi (mc (i,0)).2
    have hfirst : (mc (i,0)).1=(mc (j,k)).1 := (hcl i 0).trans (hij.trans (hcl j k).symm)
    exact congrArg Prod.fst (hci (Prod.ext hfirst hk.symm))
  have hfstep (i : Fin ((4*q+6))) (hi:i.val+1<(4*q+6)) :
      (f i).val+1=(f ⟨i.val+1,hi⟩).val ∨ (f ⟨i.val+1,hi⟩).val+1=(f i).val := by
    let j : Fin ((4*q+6)):=⟨i.val+1,hi⟩
    have hin : i≠j := by intro heq;have h:=congrArg Fin.val heq;dsimp [j] at h;omega
    have hne : f i≠f j := fun hh=>hin (hfi hh)
    have hfirst : (mc (i,0)).1≠(mc (j,1)).1 := by rwa [hcl i 0,hcl j 1]
    have hrel:=mapRel (native_rel_between_cliques T i hi)
    have hh:=native_rel_core_edge hfirst hrel
    rwa [hcl i 0,hcl j 1] at hh
  have hport:=common_core_ports he hd hdeg hcore
  have hmp : ∀ p : Port q,∃ p' : Port q,d (Sum.inr p')=e (Sum.inr p) := by
    intro p
    apply mem_portImage.mp
    rw [←hport]
    exact mem_portImage.mpr ⟨p,rfl⟩
  choose mp hmp using hmp
  have hattach (p : Port q) (c : Core q) (hc:external c=Sum.inr p) :
      mc c=leftCore (mp p) ∨ mc c=rightCore (mp p) := by
    apply external_port.mp
    change NativeRel U (Sum.inl (mc c)) (Sum.inr (mp p))
    apply (actual_core_adj_iff hd hdeg (mc c) _).mp
    rw [hmc c,hmp p]
    exact he _ _ hc
  have hpair (p : Port q) :
      ((leftCore (mp p)).1=f (leftCore p).1 ∧ (rightCore (mp p)).1=f (rightCore p).1) ∨
      ((rightCore (mp p)).1=f (leftCore p).1 ∧ (leftCore (mp p)).1=f (rightCore p).1) := by
    have hleft := hattach p (leftCore p) (external_port.mpr (Or.inl rfl))
    have hright := hattach p (rightCore p) (external_port.mpr (Or.inr rfl))
    have hne : mc (leftCore p)≠mc (rightCore p) :=
      fun hh=>left_right_index_ne p (congrArg Prod.fst (hci hh))
    have hl : (mc (leftCore p)).1=f (leftCore p).1 := hcl (leftCore p).1 (leftCore p).2
    have hr : (mc (rightCore p)).1=f (rightCore p).1 := hcl (rightCore p).1 (rightCore p).2
    rcases hleft with hL|hL <;> rcases hright with hR|hR
    · exact (hne (hL.trans hR.symm)).elim
    · exact Or.inl ⟨by rwa [hL] at hl,by rwa [hR] at hr⟩
    · exact Or.inr ⟨by rwa [hL] at hl,by rwa [hR] at hr⟩
    · exact (hne (hL.trans hR.symm)).elim
  rcases line_perm f hfi hfstep with hident|hrev
  · intro p
    have hp:=hpair p
    simp only [hident] at hp
    have hpeq : mp p=p := port_index_injective (p:=mp p) (r:=p) (by
      rcases hp with hh|hh
      · exact Or.inl hh
      · exact Or.inr ⟨hh.2,hh.1⟩)
    rw [←hmp p,hpeq]
  · let p : Port q:=1
    have hL : (leftCore p).1.val=0 := by simp [p,leftCore]
    have hR : (rightCore p).1.val=1 := by simp [p,rightCore]
    have revL:=hrev (leftCore p).1
    have revR:=hrev (rightCore p).1
    have pp:=hpair p
    exfalso
    apply no_reversed_end_port (mp p)
    rcases pp with ⟨hl,hr⟩|⟨hl,hr⟩
    · left
      have hl':=congrArg Fin.val hl;have hr':=congrArg Fin.val hr
      omega
    · right
      have hl':=congrArg Fin.val hl;have hr':=congrArg Fin.val hr
      omega

end UnionCounterexample
end SSGraphIntersections
