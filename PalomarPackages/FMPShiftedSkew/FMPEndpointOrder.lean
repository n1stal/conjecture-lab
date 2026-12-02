module
public import FMPFamilies
public import Mathlib.Order.Preorder.Finite
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
variable {n:ℕ}

/-- If one lattice path is weakly to the right at the first common diagonal
level and strictly to the left at the last, there is a shared vertex. -/
theorem discrete_crossing (f g:ℕ→ℕ) (a b:ℕ) (hab:a≤b)
    (hf:Monotone f) (hg:∀t,g (t+1)≤g t+1) (hstart:g a≤f a) (hend:f b<g b):
    ∃t,a≤t∧t≤b∧f t=g t := by
  induction b with
  | zero => have ha:a=0:=by omega
            rw [ha] at hstart
            omega
  | succ b ih =>
    have hab':a≤b:=by
      by_contra hn
      have he:a=b+1:=by omega
      rw [he] at hstart
      omega
    by_cases h:f b<g b
    · obtain ⟨t,ht,ht',he⟩:=ih hab' h
      exact ⟨t,ht,by omega,he⟩
    · have hf':f b≤f (b+1):=hf (by omega)
      have hg':=hg b
      exact ⟨b,hab',by omega,by omega⟩

/-- Ordered source/sink endpoints force the identity matching for disjoint
north-east path families. Strictly decreasing sink x-coordinates and
strictly increasing y-coordinates suffice; source x may repeat. -/
theorem inversion_collision {src snk:Fin n→Point} (p:WrappedFamily src snk)
    (hsx:Antitone (fun i=>(src i).1)) (hsy:StrictMono (fun i=>(src i).2))
    (htx:StrictAnti (fun i=>(snk i).1)) (hty:StrictMono (fun i=>(snk i).2))
    (i j:Fin n) (hij:i<j) (hinv:p.1 j<p.1 i):HasCollision p := by
  let P:=src i
  let U:=src j
  let Q:=snk (p.1 i)
  let V:=snk (p.1 j)
  let H:=p.2 i
  let K:=p.2 j
  have hPUx:U.1≤P.1:=hsx hij.le
  have hPUy:P.2<U.2:=hsy hij
  have hQVx:Q.1<V.1:=htx hinv
  have hQVy:V.2<Q.2:=hty hinv
  have hPQx:P.1≤Q.1:=H.property.2.2.1
  have hPQy:P.2≤Q.2:=H.property.2.2.2
  have hUVx:U.1≤V.1:=K.property.2.2.1
  have hUVy:U.2≤V.2:=K.property.2.2.2
  let a:=max (level P) (level U)
  let b:=min (level Q) (level V)
  have ha1:level P≤a:=le_max_left _ _
  have ha2:level U≤a:=le_max_right _ _
  have hb1:b≤level Q:=min_le_left _ _
  have hb2:b≤level V:=min_le_right _ _
  have hab:a≤b:=by
    apply max_le
    · apply le_min <;> unfold level <;> omega
    · apply le_min <;> unfold level <;> omega
  have hs:within P Q a:=⟨ha1,hab.trans hb1⟩
  have hs':within U V a:=⟨ha2,hab.trans hb2⟩
  have he:within P Q b:=⟨ha1.trans hab,hb1⟩
  have he':within U V b:=⟨ha2.trans hab,hb2⟩
  have hstart:pathX U K.val a≤pathX P H.val a:=by
    by_cases hh:level P≤level U
    · have ha:a=level U:=max_eq_right hh
      have hK:=pathX_start U V K
      have hH:=(pathX_bounds P Q H a hs).1
      rw [ha] at hH
      rw [ha,hK]
      exact hPUx.trans hH
    · have ha:a=level P:=max_eq_left (by omega)
      have hH:=pathX_start P Q H
      have hK:=pathY_bounds U V K a hs'
      have hKle:=pathX_le_level U V K a hs'
      unfold pathY at hK
      rw [ha,hH]
      rw [ha] at hK hKle
      have heq:level P=P.1+P.2:=rfl
      omega
  have hend:pathX P H.val b<pathX U K.val b:=by
    by_cases hh:level Q≤level V
    · have hb:b=level Q:=min_eq_left hh
      have hH:=pathX_end P Q H
      have hK:=pathY_bounds U V K b he'
      have hKle:=pathX_le_level U V K b he'
      unfold pathY at hK
      rw [hb,hH]
      rw [hb] at hK hKle
      have heq:level Q=Q.1+Q.2:=rfl
      omega
    · have hb:b=level V:=min_eq_right (by omega)
      have hK:=pathX_end U V K
      have hH:=(pathX_bounds P Q H b he).2
      rw [hb] at hH
      rw [hb,hK]
      exact lt_of_le_of_lt hH hQVx
  obtain ⟨t,ht,ht',hx⟩:=discrete_crossing (pathX P H.val) (pathX U K.val) a b hab
    (pathX_mono _ _) (pathX_step_le _ _) hstart hend
  exact ⟨t,i,j,hij,⟨ha1.trans ht,ht'.trans hb1⟩,⟨ha2.trans ht,ht'.trans hb2⟩,hx⟩

theorem noncollision_identity {src snk:Fin n→Point} (p:WrappedFamily src snk)
    (hsx:Antitone (fun i=>(src i).1)) (hsy:StrictMono (fun i=>(src i).2))
    (htx:StrictAnti (fun i=>(snk i).1)) (hty:StrictMono (fun i=>(snk i).2))
    (h:¬HasCollision p):p.1=Equiv.refl _ := by
  have hm:StrictMono p.1:=by
    intro i j hij
    rcases lt_trichotomy (p.1 i) (p.1 j) with hlt|heq|hgt
    · exact hlt
    · exact False.elim ((ne_of_lt hij) (p.1.injective heq))
    · exact False.elim (h (inversion_collision p hsx hsy htx hty i j hij hgt))
  apply Equiv.ext
  intro i
  exact hm.apply_eq
end
end FMPShifted
