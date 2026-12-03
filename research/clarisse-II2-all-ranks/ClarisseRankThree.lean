module
public import ClarissePerturb

@[expose] public section
open Finset Matrix Set
open scoped BigOperators
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
variable {I:Type*}[Fintype I][DecidableEq I]

def rankThreeSet (I:Type*)[Fintype I]:Set (Matrix I I ℝ):=
  {G|∃v:I→Fin 3→ℝ,(∀i,realGram v i i=1)∧G=realGram v}

theorem gram_embed {p q:ℕ}(e:Fin p↪Fin q)(v:I→Fin p→ℝ):
    realGram (fun i=>Function.extend e (v i) 0)=realGram v:=by
  classical
  ext i j
  change (∑k:Fin q,Function.extend e (v i) 0 k*Function.extend e (v j) 0 k)=∑k:Fin p,v i k*v j k
  calc
    _=∑k∈univ.map e,Function.extend e (v i) 0 k*Function.extend e (v j) 0 k:=by
      symm
      apply sum_subset (subset_univ _)
      intro k _ hk
      have hh:¬∃l,e l=k:=by
        intro hh
        obtain ⟨l,he⟩:=hh
        exact hk (mem_map.mpr ⟨l,mem_univ _,he⟩)
      simp [Function.extend_apply' _ _ _ hh]
    _=_:=by rw [sum_map];simp [e.injective.extend_apply]

theorem small_gram_mem {p:ℕ}(hp:p≤3)(v:I→Fin p→ℝ)(hu:∀i,realGram v i i=1):
    realGram v∈convexHull ℝ (rankThreeSet I):=by
  let e:Fin p↪Fin 3:=⟨Fin.castLE hp,Fin.castLE_injective hp⟩
  let z:I→Fin 3→ℝ:=fun i=>Function.extend e (v i) 0
  have eq:realGram z=realGram v:=gram_embed e v
  apply subset_convexHull ℝ _
  exact ⟨z,fun i=>by rw [eq,hu],eq.symm⟩
theorem gram_drop {p:ℕ}(v:I→Fin (p+1)→ℝ)(k:Fin (p+1))(hz:∀i,v i k=0):
    realGram (fun i j=>v i (k.succAbove j))=realGram v:=by
  ext i j
  change (∑l:Fin p,v i (k.succAbove l)*v j (k.succAbove l))=∑l:Fin (p+1),v i l*v j l
  rw [Fin.sum_univ_succAbove _ k,hz i,zero_mul,zero_add]

def scaledFamily {p:ℕ}(v:I→Fin p→ℝ)(l:Fin p→ℝ)(s:ℝ):I→Fin p→ℝ:=
  fun i k=>Real.sqrt (1+s*l k)*v i k
theorem gram_scaled {p:ℕ}(v:I→Fin p→ℝ)(l:Fin p→ℝ)(s:ℝ)
    (hp:∀k,0≤1+s*l k)(i j:I):
    realGram (scaledFamily v l s) i j=realGram v i j+s*(∑k,l k*v i k*v j k):=by
  change (∑k,(Real.sqrt (1+s*l k)*v i k)*(Real.sqrt (1+s*l k)*v j k))=
    (∑k,v i k*v j k)+s*(∑k,l k*v i k*v j k)
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have hsq:=Real.sq_sqrt (hp k)
  calc
    _=(Real.sqrt (1+s*l k))^2*v i k*v j k:=by ring
    _=_:=by rw [hsq];ring

theorem scaled_unit {p:ℕ}(v:I→Fin p→ℝ)(l:Fin p→ℝ)(s:ℝ)
    (hp:∀k,0≤1+s*l k)(hu:∀i,realGram v i i=1)
    (hz:∀i,∑k,l k*(v i k)^2=0):
    ∀i,realGram (scaledFamily v l s) i i=1:=by
  intro i
  rw [gram_scaled v l s hp,hu]
  have e:(∑k,l k*v i k*v i k)=∑k,l k*(v i k)^2:=by
    apply sum_congr rfl;intro k _;ring
  rw [e,hz,mul_zero,add_zero]

theorem coord_zero_nonneg {p:ℕ}(v:I→Fin p→ℝ)(l:Fin p→ℝ)(hl:∀k,0≤l k)
    (hz:∀i,∑k,l k*(v i k)^2=0){k:Fin p}(hk:0<l k):∀i,v i k=0:=by
  intro i
  have h:l k*(v i k)^2≤∑r,l r*(v i r)^2:=
    single_le_sum (fun r _=>mul_nonneg (hl r) (sq_nonneg _)) (mem_univ k)
  rw [hz] at h
  by_contra hn
  exact (not_lt_of_ge h) (mul_pos hk (sq_pos_of_ne_zero hn))

/-- Every real correlation Gram matrix on at most nine vertices is a
finite convex combination of Gram matrices of unit vectors in R³.
All singular and non-spanning cases are included. -/
theorem gram_mem_rankThree (p:ℕ)(hI:Fintype.card I≤9)
    (v:I→Fin p→ℝ)(hu:∀i,realGram v i i=1):
    realGram v∈convexHull ℝ (rankThreeSet I):=by
  induction p with
  | zero=>exact small_gram_mem (by omega) v hu
  | succ p ih =>
    by_cases hsmall:p+1≤3
    · exact small_gram_mem hsmall v hu
    have hp:4≤p+1:=by omega
    obtain ⟨T,hT,hT0,ht⟩:=symmetric_perturb hp hI (Matrix.of v)
    obtain ⟨w,l,hl,hw,hz⟩:=rotate_perturb v T hT hT0 ht
    have hwu:∀i,realGram w i i=1:=by intro i;rw [hw,hu]
    rw [←hw]
    have nonemptyP:(univ:Finset (Fin (p+1))).Nonempty:=univ_nonempty
    by_cases hpos:∃k,0<l k
    · by_cases hneg:∃k,l k<0
      · obtain ⟨ip,_,hm⟩:=exists_max_image univ l nonemptyP
        obtain ⟨in_,_,hn⟩:=exists_min_image univ l nonemptyP
        obtain ⟨kp,hkp⟩:=hpos
        obtain ⟨kn,hkn⟩:=hneg
        have ipp:0<l ip:=hkp.trans_le (hm kp (mem_univ _))
        have inn:l in_<0:=(hn kn (mem_univ _)).trans_lt hkn
        let s:ℝ:=-(l ip)⁻¹
        let t:ℝ:=-(l in_)⁻¹
        have sn:s<0:=neg_lt_zero.mpr (inv_pos.mpr ipp)
        have tp:0<t:=neg_pos.mpr (inv_lt_zero.mpr inn)
        have ps:∀k,0≤1+s*l k:=by
          intro k
          have hh:l k/l ip≤1:=(div_le_one ipp).2 (hm k (mem_univ _))
          dsimp [s];rw [neg_mul,inv_mul_eq_div]
          linarith
        have pt:∀k,0≤1+t*l k:=by
          intro k
          have hh:l k/l in_≤1:=(div_le_iff_of_neg inn).2 (by simpa using hn k (mem_univ _))
          dsimp [t];rw [neg_mul,inv_mul_eq_div]
          linarith
        let ws:=scaledFamily w l s
        let wt:=scaledFamily w l t
        have wsz:∀i,ws i ip=0:=by
          intro i
          have h:1+s*l ip=0:=by dsimp [s];rw [neg_mul,inv_mul_cancel₀ ipp.ne',add_neg_cancel]
          simp [ws,scaledFamily,h]
        have wtz:∀i,wt i in_=0:=by
          intro i
          have h:1+t*l in_=0:=by dsimp [t];rw [neg_mul,inv_mul_cancel₀ inn.ne,add_neg_cancel]
          simp [wt,scaledFamily,h]
        have eqs:=gram_drop ws ip wsz
        have eqt:=gram_drop wt in_ wtz
        have hus:∀i,realGram (fun i j=>ws i (ip.succAbove j)) i i=1:=by
          intro i
          rw [eqs]
          exact scaled_unit w l s ps hwu hz i
        have hut:∀i,realGram (fun i j=>wt i (in_.succAbove j)) i i=1:=by
          intro i
          rw [eqt]
          exact scaled_unit w l t pt hwu hz i
        have hs:=ih (fun i j=>ws i (ip.succAbove j)) hus
        have ht:=ih (fun i j=>wt i (in_.succAbove j)) hut
        rw [eqs] at hs
        rw [eqt] at ht
        let a:ℝ:=t/(t-s)
        let b:ℝ:=-s/(t-s)
        have den:0<t-s:=by linarith
        have a0:0≤a:=div_nonneg tp.le den.le
        have b0:0≤b:=div_nonneg (by linarith) den.le
        have ab:a+b=1:=by dsimp [a,b];field_simp [ne_of_gt den];ring
        have asbt:a*s+b*t=0:=by dsimp [a,b];field_simp [ne_of_gt den];ring
        have hconv: a •realGram ws+b •realGram wt∈convexHull ℝ (rankThreeSet I):=
          (convex_convexHull ℝ (rankThreeSet I)) hs ht a0 b0 ab
        have he:a •realGram ws+b •realGram wt=realGram w:=by
          ext i j
          change a*realGram ws i j+b*realGram wt i j=realGram w i j
          rw [show realGram ws i j=realGram w i j+s*(∑k,l k*w i k*w j k) from gram_scaled w l s ps i j,
            show realGram wt i j=realGram w i j+t*(∑k,l k*w i k*w j k) from gram_scaled w l t pt i j]
          linear_combination (realGram w i j)*ab+(∑k,l k*w i k*w j k)*asbt
        rwa [he] at hconv
      · obtain ⟨k,hk⟩:=hpos
        have hl0(j:Fin (p+1)):0≤l j:=le_of_not_gt (fun hj=>hneg ⟨j,hj⟩)
        have hzero:=coord_zero_nonneg w l hl0 hz hk
        have e:=gram_drop w k hzero
        rw [←e]
        apply ih
        intro i
        rw [e,hwu]
    · have hl0(j:Fin (p+1)):l j≤0:=le_of_not_gt (fun hj=>hpos ⟨j,hj⟩)
      have hneg:∃k,l k<0:=by
        by_contra h
        apply hl
        funext k
        exact le_antisymm (hl0 k) (le_of_not_gt (fun hk=>h ⟨k,hk⟩))
      obtain ⟨k,hk⟩:=hneg
      let l':Fin (p+1)→ℝ:=fun j=>-l j
      have lp(j:Fin (p+1)):0≤l' j:=neg_nonneg.mpr (hl0 j)
      have lz(i:I):∑j,l' j*(w i j)^2=0:=by
        simp only [l',neg_mul,sum_neg_distrib,hz,neg_zero]
      have hzero:=coord_zero_nonneg w l' lp lz (show 0<l' k from neg_pos.mpr hk)
      have e:=gram_drop w k hzero
      rw [←e]
      apply ih
      intro i
      rw [e,hwu]

theorem realPSD_rankThree {G:Matrix I I ℝ}(hI:Fintype.card I≤9)(hG:G.PosSemidef)
    (hd:∀i,G i i=1):G∈convexHull ℝ (rankThreeSet I):=by
  obtain ⟨v,hv⟩:=realPSD_gram hG
  rw [hv]
  exact gram_mem_rankThree _ hI v (fun i=>by rw [←hv,hd])

#print axioms realPSD_rankThree
end
end ClarisseK2

