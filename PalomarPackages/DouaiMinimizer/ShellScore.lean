module
public import UniqueTipBridge
public import DoubleTipCase
public import TipThreshold
public import StrongTailBound
@[expose] public section
namespace DouaiSharp
open Finset DouaiBarycentric DouaiStellar DouaiVariance

theorem length_two_residue {n:ℕ}(u v:Fin n→ℤ)(h:latticeLength u v=2):
    parityClass u=parityClass v:=by
  funext j
  have e:latticeLength u v∣(u j-v j).natAbs:=gcd_dvd (mem_univ j)
  rw [h] at e
  have E:(2:ℤ)∣u j-v j:=Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr e)
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (v j) (u j) 2).2 E).symm

theorem shell_score {m:ℕ}(hm:2≤m)(P:ReflexiveHV (Fin (m+2)))
    (exp:∀u∈P.normals,exposedAt P.normals u)
    (u:ℕ→Fin (m+2)→ℤ)(b:ℕ→ℝ)
    (hu:∀i≤m+2,u i∈P.normals)
    (hb:∀i≤m+2,0<b i)(ho:∀i<m+2,b (i+1)≤b i)(ht:pref b (m+3)=1)
    (haff:AffineIndependent ℝ (fun i:Fin (m+3)=>realVec (u i)))
    (hbal:∀j,∑i∈range (m+3),b i*(u i j:ℝ)=0)
    (base:∀i<m+1,b i≤term i)(high:cut (m+1)<∑i∈range (m+3),(b i)^2)
    (shell:∀p:↥P.vertices,slackNum (m+1) (primalSlack u Subtype.val p)≤den (m+1))
    (corners:∀i<m+1,∃p:↥P.vertices,IsTip (k:=m+1) u Subtype.val i p)
    (hV:((m+2).factorial:ℝ)*HVolume P.normals (fun _=>1)≤2*(den (m+1):ℝ)^2):
    penalty (range (m+3)) (residue u) b-cut (m+1)≤edgeSurplus P.normals (ridgeMatrix P.normals):=by
  classical
  let k:=m+1
  let X:↥P.vertices→Fin (m+2)→ℤ:=Subtype.val
  let v:Fin k→↥P.vertices:=fun i=>Classical.choose (corners i i.isLt)
  have hv(i:Fin k):IsTip (k:=k) u X i (v i):=Classical.choose_spec (corners i i.isLt)
  have hk:3≤k:=by dsimp [k];omega
  have hw(i:ℕ)(hi:i≤k+1)(p:↥P.vertices):dotZ (u i) (X p)≤1:=by
    have h:=P.vertex_bound (u i) (hu i hi) p.val p.property
    rw [scalar_eq_dotZ] at h
    exact_mod_cast h
  have small:=high_two_tail hk b hb ho ht base high
  have cla:=actual_tip_classification hk u X b hb ht haff hbal hw base small
  have q:=high_two_tail_bound hk b hb ho ht base high
  have pen:penalty (range (m+3)) (residue u) b≤∑i∈range (m+3),(b i)^2:=
    penalty_le _ _ (fun i hi=>(hb i (by have:=mem_range.mp hi;omega)).le)
  rcases cla.1 with uniq|⟨p,r,hp,hr,ne,_,_⟩
  · obtain ⟨U,hU,W,hW,tU,tW,ind,len,case2⟩:=
      actual_unique_tip_pair hk P u b hb ht haff hbal hw base shell v hv uniq
    have R:=single_ridge_threshold P exp U W hU hW len (fun i=>(v i).val)
      (fun i=>(v i).property)
      (fun i=>by
        have e:=tU i;rw [scalar_eq_dotZ] at e
        exact_mod_cast e)
      (fun i=>by
        have e:=tW i;rw [scalar_eq_dotZ] at e
        exact_mod_cast e)
      (ind.affineIndependent ℝ) (den k:ℝ) (by exact_mod_cast den_pos k) hV
    by_cases big:3≤latticeLength U W
    · have T:=high_two_tail_strong_bound hk b hb ho ht base high
      linarith only [pen,T,R.2 big]
    have E:latticeLength U W=2:=by omega
    obtain ⟨tail_eq,_,_,alt⟩:=case2 E
    rcases alt with big|⟨pure,Ueq,Weq⟩
    · have T:=q.2.2 big
      linarith only [pen,T,R.1]
    · have par:residue u k=residue u (k+1):=by
        have H:=length_two_residue U W E
        rw [Ueq,Weq] at H
        exact H
      have T:=pure_equal_tails_score (show 1≤k by omega) b u hb ht pure tail_eq par
      exact T.trans R.1
  · have hp0:IsTip (k:=k) u X m p:=by simpa [k] using hp
    have hr0:IsTip (k:=k) u X m r:=by simpa [k] using hr
    have ne':p.val≠r.val:=ne
    let w:↥P.vertices:=if p.val=(v (Fin.last m)).val then r else p
    have wn:w.val≠(v (Fin.last m)).val:=by
      by_cases eq:p.val=(v (Fin.last m)).val
      · simp [w,eq]
        intro eq'
        exact ne' (eq.trans (congrArg Subtype.val eq'.symm))
      · simp [w,eq]
    have wt:IsTip (k:=k) u X m w:=by
      dsimp [w];split
      · exact hr0
      · exact hp0
    have hgap:penalty (range (m+3)) (residue u) b-cut (m+1)≤41/(16*(den (m+1):ℝ)^2):=by
      linarith only [pen,q.1]
    exact double_tip_surplus hm P exp u (fun i hi=>hu i (by omega)) shell v w wn hv wt _ hgap hV

#print axioms shell_score
end DouaiSharp
