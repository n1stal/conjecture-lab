module
public import TipClassifier
public import CorrectedNonzero
public import EqualTail
public import VerticalRidges
public import TipPair
@[expose] public section
namespace DouaiSharp
open Finset DouaiVariance DouaiBarycentric DouaiStellar

theorem scalar_eq_dotZ {n:ℕ}(u v:Fin n→ℤ):
    scalar (castVec u) (castVec v)=(dotZ u v:ℝ):=by simp [scalar,castVec,dotZ]

def chosenTipSlack {k n:ℕ}(u:ℕ→Fin n→ℤ)(v:Fin k→Fin n→ℤ)(a i:ℕ):ℕ:=
  if h:i<k then primalSlack u v ⟨i,h⟩ a else 0

theorem actual_unique_tip_pair {k:ℕ}(_hk:3≤k)(P:ReflexiveHV (Fin (k+1)))
    (u:ℕ→Fin (k+1)→ℤ)(b:ℕ→ℝ)
    (hb:∀i≤k+1,0<b i)(ht:pref b (k+2)=1)
    (haff:AffineIndependent ℝ (fun i:Fin (k+2)=>realVec (u i)))
    (hbal:∀j,∑i∈range (k+2),b i*(u i j:ℝ)=0)
    (hw:∀i≤k+1,∀p:↥P.vertices,dotZ (u i) p≤1)
    (base:∀j<k,b j≤term j)
    (shell:∀p:↥P.vertices,slackNum k (primalSlack u (fun x:↥P.vertices=>x.val) p)≤den k)
    (v:Fin k→↥P.vertices)
    (tips:∀i:Fin k,IsTip (k:=k) u (fun x:↥P.vertices=>x.val) i (v i))
    (uniq:∀i<k,∀p q:↥P.vertices,IsTip (k:=k) u (fun x:↥P.vertices=>x.val) i p→
      IsTip (k:=k) u (fun x:↥P.vertices=>x.val) i q→p.val=q.val):
    ∃ U∈P.normals,∃ W∈P.normals,
      (∀i:Fin k,scalar (castVec U) (castVec (v i).val)=1) ∧
      (∀i:Fin k,scalar (castVec W) (castVec (v i).val)=1) ∧
      LinearIndependent ℝ (fun i=>realVec (v i).val) ∧
      2≤latticeLength U W ∧
      (latticeLength U W=2→
        b k=b (k+1) ∧
        U=correctedTail (k:=k) u (chosenTipSlack u (fun i=>(v i).val) k) k ∧
        W=correctedTail (k:=k) u (chosenTipSlack u (fun i=>(v i).val) (k+1)) (k+1) ∧
        (b k/((den (k-1):ℝ)+1)≤pref term k-pref b k ∨
          ((∀i<k,b i=term i) ∧ U=u k ∧ W=u (k+1)))):=by
  let X:↥P.vertices→Fin (k+1)→ℤ:=fun x=>x.val
  let q_a:=chosenTipSlack u (fun i=>(v i).val) k
  let q_b:=chosenTipSlack u (fun i=>(v i).val) (k+1)
  let A:=correctedTail (k:=k) u q_a k
  let C:=correctedTail (k:=k) u q_b (k+1)
  let O:=verticalNormal k u
  let g:Fin k→Fin (k+1)→ℤ:=fun i=>tipCoord k u i
  have head:∀j<k,∀p:↥P.vertices,dotZ (u j) (X p)≤1:=fun j hj p=>hw j (by omega) p
  have eval (a:ℕ)(i:ℕ)(hi:i<k):
      chosenTipSlack u (fun i=>(v i).val) a i=primalSlack u X (v ⟨i,hi⟩) a:=by
    simp [chosenTipSlack,hi,primalSlack,X]
  have qcorn (a:ℕ)(i:ℕ)(hi:i<k)(p:↥P.vertices)(hp:IsTip (k:=k) u X i p):
      chosenTipSlack u (fun i=>(v i).val) a i=primalSlack u X p a:=by
    rw [eval a i hi]
    have e:=uniq i hi (v ⟨i,hi⟩) p (tips _) hp
    simp [primalSlack,X,e]
  have supa:=correction_support u X head k (hw k (by omega)) q_a shell
    (fun i hi p hc hz=>(qcorn k i hi p ⟨hc,hz⟩).le)
  have supb:=correction_support u X head (k+1) (hw _ le_rfl) q_b shell
    (fun i hi p hc hz=>(qcorn (k+1) i hi p ⟨hc,hz⟩).le)
  have fixA(i:Fin k):dotZ A (X (v i))=1:=
    supa.2 i i.isLt (v i) (tips i).1 (tips i).2 (qcorn k i i.isLt (v i) (tips i))
  have fixC(i:Fin k):dotZ C (X (v i))=1:=
    supb.2 i i.isLt (v i) (tips i).1 (tips i).2 (qcorn (k+1) i i.isLt (v i) (tips i))
  have fixO(i:Fin k):dotZ O (X (v i))=1:=
    vertical_tip_tight i.isLt u X head (v i) (tips i).1 (tips i).2
  have dot(i j:Fin k):dotZ (g i) (X (v j))=if i=j then 1 else 0:=by
    have H:=tipCoord_eq_at_corner i.isLt j.isLt u X head (v j) (tips j).1 (tips j).2
    by_cases e:i=j
    · subst i;simpa using H
    · have he:(i:ℕ)≠j:=fun h=>e (Fin.ext h)
      simpa [e,he,g] using H
  have dual(i j:Fin k):scalar (castVec (v i).val) (castVec (g j))=if i=j then 1 else 0:=by
    rw [scalar_eq_dotZ,show dotZ (v i).val (g j)=dotZ (g j) (v i).val by
      unfold dotZ;apply sum_congr rfl;intro l hl;ring]
    have H:=dot j i
    change dotZ (g j) (v i).val=_ at H
    by_cases e:i=j
    · subst i;simp [H]
    · have hn:j≠i:=Ne.symm e
      simp [H,e,hn]
  have corn (i:ℕ)(hi:i<k):b k*(q_a i:ℝ)+b (k+1)*(q_b i:ℝ)=(syl i:ℝ)*(term i-b i):=by
    have V:=actual_two_tail_data u X b ht hbal hw (v ⟨i,hi⟩) i hi (tips ⟨i,hi⟩).1 (tips ⟨i,hi⟩).2
    simpa [q_a,q_b,eval _ _ hi] using V
  have B:=corrected_tail_balance u b q_a q_b base ht hbal corn
  let S:ℝ:=1+(den k:ℝ)*(pref term k-pref b k)
  have Spos:0<S:=B.1
  have Hpos:0<(den k:ℝ):=by exact_mod_cast den_pos k
  have xsum:b k+b (k+1)=S/(den k:ℝ):=by
    have E:=B.2.1
    change b k/S+b (k+1)/S=1/(den k:ℝ) at E
    rw [←add_div] at E
    apply (eq_div_iff Hpos.ne').2
    have e: (b k+b (k+1))* (den k:ℝ)=S:=by
      field_simp at E
      nlinarith only [E]
    exact e
  have ratio(j:Fin (k+1)):(C j:ℝ)-(O j:ℝ)= -(b k/b (k+1))*((A j:ℝ)-(O j:ℝ)):=by
    have e:=B.2.2 j
    change (∑i∈range k,term i*(u i j:ℝ))+b k/S*(A j:ℝ)+b (k+1)/S*(C j:ℝ)=0 at e
    have V:=vertical_balance_real (k:=k) u j
    change (O j:ℝ)=_ at V
    have En: b k*(A j:ℝ)+b (k+1)*(C j:ℝ)=(b k+b (k+1))*(O j:ℝ):=by
      have e1:(∑i∈range k,term i*(u i j:ℝ))*S+b k*(A j:ℝ)+b (k+1)*(C j:ℝ)=0:=by
        field_simp at e
        simpa using e
      rw [xsum]
      have H: S/(den k:ℝ)*(O j:ℝ)= -S*(∑i∈range k,term i*(u i j:ℝ)):=by
        rw [V]
        field_simp
      rw [H]
      nlinarith only [e1]
    field_simp [(hb (k+1) le_rfl).ne']
    nlinarith only [En]
  have nA:A≠O:=corrected_large_ne_vertical u b hb ht haff hbal q_a
  obtain ⟨U,hU,W,hW,tU,tW,len,eq⟩:=select_actual_tip_pair P (fun i=>(v i).val) g dual
      (fun i=>(v i).property) A O C (b k/b (k+1)) (div_pos (hb k (by omega)) (hb (k+1) le_rfl)) nA
      (fun p hp=>by rw [scalar_eq_dotZ];exact_mod_cast supa.1 ⟨p,hp⟩)
      (fun p hp=>by rw [scalar_eq_dotZ];exact_mod_cast supb.1 ⟨p,hp⟩)
      (fun i=>by rw [scalar_eq_dotZ];exact_mod_cast fixA i)
      (fun i=>by rw [scalar_eq_dotZ];exact_mod_cast fixO i)
      (fun i=>by rw [scalar_eq_dotZ];exact_mod_cast fixC i) ratio
  refine ⟨U,hU,W,hW,tU,tW,tips_linIndependent u (fun i=>(v i).val) dot,len,?_⟩
  intro E
  obtain ⟨eu,ew,er⟩:=eq E
  have et:b k=b (k+1):=by
    have H: b (k+1)≠0:=(hb _ le_rfl).ne'
    exact (div_eq_one_iff_eq H).mp er
  refine ⟨et,eu,ew,?_⟩
  rcases equal_tail_deficit_or_pure b q_a q_b (hb k (by omega)) base et corn with big|⟨pure,z⟩
  · exact Or.inl big
  · right
    refine ⟨pure,?_,?_⟩
    · rw [eu]
      funext j
      unfold A correctedTail
      have H:(∑i∈range k,(q_a i:ℤ)*tipCoord k u i j)=0:=by
        apply sum_eq_zero;intro i hi;rw [(z i (mem_range.mp hi)).1,Nat.cast_zero,zero_mul]
      rw [H,add_zero]
    · rw [ew]
      funext j
      unfold C correctedTail
      have H:(∑i∈range k,(q_b i:ℤ)*tipCoord k u i j)=0:=by
        apply sum_eq_zero;intro i hi;rw [(z i (mem_range.mp hi)).2,Nat.cast_zero,zero_mul]
      rw [H,add_zero]

#print axioms actual_unique_tip_pair
end DouaiSharp
