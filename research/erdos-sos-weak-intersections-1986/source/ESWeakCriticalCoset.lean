module
public import ESWeakCriticalColors
@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

def CritClique {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (Q:Finset α) : Prop :=
  ∀u∈Q,∀v∈Q,u≠v→{u,v}∈G
private lemma critBool_recover (x y b t:Bool) (he:Bool.xor x b=Bool.xor y t) (h:b=t) : x=y := by
  subst t;cases x <;> cases y <;> cases b <;> simp_all
private lemma critBool_agree (x b t:Bool) (he:Bool.xor x b=Bool.xor x t) : b=t := by
  cases x <;> cases b <;> cases t <;> simp_all

theorem crit4_upper {α:Type*} [DecidableEq α] [Fintype α]
    {G F:Finset (Finset α)} {Q:Finset α} (hu:Uniform 2 G)
    (hq:CritClique G Q) (h4:Q.card=4) (hc:GraphColorable 4 G) (hf:WeakOK G F) :
    F.card≤5*2^(Fintype.card α-4) := by
  classical
  obtain ⟨c,hc⟩:=hc
  let cQ:Q→Fin 4:=fun v=>c v.val
  have hcQi:Function.Injective cQ := by
    intro u v he
    apply Subtype.ext
    by_contra hn
    exact hc _ _ hn (hq _ u.property _ v.property hn) he
  let eq:Q≃Fin 4:=Equiv.ofBijective cQ ((Fintype.bijective_iff_injective_and_card cQ).mpr
    ⟨hcQi,by simpa only [Fintype.card_coe,Fintype.card_fin] using h4⟩)
  let bit (S:Finset α) (v:α):Bool:=decide (v∈S)
  let word (S:Finset α):CritWord:=fun i=>bit S (eq.symm i).val
  have hqb (S:Finset α) (v:α) (hv:v∈Q):word S (c v)=bit S v := by
    let a:Q:=⟨v,hv⟩
    change bit S (eq.symm (eq a)).val=bit S a.val
    rw [eq.symm_apply_apply]
  let Outside:Type _ :={v:α // v∉Q}
  let syn (S:Finset α) : Outside→Bool :=
    fun v=>Bool.xor (bit S v.val) (word S (c v.val))
  have agree {S T:Finset α} (he:syn S=syn T) {v:α} (h:bit S v=bit T v) :
      word S (c v)=word T (c v) := by
    by_cases hq':v∈Q
    · simpa only [hqb _ _ hq'] using h
    · have h':=congrFun he (⟨v,hq'⟩:Outside)
      change Bool.xor (bit S v) (word S (c v))=Bool.xor (bit T v) (word T (c v)) at h'
      rw [h] at h'
      exact critBool_agree _ _ _ h'
  have decode {S T:Finset α} (he:syn S=syn T) (hw:word S=word T):S=T := by
    ext v
    have hh:bit S v=bit T v:=by
      by_cases hq':v∈Q
      · simpa only [hqb _ _ hq'] using congrFun hw (c v)
      · exact critBool_recover _ _ _ _ (congrFun he (⟨v,hq'⟩:Outside)) (congrFun hw (c v))
    simpa [bit] using hh
  have hbound (t:Outside→Bool) : (F.filter (fun S=>syn S=t)).card≤5 := by
    let A:=F.filter (fun S=>syn S=t)
    let B:=A.image word
    have hinj:Set.InjOn word (A:Set (Finset α)) := by
      intro S hS T hT hw
      exact decode ((mem_filter.mp hS).2.trans (mem_filter.mp hT).2.symm) hw
    have ha:B.card=A.card:=Finset.card_image_of_injOn hinj
    rw [show (F.filter (fun S=>syn S=t)).card=B.card from ha.symm]
    apply crit4_anticode
    intro a ha b hb
    obtain ⟨S,hS,rfl⟩:=mem_image.mp ha
    obtain ⟨T,hT,rfl⟩:=mem_image.mp hb
    by_cases hst:S=T
    · subst T;exact ⟨0,1,by decide,rfl,rfl⟩
    obtain ⟨E,hE,hsub⟩:=hf S (mem_filter.mp hS).1 T (mem_filter.mp hT).1 hst
    obtain ⟨u,v,huv,hpair⟩:=Finset.card_eq_two.mp (hu E hE)
    subst E
    have hi:u∈S∩T:=hsub (by simp)
    have hj:v∈S∩T:=hsub (by simp)
    have hSyn: syn S=syn T:=((mem_filter.mp hS).2.trans (mem_filter.mp hT).2.symm)
    exact ⟨c u,c v,hc _ _ huv hE,
      agree hSyn (by simp [bit,(mem_inter.mp hi).1,(mem_inter.mp hi).2]),
      agree hSyn (by simp [bit,(mem_inter.mp hj).1,(mem_inter.mp hj).2])⟩
  have hout:Fintype.card Outside=Fintype.card α-4 := by
    change Fintype.card {v:α // v∉Q}=_
    rw [Fintype.card_subtype_compl,Fintype.card_coe,h4]
  calc
    F.card=∑ t:Outside→Bool,(F.filter (fun S=>syn S=t)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _=>mem_univ _)
    _ ≤ ∑ _t:Outside→Bool,5 := sum_le_sum (fun t _=>hbound t)
    _ = 5*2^(Fintype.card α-4) := by simp [Fintype.card_pi_const,hout,Nat.mul_comm]

end ErdosSos1986
#print axioms ErdosSos1986.crit4_upper
