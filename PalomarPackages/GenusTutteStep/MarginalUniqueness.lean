module
public import MarginalSupport
@[expose] public section
namespace GenusTutteStep
open Classical Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y A B:Type*} [DecidableEq X][DecidableEq Y][Fintype A][Fintype B]

def fiberCnt (f:A→X→Y)(z:X→Y):ℕ:=(univ.filter (fun a=>f a=z)).card

def agreementCnt (f:A→X→Y)(J:Finset X)(v:X→Y):ℕ:=
  Nat.card {a:A // agrees J v (f a)}

theorem agreementCnt_filter (f:A→X→Y)(J:Finset X)(v:X→Y):
    agreementCnt f J v=(univ.filter (fun a:A=>agrees J v (f a))).card := by
  rw [agreementCnt,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem marginal_unique (d:ℕ)(f:A→X→Y)(g:B→X→Y)
    (hm:∀(J:Finset X),J.card≤d→∀v:X→Y,agreementCnt f J v=agreementCnt g J v)
    (hc:Fintype.card A+Fintype.card B<2^(d+1)):
    ∀z:X→Y,fiberCnt f z=fiberCnt g z := by
  intro z
  by_contra hz
  let Q:Finset (X→Y):=univ.image f∪univ.image g
  let S:=Q.filter (fun q=>fiberCnt f q≠fiberCnt g q)
  let w:(X→Y)→ℤ:=fun q=>(fiberCnt f q:ℤ)-(fiberCnt g q:ℤ)
  have hzQ:z∈Q:=by
    by_contra hn
    have hf:(univ.filter (fun a:A=>f a=z))=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      apply hn
      exact mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,(mem_filter.mp ha).2⟩)
    have hg:(univ.filter (fun a:B=>g a=z))=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      apply hn
      exact mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,(mem_filter.mp ha).2⟩)
    exact hz (by simp [fiberCnt,hf,hg])
  have hS:S.Nonempty:=⟨z,mem_filter.mpr ⟨hzQ,hz⟩⟩
  have hnz(q:X→Y)(hq:q∈S):w q≠0:=by
    change (fiberCnt f q:ℤ)-(fiberCnt g q:ℤ)≠0
    have hh: fiberCnt f q≠fiberCnt g q:=(mem_filter.mp hq).2
    omega
  have hvan:allMarginalsZero d S w:=by
    intro J hJ v
    let R:=Q.filter (agrees J v)
    have hRf(a:A):f a∈R ↔ agrees J v (f a):=by
      simp [R,Q,mem_image_of_mem f (mem_univ a)]
    have hRg(a:B):g a∈R ↔ agrees J v (g a):=by
      simp [R,Q,mem_image_of_mem g (mem_univ a)]
    have hf:=Finset.sum_card_fiberwise_eq_card_filter (univ:Finset A) R f
    have hg:=Finset.sum_card_fiberwise_eq_card_filter (univ:Finset B) R g
    simp_rw [hRf] at hf
    simp_rw [hRg] at hg
    have hh:=hm J hJ v
    rw [agreementCnt_filter,agreementCnt_filter] at hh
    have hsum:(∑ q∈R,fiberCnt f q)=∑ q∈R,fiberCnt g q:=hf.trans (hh.trans hg.symm)
    have hint:(∑ q∈R,(fiberCnt f q:ℤ))=∑ q∈R,(fiberCnt g q:ℤ):=by exact_mod_cast hsum
    have hw:∑ q∈R,w q=0:=by
      simp only [w,sum_sub_distrib,hint,sub_self]
    have hsub:S.filter (agrees J v)⊆R:=by
      intro q hq
      obtain ⟨hqS,hqJ⟩:=mem_filter.mp hq
      exact mem_filter.mpr ⟨(mem_filter.mp hqS).1,hqJ⟩
    have hzero(q:X→Y)(hq:q∈R)(hn:q∉S.filter (agrees J v)):w q=0:=by
      obtain ⟨hqQ,hqJ⟩:=mem_filter.mp hq
      have he:fiberCnt f q=fiberCnt g q:=by
        by_contra hd
        exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hqQ,hd⟩,hqJ⟩)
      simp [w,he]
    rw [sum_subset hsub hzero]
    exact hw
  have hl:=nonzero_marginal_support d S w hS hnz hvan
  have hSQ:S.card≤Q.card:=card_le_card (filter_subset _ _)
  have hQ:Q.card≤Fintype.card A+Fintype.card B:=by
    have hcard:=card_union_le (univ.image f) (univ.image g)
    have hf:(univ.image f).card≤Fintype.card A:=(card_image_le).trans_eq (card_univ)
    have hg:(univ.image g).card≤Fintype.card B:=(card_image_le).trans_eq (card_univ)
    dsimp [Q]; omega
  omega

theorem marginal_common [Nonempty A] (d:ℕ)(f:A→X→Y)(g:B→X→Y)
    (hm:∀(J:Finset X),J.card≤d→∀v:X→Y,agreementCnt f J v=agreementCnt g J v)
    (hc:Fintype.card A+Fintype.card B<2^(d+1)) :
    ∃a:A,∃b:B,f a=g b := by
  obtain ⟨a⟩:=‹Nonempty A›
  have hh:=marginal_unique d f g hm hc (f a)
  have hp:0<fiberCnt f (f a):=card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [hh] at hp
  obtain ⟨b,hb⟩:=card_pos.mp hp
  exact ⟨a,b,(mem_filter.mp hb).2.symm⟩

#print axioms marginal_common
end
end GenusTutteStep
