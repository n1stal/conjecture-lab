module
public import ESWeakP7SparseFibres

@[expose] public section
namespace ErdosSos1986.P7
open Finset
open scoped Classical

/-- The average cardinality of all subsets is one half the ground;
expressed without division, via the exact complement involution. -/
lemma powerset_card_sum_twice {α:Type*} [DecidableEq α] (A:Finset α):
    2*(∑ Q∈A.powerset,Q.card)=A.card*2^A.card:=by
  classical
  have he:(∑ Q∈A.powerset,(A\Q).card)=∑ Q∈A.powerset,Q.card:=by
    refine sum_bij (fun Q _=>A\Q) ?_ ?_ ?_ ?_
    · intro Q hQ;exact mem_powerset.mpr sdiff_subset
    · intro Q hQ R hR h
      have h':A\(A\Q)=A\(A\R):=congrArg (fun T:Finset α=>A\T) h
      rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hQ),Finset.sdiff_sdiff_eq_self (mem_powerset.mp hR)] at h'
      exact h'
    · intro R hR
      exact ⟨A\R,mem_powerset.mpr sdiff_subset,Finset.sdiff_sdiff_eq_self (mem_powerset.mp hR)⟩
    · intro Q hQ; rfl
  have hc:(∑ Q∈A.powerset,(Q.card+(A\Q).card))=A.card*2^A.card:=by
    calc
      _=∑ Q∈A.powerset,A.card:=by
        apply sum_congr rfl
        intro Q hQ
        rw [card_sdiff_of_subset (mem_powerset.mp hQ),Nat.add_sub_of_le (card_le_card (mem_powerset.mp hQ))]
      _=_:=by simp [Nat.mul_comm]
  rw [sum_add_distrib,he] at hc
  omega

/-- Finite scalar estimate at the core of the elementary triangle-free
independent-set bound. No real logarithm or analytic inequality. -/
lemma score_numeric (ell d z s:ℕ) (hd:2^(2*ell)≤d) (hs:2*s=z*2^z):
    ell*(1+2^z)≤4*(d+s):=by
  have hp:1≤2^z:=Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  by_cases h:ell≤z
  · have hc:=Nat.mul_le_mul_right (2^z) h
    have hle:ell≤ell*2^z:=by simpa using Nat.mul_le_mul_left ell hp
    nlinarith [hs,hc,hle]
  · have hz:z≤ell:=by omega
    have hpz:2^z≤2^ell:=Nat.pow_le_pow_right (by decide) hz
    have hell:ell≤2^ell:=Nat.lt_two_pow_self.le
    have he:ell*2^z≤d:=by
      calc
        _≤2^ell*2^ell:=Nat.mul_le_mul hell hpz
        _=2^(2*ell):=by rw [←pow_add];congr 1;omega
        _≤d:=hd
    have hle:ell≤ell*2^z:=by simpa using Nat.mul_le_mul_left ell hp
    nlinarith

/-- The exact local uniform-independent-set score lower bound. Sum over
all outside choices, rather than using any probability axioms. -/
lemma triangle_free_local_score {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {S:Finset α}
    (hU:Uniform 2 G) (hTri:triangleCount G S=0) {v:α} (hv:v∈S)
    (ell d:ℕ) (hd:2^(2*ell)≤d):
    ell*(indepSets G S).card≤4*∑ I∈indepSets G S,indepScore G S v d I:=by
  classical
  let A:=indepSets G S
  let O:=outNeigh G S v
  let B:=indepSets G O
  let mapI (I:Finset α):=I∩O
  have hm:∀I∈A,mapI I∈B:=by
    intro I hI
    exact mem_indepSets.mpr ⟨inter_subset_right,independent_subset (mem_indepSets.mp hI).2 inter_subset_left⟩
  have hcard:(∑ P∈B,(indepFibre G S v P).card)=A.card:=by
    have h:=sum_fiberwise_of_maps_to hm (fun _:Finset α=>(1:ℕ))
    simpa [A,B,O,mapI,indepFibre] using h
  have hscore:(∑ P∈B,∑ I∈indepFibre G S v P,indepScore G S v d I)=∑ I∈A,indepScore G S v d I:=by
    exact sum_fiberwise_of_maps_to hm (indepScore G S v d)
  have hall:(∑P∈B,ell*(indepFibre G S v P).card)≤∑P∈B,4*(∑ I∈indepFibre G S v P,indepScore G S v d I):=by
    apply sum_le_sum
    intro P hP
    have hc:=indep_fibre_counts hU hTri hv hP d
    rw [hc.1,hc.2]
    exact score_numeric ell d _ _ hd (powerset_card_sum_twice _)
  rw [←mul_sum,hcard,←mul_sum,hscore] at hall
  exact hall

lemma neighbor_inter_sum {α:Type*} [DecidableEq α] (G:Finset (Finset α)) {S I:Finset α} (hI:I⊆S):
    (∑ v∈S,(I∩neighbors G S v).card)=∑ u∈I,(neighbors G S u).card:=by
  classical
  let rel (v u:α):Prop:=u≠v∧({u,v}:Finset α)∈G
  have hleft (v:α):I∩neighbors G S v=I.filter (rel v):=by
    ext u
    simp only [neighbors,mem_inter,mem_filter,rel]
    have h:u∈I→u∈S:=fun hu=>hI hu
    tauto
  have hright (u:α):S.filter (fun v=>rel v u)=neighbors G S u:=by
    ext v
    simp only [neighbors,mem_filter,rel]
    exact and_congr_right fun _=>and_congr ne_comm (by rw [pair_comm u v])
  simp_rw [hleft]
  calc
    _=∑u∈I,(S.filter (fun v=>rel v u)).card:=sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=S) (t:=I) rel
    _=_:=by simp_rw [hright]

lemma indep_score_total {α:Type*} [DecidableEq α] (G:Finset (Finset α)) {S I:Finset α}
    (d:ℕ) (hI:I⊆S) (hd:∀v∈S,(neighbors G S v).card≤d):
    (∑ v∈S,indepScore G S v d I)≤2*d*I.card:=by
  classical
  unfold indepScore
  rw [sum_add_distrib,neighbor_inter_sum G hI]
  have he:S.filter (·∈I)=I:=by
    ext x
    simp only [mem_filter]
    exact ⟨fun h=>h.2,fun hx=>⟨hI hx,hx⟩⟩
  have hsum:(∑v∈S,if v∈I then d else 0)=d*I.card:=by
    rw [←sum_filter,he]
    simp [Nat.mul_comm]
  rw [hsum]
  have hle:(∑u∈I,(neighbors G S u).card)≤∑u∈I,d:=sum_le_sum fun u hu=>hd u (hI hu)
  simp only [sum_const,smul_eq_mul] at hle
  nlinarith

/-- Actual triangle-free graph independent-set bound (the finite uniform
independent-set argument). In the intended regime d≥2^(2ell), this is
of order |S| log d/d; no external graph theorem is used. -/
theorem triangle_free_independent {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    (hU:Uniform 2 G) (S:Finset α) (ell d:ℕ) (hTri:triangleCount G S=0)
    (hdeg:∀v∈S,(neighbors G S v).card≤d) (hd:2^(2*ell)≤d):
    ∃ I⊆S,Independent G I∧S.card*ell≤8*d*I.card:=by
  classical
  let A:=indepSets G S
  have hLoc:(∑ v∈S,ell*A.card)≤∑ v∈S,4*(∑I∈A,indepScore G S v d I):=sum_le_sum (fun v hv=>triangle_free_local_score hU hTri hv ell d hd)
  have hTot:(∑ I∈A,∑v∈S,indepScore G S v d I)≤∑I∈A,2*d*I.card:=by
    exact sum_le_sum (fun I hI=>indep_score_total G d (mem_indepSets.mp hI).1 hdeg)
  have hswap:(∑v∈S,∑I∈A,indepScore G S v d I)=∑I∈A,∑v∈S,indepScore G S v d I:=sum_comm
  rw [sum_const,smul_eq_mul,←mul_sum,hswap] at hLoc
  have hFinal:S.card*ell*A.card≤∑I∈A,8*d*I.card:=by
    calc
      _≤4*(∑I∈A,∑v∈S,indepScore G S v d I):=by simpa [Nat.mul_assoc] using hLoc
      _≤4*(∑I∈A,2*d*I.card):=Nat.mul_le_mul_left _ hTot
      _=_:=by rw [mul_sum];apply sum_congr rfl;intro I _;ring
  have hN:A.Nonempty:=by
    refine ⟨∅,mem_indepSets.mpr ⟨empty_subset _,?_⟩⟩
    intro E hE hsub
    have hz:=card_le_card hsub
    rw [hU E hE,card_empty] at hz
    omega
  have hExists:∃ I∈A,S.card*ell≤8*d*I.card:=by
    by_contra! h
    have hh:(∑I∈A,8*d*I.card)<∑I∈A,S.card*ell:=sum_lt_sum_of_nonempty hN h
    rw [sum_const,smul_eq_mul] at hh
    have he:A.card*(S.card*ell)=S.card*ell*A.card:=by ring
    rw [he] at hh
    exact (not_lt_of_ge hFinal) hh
  obtain ⟨I,hI,hc⟩:=hExists
  exact ⟨I,(mem_indepSets.mp hI).1,(mem_indepSets.mp hI).2,hc⟩

end ErdosSos1986.P7
#print axioms ErdosSos1986.P7.triangle_free_independent
