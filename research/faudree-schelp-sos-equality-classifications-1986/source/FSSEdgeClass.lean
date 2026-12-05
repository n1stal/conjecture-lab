module
public import FSSFreeEdge
public import FSSSmallOrbit
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical BigOperators

/-- A run of q-1 indices omits precisely its next endpoint. -/
theorem almost_all_run {q k : ℕ} (h : k+1=q) (s : Fin q) :
    run s k=univ.erase (cyc s k) := by
  classical
  have hc := run_compl s (by omega : k≤q)
  rw [show q-k=1 by omega] at hc
  have hs : run (cyc s k) 1={cyc s k} := by
    ext j
    rw [mem_run,mem_singleton]
    constructor
    · rintro ⟨a,ha,he⟩
      have ha0 : a=0:=by omega
      simpa [ha0] using he.symm
    · intro hh
      exact ⟨0,by omega,by simpa using hh.symm⟩
  rw [hs] at hc
  ext j
  constructor
  · intro hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    have hh : j∈univ \ run s k := by rw [hc]; simpa [he]
    exact (mem_sdiff.mp hh).2 hj
  · intro hj
    by_contra hn
    have hh : j∈univ \ run s k:=mem_sdiff.mpr ⟨mem_univ _,hn⟩
    rw [hc,mem_singleton] at hh
    exact (mem_erase.mp hj).1 hh

/-- Conversely any specified omission is the complement of a q-1 run. -/
theorem almost_all_run_omit {q k : ℕ} (h:k+1=q) (i:Fin q) :
    run (cyc i 1) k = univ.erase i := by
  rw [almost_all_run h,cyc_add,show 1+k=q by omega,cyc_full]

def EdgeFieldShape {q : ℕ} {V:Fin q→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (head:∀i,V i) (F:Finset (Word V)) : Prop :=
  ∃ j : Input V head→Fin q,∃ c : Input V head→Fin q→Bool,
    (∀x a,a∈slice head F x ↔ EdgeWord (j x) (c x) a) ∧
    (∀x y i,SameOff x y i→∀a b,EdgeWord (j x) (c x) a→EdgeWord (j y) (c y) b→
      OneDiffOn (univ.erase i) a b)

/-- Actual almost-all agreement of two slices implies the required
one-coordinate edge-field condition at every quotient neighbor. -/
theorem edge_local_of_cyclic {q k : ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hkl:k+1=q) {F:Finset (Word V)} (hF:CyclicAgree k F)
    (j:Input V head→Fin q) (c:Input V head→Fin q→Bool)
    (hSlice:∀x a,a∈slice head F x↔EdgeWord (j x) (c x) a) :
    ∀x y i,SameOff x y i→∀a b,EdgeWord (j x) (c x) a→EdgeWord (j y) (c y) b→
      OneDiffOn (univ.erase i) a b := by
  classical
  intro x y i hxy a b ha hb u hu v hv huv hubad
  by_contra hvbad
  obtain ⟨s,hs⟩:=hF _ ((mem_slice head).mp ((hSlice x a).mpr ha))
    _ ((mem_slice head).mp ((hSlice y b).mpr hb))
  have huNot : u∉run s k := by
    intro hh
    obtain h|h := (blockAgree_assemble head x y a b u).mp (hs u hh)
    · exact h (hxy u (mem_erase.mp hu).1)
    · exact hubad h
  have hvNot : v∉run s k := by
    intro hh
    obtain h|h := (blockAgree_assemble head x y a b v).mp (hs v hh)
    · exact h (hxy v (mem_erase.mp hv).1)
    · exact hvbad h
  have he := almost_all_run hkl s
  rw [he] at huNot hvNot
  have huu : u=cyc s k := by simpa using huNot
  have hvv : v=cyc s k := by simpa using hvNot
  exact huv (huu.trans hvv.symm)

theorem edge_field_of_cyclic_max {q k : ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:2≤k) (hkl:k+1=q) {F:Finset (Word V)} (hF:CyclicMax k F) :
    EdgeFieldShape head F := by
  classical
  have hsmall : ∀x : Input V head,
      (slice head F x).card≤2^(q-k) ∧
      ((slice head F x).card=2^(q-k)→IntervalFace k (slice head F x)) :=
    fun x=>small_cube_face (by omega) (by omega) (by omega)
      _ (slice_cubeAgree head hF.1 x)
  have hEq := slice_card_eq_of_cyclicMax head (by omega : k≤q) hF
    (fun x=>(hsmall x).1)
  have hFace : ∀x : Input V head,IntervalFace k (slice head F x) :=
    fun x=>(hsmall x).2 (hEq x)
  choose L c hLc using hFace
  let j : Input V head→Fin q:=fun x=>cyc (L x) k
  have hSlice : ∀x a,a∈slice head F x↔EdgeWord (j x) (c x) a := by
    intro x a
    rw [hLc x a,almost_all_run hkl]
    simp [EdgeWord,j]
  exact ⟨j,c,hSlice,edge_local_of_cyclic head hkl hF.1 j c hSlice⟩

/-- Exactly two orientation words in a literal free-coordinate edge. -/
theorem edge_word_card {q : ℕ} (j:Fin q) (c:Fin q→Bool)
    (A:Finset (Fin q→Bool)) (hA:∀a,a∈A↔EdgeWord j c a) :
    A.card=2 := by
  classical
  have he : A=univ.image (fun b:Bool=>freeWord j c b) := by
    ext a
    rw [hA,mem_image]
    constructor
    · intro ha
      refine ⟨a j,mem_univ _,?_⟩
      funext i
      by_cases hi:i=j
      · subst i; simp
      · simp [freeWord,hi,ha i hi]
    · rintro ⟨b,_,rfl⟩
      exact edgeWord_freeWord j c b
  rw [he,card_image_of_injective]
  · simp
  · intro a b h
    have hh:=congrFun h j
    simpa using hh

theorem edge_field_cyclic_max {q k : ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hkl:k+1=q) {F:Finset (Word V)} (hF:EdgeFieldShape head F) :
    CyclicMax k F := by
  classical
  obtain ⟨j,c,hSlice,hlocal⟩:=hF
  refine ⟨?_,?_⟩
  · intro w hw u hu
    let x:=input head w
    let y:=input head u
    let a:=orient head w
    let b:=orient head u
    have ha:EdgeWord (j x) (c x) a := (hSlice x a).mp (by simpa [x,a] using hw)
    have hb:EdgeWord (j y) (c y) b := (hSlice y b).mp (by simpa [y,b] using hu)
    have hComp:=edgeField_local_global j c hlocal x y a b ha hb
    have hAct : ∀i,blockAgree w u i ↔ x i≠y i∨a i=b i := by
      intro i
      simpa [x,y,a,b] using blockAgree_assemble head x y a b i
    by_cases hbad : ∃i,¬blockAgree w u i
    · obtain ⟨i,hi⟩:=hbad
      refine ⟨cyc i 1,?_⟩
      intro v hv
      have hvne : v≠i := by simpa [almost_all_run_omit hkl] using hv
      by_contra hvbad
      have hi' : x i=y i ∧ a i≠b i := by
        simpa [hAct i,not_or] using hi
      have hv' : x v=y v ∧ a v≠b v := by
        simpa [hAct v,not_or] using hvbad
      apply hv'.2
      apply hComp i _ v _ hvne.symm hi'.2
      · simp [hi'.1]
      · simp [hv'.1]
    · have hall : ∀i,blockAgree w u i := by simpa using hbad
      let s:Fin q:=⟨0,by omega⟩
      exact ⟨s,fun i _=>hall i⟩
  · have hcard : ∀x:Input V head,(slice head F x).card=2 :=
      fun x=>edge_word_card (j x) (c x) _ (hSlice x)
    rw [card_slices head]
    simp_rw [hcard]
    rw [Finset.sum_const,card_univ,nsmul_eq_mul,Nat.mul_assoc,←pow_succ',
      hkl,word_card_eq head]
    rfl

theorem cyclic_max_iff_edge_field {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:2≤k) (hkl:k+1=q) {F:Finset (Word V)} :
    CyclicMax k F ↔ EdgeFieldShape head F :=
  ⟨edge_field_of_cyclic_max head hk hkl,edge_field_cyclic_max head hkl⟩

end FSS1986
