module
public import FSSDistanceTransfer
public import FSSFactorReconstruct
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

def EvenShape {q:ℕ} {V:Fin q→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (r:ℕ) (F:Finset (Word V)) : Prop :=
  ∃H:∀i,Finset (V i→Bool),(∀i,ComplementSelector (H i))∧
    ∀w,w∈F↔(univ.filter (fun i=>w i∉H i)).card≤r

def OddShape {q:ℕ} {V:Fin q→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (head:∀i,V i) (r:ℕ) (F:Finset (Word V)) : Prop :=
  ∃j:Input V head→Fin q,∃c:Input V head→Fin q→Bool,
    (∀x a,a∈slice head F x↔diffOn (univ.erase (j x)) a (c x)≤r)∧
    (∀x y i,SameOff x y i→∀a b,EdgeWord (j x) (c x) a→EdgeWord (j y) (c y) b→
      OneDiffOn (univ.erase i) a b)

def SlicesCompatible {q:ℕ} {V:Fin q→Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (head:∀i,V i) (k:ℕ) (F:Finset (Word V)) : Prop :=
  ∀x y a b,a∈slice head F x→b∈slice head F y→
    diffOn (sameInputSet x y) a b≤q-k

theorem arbitrary_iff_slice_compatible {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:k≤q) {F:Finset (Word V)} :
    ArbitraryAgree k F↔SlicesCompatible head k F := by
  classical
  constructor
  · intro hF x y a b ha hb
    have hh:=hF _ ((mem_slice head).mp ha) _ ((mem_slice head).mp hb)
    have hc:=agree_count_assemble head x y a b
    change diffOn (sameInputSet x y) a b≤q-k
    omega
  · intro hF w hw u hu
    let x:=input head w
    let y:=input head u
    let a:=orient head w
    let b:=orient head u
    have ha:a∈slice head F x:=by simpa [x,a] using hw
    have hb:b∈slice head F y:=by simpa [y,b] using hu
    have hh:=hF x y a b ha hb
    have hc:=agree_count_assemble head x y a b
    have he:(agreeSet w u).card+diffOn (sameInputSet x y) a b=q := by
      simpa [x,y,a,b] using hc
    omega

theorem slice_diff_bound {q k:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:k≤q) {F:Finset (Word V)} (hF:ArbitraryAgree k F) (x:Input V head)
    {a b:Fin q→Bool} (ha:a∈slice head F x) (hb:b∈slice head F x) :
    diffOn univ a b≤q-k := by
  simpa using ((arbitrary_iff_slice_compatible head hk).mp hF x x a b ha hb)

theorem even_shape_of_ball_slices {q k r:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:2≤k) (hqr:k+2*r=q) {F:Finset (Word V)}
    (hF:ArbitraryAgree k F) (c:Input V head→Fin q→Bool)
    (hSlice:∀x a,a∈slice head F x↔diffOn univ a (c x)≤r) :
    EvenShape r F := by
  classical
  have hComp:=(arbitrary_iff_slice_compatible head (by omega : k≤q)).mp hF
  have hloc : ∀x y i,SameOff x y i→∀j,j≠i→c x j=c y j := by
    intro x y i hxy j hji
    by_contra hne
    let U:Finset (Fin q):=univ.erase i
    have hU:2*r<U.card:=by
      dsimp only [U]
      rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
      omega
    have hpos:0<diffOn U (c x) (c y):=diffOn_pos_of_ne (by simp [U,hji]) hne
    obtain ⟨a,b,ha,hb,hbad⟩:=inflate_distance U (c x) (c y) hU
      (by omega : 2*r<diffOn U (c x) (c y)+2*r)
    have hAS:a∈slice head F x:=(hSlice x a).mpr ha
    have hBS:b∈slice head F y:=(hSlice y b).mpr hb
    have hbnd:=hComp x y a b hAS hBS
    have hsub:U⊆sameInputSet x y:=by
      intro z hz
      exact (mem_sameInputSet x y z).mpr (hxy z (mem_erase.mp hz).1)
    have hh:=diffOn_mono hsub a b
    omega
  have hDep : ∀j:Fin q,∀x y:Input V head,x j=y j→c x j=c y j := by
    intro j x y hxy
    apply depends_only (fun u=>c u j) {j}
    · intro i hi a b hab
      exact hloc a b i hab j (by simpa [eq_comm] using hi)
    · intro i hi
      have he:i=j:=mem_singleton.mp hi
      subst i
      exact hxy
  let H:∀i,Finset (V i→Bool):=fun i=>univ.filter (fun u=>
    ∃w:Word V,w i=u∧orient head w i=c (input head w) i)
  have hMem : ∀w:Word V,∀i,w i∈H i↔orient head w i=c (input head w) i := by
    intro w i
    constructor
    · intro hw
      obtain ⟨u,hu,hpref⟩:=(mem_filter.mp hw).2
      have hl:=(local_word_eq_iff head u w i).mp hu
      exact hl.2.symm.trans (hpref.trans (hDep i _ _ hl.1))
    · intro hw
      exact mem_filter.mpr ⟨mem_univ _,w,rfl,hw⟩
  have hH:∀i,ComplementSelector (H i):=by
    intro i u
    obtain ⟨w,hw⟩:=exists_word_local (V:=V) i u
    obtain ⟨v,hv⟩:=exists_word_local (V:=V) i (compWord u)
    have hh:=local_word_complement head w v i (by simp [hw,hv])
    have he:=hDep i _ _ hh.1
    have hwMem : u∈H i ↔ orient head w i=c (input head w) i := by
      rw [←hw]; exact hMem w i
    have hvMem : compWord u∈H i ↔ orient head v i=c (input head v) i := by
      rw [←hv]; exact hMem v i
    rw [hwMem,hvMem,hh.2,he]
    cases orient head w i <;> cases c (input head w) i <;> decide
  refine ⟨H,hH,?_⟩
  intro w
  have hs : orient head w∈slice head F (input head w) ↔ w∈F:=by simp
  rw [←hs,hSlice]
  have he : diffOnSet univ (orient head w) (c (input head w))=
      univ.filter (fun i=>w i∉H i) := by
    ext i
    simp [diffOnSet,hMem]
  rw [diffOn,he]

theorem assemble_local_choice_eq {q:ℕ} {V:Fin q→Type*}
    [∀i,DecidableEq (V i)] (head:∀i,V i) (x:Input V head)
    {a b:Fin q→Bool} {i:Fin q} (h:a i=b i) :
    assemble head x a i=assemble head x b i := by
  funext v
  simp [assemble,h]

theorem assemble_local_choice_comp {q:ℕ} {V:Fin q→Type*}
    [∀i,DecidableEq (V i)] (head:∀i,V i) (x:Input V head)
    {a b:Fin q→Bool} {i:Fin q} (h:a i≠b i) :
    assemble head x b i=compWord (assemble head x a i) := by
  funext v
  by_cases hv:v=head i
  · subst v
    cases ha:a i <;> cases hb:b i <;> simp_all [assemble,compWord]
  · cases ha:a i <;> cases hb:b i <;> cases hc:x i ⟨v,hv⟩ <;>
      simp_all [assemble,compWord,flipBit,hv]

theorem even_shape_ball_slices {q r:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    {F:Finset (Word V)} (hF:EvenShape r F) :
    ∃c:Input V head→Fin q→Bool,
      ∀x a,a∈slice head F x↔diffOn univ a (c x)≤r := by
  classical
  obtain ⟨H,hH,hMem⟩:=hF
  let c:Input V head→Fin q→Bool:=fun x i=>
    if assemble head x (fun _=>false) i∈H i then false else true
  refine ⟨c,?_⟩
  have hp : ∀x a i,assemble head x a i∈H i↔a i=c x i := by
    intro x a i
    by_cases h0:assemble head x (fun _=>false) i∈H i
    · have hc:c x i=false:=by simp [c,h0]
      rw [hc]
      cases ha:a i
      · have he:assemble head x a i=assemble head x (fun _=>false) i:=
          assemble_local_choice_eq head x ha
        simp [he,h0]
      · have he:assemble head x a i=compWord (assemble head x (fun _=>false) i):=
          assemble_local_choice_comp head x (by simp [ha])
        have hn:compWord (assemble head x (fun _=>false) i)∉H i:=(hH i _).mp h0
        simp [he,hn]
    · have hc:c x i=true:=by simp [c,h0]
      rw [hc]
      cases ha:a i
      · have he:assemble head x a i=assemble head x (fun _=>false) i:=
          assemble_local_choice_eq head x ha
        simp [he,h0]
      · have he:assemble head x a i=compWord (assemble head x (fun _=>false) i):=
          assemble_local_choice_comp head x (by simp [ha])
        have hh:compWord (assemble head x (fun _=>false) i)∈H i:=
          (hH i _).mpr (by simpa using h0)
        simp [he,hh]
  intro x a
  rw [mem_slice,hMem]
  have he : univ.filter (fun i=>assemble head x a i∉H i)=diffOnSet univ a (c x):=by
    ext i; simp [diffOnSet,hp]
  rw [he,diffOn]

theorem even_shape_agree {q k r:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (hqr:k+2*r=q)
    {F:Finset (Word V)} (hF:EvenShape r F) : ArbitraryAgree k F := by
  classical
  obtain ⟨H,hH,hMem⟩:=hF
  intro w hw u hu
  let D:Finset (Fin q):=univ \ agreeSet w u
  let W:Finset (Fin q):=univ.filter (fun i=>w i∉H i)
  let U:Finset (Fin q):=univ.filter (fun i=>u i∉H i)
  have hsub:D⊆W∪U := by
    intro i hi
    have hn:¬blockAgree w u i := by simpa [agreeSet] using (mem_sdiff.mp hi).2
    by_contra hbad
    have hw':w i∈H i:=by simpa [W,U] using (show i∉W from fun h=>hbad (mem_union.mpr (Or.inl h)))
    have hu':u i∈H i:=by simpa [W,U] using (show i∉U from fun h=>hbad (mem_union.mpr (Or.inr h)))
    obtain ⟨v,_,he⟩:=selector_some_essential_agreement (hH i) hw' hu'
    exact hn ⟨v,he⟩
  have hD:D.card≤W.card+U.card:=(card_le_card hsub).trans (card_union_le _ _)
  have hW:W.card≤r:=(hMem w).mp hw
  have hU:U.card≤r:=(hMem u).mp hu
  have hh:D.card+(agreeSet w u).card=q:=by
    have he:=Finset.card_sdiff_add_card_eq_card (show agreeSet w u⊆univ from subset_univ _)
    simpa [D] using he
  omega

theorem odd_shape_of_ball_slices {q k r:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hk:2≤k) (hqr:k+2*r+1=q) {F:Finset (Word V)} (hF:ArbitraryAgree k F)
    (j:Input V head→Fin q) (c:Input V head→Fin q→Bool)
    (hSlice:∀x a,a∈slice head F x↔diffOn (univ.erase (j x)) a (c x)≤r) :
    OddShape head r F := by
  classical
  refine ⟨j,c,hSlice,?_⟩
  have hComp:=(arbitrary_iff_slice_compatible head (by omega : k≤q)).mp hF
  intro x y i hxy a b ha hb u hu v hv huv hubad
  by_contra hvbad
  let U:Finset (Fin q):=univ.erase i
  have hU:2*r+1<U.card:=by
    dsimp only [U]
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  have hAB:2≤diffOn U a b:=by
    have hsub:({u,v}:Finset (Fin q))⊆diffOnSet U a b:=by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact mem_filter.mpr ⟨hu,hubad⟩
      · obtain rfl:=mem_singleton.mp hz
        exact mem_filter.mpr ⟨hv,hvbad⟩
    have hc:=card_le_card hsub
    simpa [diffOn,huv] using hc
  obtain ⟨a',b',ha',hb',hbad⟩:=inflate_distance U a b hU
    (by omega : 2*r+1<diffOn U a b+2*r)
  have hAS:a'∈slice head F x:=(hSlice x a').mpr
    ((edge_neighborhood_iff (j x) (c x) a').mpr ⟨a,ha,ha'⟩)
  have hBS:b'∈slice head F y:=(hSlice y b').mpr
    ((edge_neighborhood_iff (j y) (c y) b').mpr ⟨b,hb,hb'⟩)
  have hbnd:=hComp x y a' b' hAS hBS
  have hsub:U⊆sameInputSet x y:=by
    intro z hz
    exact (mem_sameInputSet x y z).mpr (hxy z (mem_erase.mp hz).1)
  have hh:=diffOn_mono hsub a' b'
  omega

theorem odd_shape_agree {q k r:ℕ} {V:Fin q→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head:∀i,V i)
    (hqr:k+2*r+1=q) {F:Finset (Word V)} (hF:OddShape head r F) :
    ArbitraryAgree k F := by
  classical
  obtain ⟨j,c,hSlice,hlocal⟩:=hF
  apply (arbitrary_iff_slice_compatible head (by omega : k≤q)).mpr
  intro x y a b ha hb
  obtain ⟨a₀,ha₀,hda⟩:=(edge_neighborhood_iff (j x) (c x) a).mp ((hSlice x a).mp ha)
  obtain ⟨b₀,hb₀,hdb⟩:=(edge_neighborhood_iff (j y) (c y) b).mp ((hSlice y b).mp hb)
  let U:Finset (Fin q):=sameInputSet x y
  have hcenter:diffOn U a₀ b₀≤1:=by
    apply diffOn_one_le
    intro u hu v hv huv hne
    apply edgeField_local_global j c hlocal x y a₀ b₀ ha₀ hb₀ u _ v _ huv hne
    · simp [U] at hu; simp [hu]
    · simp [U] at hv; simp [hv]
  have hA:=diffOn_mono (show U⊆univ from subset_univ _) a a₀
  have hB:=diffOn_mono (show U⊆univ from subset_univ _) b b₀
  have ht1:=diffOn_triangle U a a₀ b
  have ht2:=diffOn_triangle U a₀ b₀ b
  rw [diffOn_symm U b₀ b] at ht2
  change diffOn U a b≤q-k
  omega

end FSS1986
