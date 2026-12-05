module
public import FSSSelectors
public import FSSIntervals
public import Mathlib.Tactic.Choose

@[expose] public section
namespace FSS1986
open Finset
open scoped Classical
set_option maxHeartbeats 700000

/-- Extend dependent block words to the actual singleton ground, assigning a
common default bit to every unused coordinate. -/
noncomputable def extendFactorWords {l:ℕ} {ι:Type*} {V:ι→Type*}
    (emb:∀i,V i→Fin l) (w:∀i,V i→Bool) (b:Bool) (j:Fin l) : Bool :=
  if h:∃p:Sigma V,emb p.1 p.2=j then
    w (Classical.choose h).1 (Classical.choose h).2 else b

lemma extendFactorWords_on {l:ℕ} {ι:Type*} {V:ι→Type*} (emb:∀i,V i→Fin l)
    (hinj:Function.Injective (fun p:Sigma V=>emb p.1 p.2))
    (w:∀i,V i→Bool) (b:Bool) (i:ι) (v:V i) :
    extendFactorWords emb w b (emb i v)=w i v := by
  classical
  let h : ∃p:Sigma V,emb p.1 p.2=emb i v := ⟨⟨i,v⟩,rfl⟩
  have he : Classical.choose h=Sigma.mk i v := hinj (Classical.choose_spec h)
  unfold extendFactorWords
  rw [dif_pos h,he]

lemma pivot_embed_inj {l:ℕ} {ι:Type*} {V:ι→Type*} (emb:∀i,V i→Fin l)
    (hinj:Function.Injective (fun p:Sigma V=>emb p.1 p.2)) (e:∀i,V i) :
    Function.Injective (fun i=>emb i (e i)) := by
  intro i j hij
  have he : Sigma.mk i (e i)=Sigma.mk j (e j) := hinj hij
  exact congrArg Sigma.fst he

lemma pivot_factor_run {l k:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {V:ι→Type*} [∀i,Fintype (V i)] [∀i,DecidableEq (V i)]
    (hkl:k≤l) (hcard:Fintype.card ι=k) (emb:∀i,V i→Fin l)
    (hinj:Function.Injective (fun p:Sigma V=>emb p.1 p.2))
    (H:∀i,Finset (V i→Bool)) (hH:∀i,ComplementSelector (H i))
    (A:Finset (Fin l→Bool)) (hA:CubeAgree k A)
    (hprod:∀w,w∈A↔∀i,(fun v=>w (emb i v))∈H i)
    (e:∀i,V i) (he:∀i,Essential (H i) (e i)) :
    ∃s:Fin l,run s k=Finset.univ.image (fun i=>emb i (e i)) := by
  classical
  have hw : ∀i,∃u∈H i,∃v∈H i,∀j,u j=v j↔j=e i :=
    fun i=>selector_essential_witness (hH i) (he i)
  choose u hu v hv hw using hw
  let x : Fin l→Bool := extendFactorWords emb u false
  let y : Fin l→Bool := extendFactorWords emb v true
  have hx : x∈A := (hprod x).mpr (by
    intro i
    have heq : (fun w=>x (emb i w))=u i := by
      funext z
      exact extendFactorWords_on emb hinj u false i z
    rw [heq]
    exact hu i)
  have hy : y∈A := (hprod y).mpr (by
    intro i
    have heq : (fun w=>y (emb i w))=v i := by
      funext z
      exact extendFactorWords_on emb hinj v true i z
    rw [heq]
    exact hv i)
  obtain ⟨s,hs⟩ := hA x hx y hy
  let B : Finset (Fin l) := Finset.univ.image (fun i=>emb i (e i))
  have hsub : run s k⊆B := by
    intro j hj
    have hxy := hs j hj
    by_cases hp : ∃p:Sigma V,emb p.1 p.2=j
    · obtain ⟨p,hp⟩ := hp
      obtain ⟨i,z⟩ := p
      change emb i z=j at hp
      rw [←hp] at hxy
      have heq : u i z=v i z := by
        simpa only [x,y,extendFactorWords_on emb hinj] using hxy
      have hz : z=e i := (hw i z).mp heq
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simpa only [hz] using hp⟩
    · have hfalse : (false:Bool)=true := by
        simpa [x,y,extendFactorWords,hp] using hxy
      contradiction
  have hBcard : B.card=k := by
    unfold B
    rw [Finset.card_image_of_injective _ (pivot_embed_inj emb hinj e),Finset.card_univ,hcard]
  have hr : (run s k).card=k := run_card s hkl
  have hle : B.card≤(run s k).card := by rw [hBcard,hr]
  exact ⟨s,Finset.eq_of_subset_of_card_le hsub hle⟩

lemma pivot_other_not_mem {l:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {V:ι→Type*} (emb:∀i,V i→Fin l)
    (hinj:Function.Injective (fun p:Sigma V=>emb p.1 p.2))
    (d:∀i,V i) (i:ι) (w:V i) :
    emb i w ∉ ((Finset.univ:Finset ι).erase i).image (fun j=>emb j (d j)) := by
  intro h
  obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp h
  have he : Sigma.mk j (d j)=Sigma.mk i w := hinj hv
  exact (Finset.mem_erase.mp hj).1 (congrArg Sigma.fst he)

lemma pivot_insert_inj {l:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {V:ι→Type*} (emb:∀i,V i→Fin l)
    (hinj:Function.Injective (fun p:Sigma V=>emb p.1 p.2))
    (d:∀i,V i) (i:ι) :
    Function.Injective (fun w:V i=>insert (emb i w)
      (((Finset.univ:Finset ι).erase i).image (fun j=>emb j (d j)))) := by
  intro u v huv
  change insert (emb i u) (((Finset.univ:Finset ι).erase i).image (fun j=>emb j (d j))) =
    insert (emb i v) (((Finset.univ:Finset ι).erase i).image (fun j=>emb j (d j))) at huv
  have hm : emb i u ∈ insert (emb i v)
      (((Finset.univ:Finset ι).erase i).image (fun j=>emb j (d j))) := by
    rw [←huv]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hm with he|he
  · have hs : Sigma.mk i u=Sigma.mk i v := hinj he
    simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using hs
  · exact (pivot_other_not_mem emb hinj d i u he).elim

lemma pivot_update_image {l:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {V:ι→Type*} (emb:∀i,V i→Fin l) (d:∀i,V i) (i:ι) (v:V i) :
    Finset.univ.image (fun j=>emb j ((Function.update d i v) j))=
      insert (emb i v) (((Finset.univ:Finset ι).erase i).image (fun j=>emb j (d j))) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ha
    by_cases he:j=i
    · subst j
      apply Finset.mem_insert.mpr
      left
      simpa using hj.symm
    · apply Finset.mem_insert.mpr
      right
      exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩,
        by simpa only [Function.update_of_ne he] using hj⟩
  · intro ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]⟩

lemma pivot_factor_small_ess {l k:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {V:ι→Type*} [∀i,Fintype (V i)] [∀i,DecidableEq (V i)]
    (hk:2≤k) (hkl:k≤l) (hcard:Fintype.card ι=k) (emb:∀i,V i→Fin l)
    (hinj:Function.Injective (fun p:Sigma V=>emb p.1 p.2))
    (H:∀i,Finset (V i→Bool)) (hH:∀i,ComplementSelector (H i))
    (A:Finset (Fin l→Bool)) (hA:CubeAgree k A)
    (hprod:∀w,w∈A↔∀i,(fun v=>w (emb i v))∈H i)
    (i:ι) : (essSet (H i)).card≤2 := by
  classical
  have hE : ∀j,∃v:V j,Essential (H j) v := fun j=>selector_essential_nonempty (hH j)
  choose d hd using hE
  let B : Finset (Fin l) := ((Finset.univ:Finset ι).erase i).image (fun j=>emb j (d j))
  have hB : B.card=k-1 := by
    unfold B
    rw [Finset.card_image_of_injective _ (pivot_embed_inj emb hinj d),
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,hcard]
  let R : Finset (Finset (Fin l)):= ((Finset.univ.filter (fun s:Fin l=>B⊆run s k)).image (fun s=>run s k))
  have hR : R.card≤2 := near_runs_card_le_two hk hkl B hB
  have hS : ((essSet (H i)).image (fun v=>insert (emb i v) B))⊆R := by
    intro S hS
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hS
    let e:=Function.update d i v
    have he : ∀j,Essential (H j) (e j) := by
      intro j
      by_cases hj:j=i
      · subst j
        simpa [e] using mem_essSet.mp hv
      · simpa [e,Function.update_of_ne hj] using hd j
    obtain ⟨s,hs⟩ := pivot_factor_run hkl hcard emb hinj H hH A hA hprod e he
    have hrun : run s k=insert (emb i v) B := hs.trans (pivot_update_image emb d i v)
    refine Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hrun⟩
    rw [hrun]
    exact Finset.subset_insert _ _
  have hc := Finset.card_le_card hS
  rw [Finset.card_image_of_injective _ (pivot_insert_inj emb hinj d i)] at hc
  exact hc.trans hR

/-- Once an actual cyclic singleton family is a product of complement selectors
on disjoint groups, every factor reduces to one fixed bit on a genuine interval. -/
theorem pivot_factor_face {l k:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {V:ι→Type*} [∀i,Fintype (V i)] [∀i,DecidableEq (V i)]
    (hk:2≤k) (hkl:k≤l) (hcard:Fintype.card ι=k) (emb:∀i,V i→Fin l)
    (hinj:Function.Injective (fun p:Sigma V=>emb p.1 p.2))
    (H:∀i,Finset (V i→Bool)) (hH:∀i,ComplementSelector (H i))
    (A:Finset (Fin l→Bool)) (hA:CubeAgree k A)
    (hprod:∀w,w∈A↔∀i,(fun v=>w (emb i v))∈H i) : IntervalFace k A := by
  classical
  have hs : ∀i,∃v b,∀w:V i→Bool,w∈H i↔w v=b := fun i=>
    selector_small_ess (hH i) (pivot_factor_small_ess hk hkl hcard emb hinj H hH A hA hprod i)
  choose e b hb using hs
  have he : ∀i,Essential (H i) (e i) := by
    intro i
    refine ⟨fun _=>b i,(hb i _).mpr rfl,?_⟩
    intro hf
    have hn := (hb i _).mp hf
    have hfalse : !b i=b i := by simpa [flipWord] using hn
    cases hbi:b i <;> simp [hbi] at hfalse
  obtain ⟨s,hs⟩ := pivot_factor_run hkl hcard emb hinj H hH A hA hprod e he
  let c : Fin l→Bool := extendFactorWords emb (fun i _=>b i) false
  have hc : ∀i,c (emb i (e i))=b i := fun i=>extendFactorWords_on emb hinj _ _ _ _
  refine ⟨s,c,?_⟩
  intro w
  constructor
  · intro hw j hj
    rw [hs] at hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    rw [hc]
    exact (hb i _).mp ((hprod w).mp hw i)
  · intro hw
    apply (hprod w).mpr
    intro i
    apply (hb i _).mpr
    have hm : emb i (e i)∈run s k := by
      rw [hs]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simpa only [hc] using hw _ hm

end FSS1986
