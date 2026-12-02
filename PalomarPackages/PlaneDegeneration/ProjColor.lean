module
public import Model
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace PlaneDeg.Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L)
variable (c : P → Fin 3)

def lineColors (l : L) (i : Fin 3) : Finset P := (G.pts l).filter (fun x => c x = i)

private lemma rf (hc : G.rainbowFree none c) {l:L} {x y z:P}
    (hx:x∈G.pts l) (hy:y∈G.pts l) (hz:z∈G.pts l) :
    c x=c y ∨ c x=c z ∨ c y=c z := by
  apply hc l (by simp [active]) x _ y _ z _
  all_goals simp_all [slice,visible]

private lemma meet_eq {l m:L} (hlm:l≠m) {x y:P} (hx:x∈G.pts l) (hx':x∈G.pts m)
    (hy:y∈G.pts l) (hy':y∈G.pts m) : x=y := by
  by_contra h
  exact hlm (G.join_unique x y h l m hx hy hx' hy')

private lemma line_pair_color (hc : G.rainbowFree none c) (hu:G.usesAll none c)
    (l:L) : ∃ i j:Fin 3, i≠j ∧ (G.lineColors c l i).Nonempty ∧
      (G.lineColors c l j).Nonempty ∧ ∀ x ∈ G.pts l, c x=i ∨ c x=j := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [G.line_card]; omega : 0<(G.pts l).card)
  by_cases h : ∃ y∈G.pts l, c y≠c x
  · obtain ⟨y,hy,hn⟩ := h
    exact ⟨c x,c y,Ne.symm hn,⟨x,by simp [lineColors,hx]⟩,
      ⟨y,by simp [lineColors,hy]⟩,fun z hz => by
        rcases G.rf c hc hx hy hz with h'|h'|h'
        · exact (hn h'.symm).elim
        · exact Or.inl h'.symm
        · exact Or.inr h'.symm⟩
  · push Not at h
    have hi : ∃ j k:Fin 3, j≠k ∧ j≠c x ∧ k≠c x := by
      generalize c x = i
      fin_cases i <;> decide
    obtain ⟨j,k,hjk,hji,hki⟩ := hi
    obtain ⟨a,_,ha⟩ := hu j
    obtain ⟨b,_,hb⟩ := hu k
    have han : a∉G.pts l := fun haz => hji (ha.symm.trans (h a haz))
    have hab : a≠b := by intro he; exact hjk (ha.symm.trans (he ▸ hb))
    obtain ⟨m,ham,hbm⟩ := G.join_exists a b hab
    have hml : m≠l := fun he => han (he ▸ ham)
    obtain ⟨z,hzm,hzl⟩ := G.meet_exists m l hml
    have hz := h z hzl
    have hr := G.rf c hc ham hbm hzm
    rw [ha,hb,hz] at hr
    exact (hr.elim hjk (fun h' => h'.elim hji hki)).elim

private lemma palette_from_pair (hc:G.rainbowFree none c)
    {l:L} {i j:Fin 3} (hij:i≠j)
    (hi:(G.lineColors c l i).Nonempty) (hj:(G.lineColors c l j).Nonempty) :
    ∀ x∈G.pts l,c x=i ∨ c x=j := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  simp only [lineColors,Finset.mem_filter] at ha hb
  intro x hx
  have h := G.rf c hc ha.1 hb.1 hx
  rw [ha.2,hb.2] at h
  rcases h with h|h|h
  · exact (hij h).elim
  · exact Or.inl h.symm
  · exact Or.inr h.symm

private lemma palette_card {l:L} {i j:Fin 3} (hij:i≠j)
    (h : ∀ x∈G.pts l,c x=i ∨ c x=j) :
    (G.lineColors c l i).card+(G.lineColors c l j).card=G.q+1 := by
  have he : G.lineColors c l i ∪ G.lineColors c l j = G.pts l := by
    ext x; simp only [lineColors,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun hx => hx.elim And.left And.left,fun hx => (h x hx).imp (And.intro hx) (And.intro hx)⟩
  have hd : Disjoint (G.lineColors c l i) (G.lineColors c l j) := by
    rw [Finset.disjoint_left]; simp only [lineColors,Finset.mem_filter]
    intro x hx hy; exact hij (hx.2.symm.trans hy.2)
  rw [← Finset.card_union_of_disjoint hd,he,G.line_card]

private lemma singleton_line_shape (hc:G.rainbowFree none c) (hu:G.usesAll none c)
    {l:L} {i j:Fin 3} (hij:i≠j) {x:P}
    (_hx:x∈G.pts l) (hxi:c x=i)
    (hs:∀ y∈G.pts l,c y=i → y=x)
    (hpal:∀ y∈G.pts l,c y=i ∨ c y=j) : G.colorShape none c := by
  classical
  by_cases h : ∀ y:P,c y=i → y=x
  · left
    refine ⟨x,by simp [visible],?_⟩
    ext y
    simp only [colorClass,visible,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_singleton,hxi]
    exact ⟨h y,fun he => he ▸ hxi⟩
  · push Not at h
    obtain ⟨r,hri,hrx⟩ := h
    have hrl : r∉G.pts l := fun hr => hrx (hs r hr hri)
    have hthird : ∃ k:Fin 3,k≠i ∧ k≠j := by
      fin_cases i <;> fin_cases j <;> simp_all
      all_goals decide
    obtain ⟨k,hki,hkj⟩ := hthird
    obtain ⟨b,_,hbk⟩ := hu k
    have hrb : r≠b := by intro he; exact hki (hbk.symm.trans (he ▸ hri))
    obtain ⟨m,hrm,hbm⟩ := G.join_exists r b hrb
    have hml : m≠l := fun he => hrl (he ▸ hrm)
    obtain ⟨z,hzm,hzl⟩ := G.meet_exists m l hml
    have hz : c z=i := by
      rcases G.rf c hc hrm hbm hzm with h'|h'|h'
      · exact (hki (hbk.symm.trans (h'.symm.trans hri))).elim
      · exact h'.symm.trans hri
      · rcases hpal z hzl with h''|h''
        · exact h''
        · exact (hkj (hbk.symm.trans (h'.trans h''))).elim
    have hzx := hs z hzl hz
    have hxm : x∈G.pts m := hzx ▸ hzm
    have hnonj : ∀ y∈G.pts m,c y≠j := by
      intro y hy h'
      rcases G.rf c hc hrm hbm hy with hh|hh|hh
      · exact hki (hbk.symm.trans (hh.symm.trans hri))
      · exact hij (hri.symm.trans (hh.trans h'))
      · exact hkj (hbk.symm.trans (hh.trans h'))
    have hblue : ∀ y:P,c y=k → y∈G.pts m := by
      intro y hy
      have hry : r≠y := by intro he; exact hki (hy.symm.trans (he ▸ hri))
      obtain ⟨a,hra,hya⟩ := G.join_exists r y hry
      have hal : a≠l := fun he => hrl (he ▸ hra)
      obtain ⟨w,hwa,hwl⟩ := G.meet_exists a l hal
      have hwi : c w=i := by
        rcases G.rf c hc hra hya hwa with hh|hh|hh
        · exact (hki (hy.symm.trans (hh.symm.trans hri))).elim
        · exact hh.symm.trans hri
        · rcases hpal w hwl with h'|h'
          · exact h'
          · exact (hkj (hy.symm.trans (hh.trans h'))).elim
      have hxa : x∈G.pts a := (hs w hwl hwi) ▸ hwa
      exact (G.join_unique r x hrx a m hra hxa hrm hxm) ▸ hya
    have hred : ∀ y:P,c y=i → y∈G.pts m := by
      intro y hy
      by_cases hyx:y=x
      · exact hyx ▸ hxm
      have hyl:y∉G.pts l := fun hh => hyx (hs y hh hy)
      have hyb:y≠b := by intro he; exact hki (hbk.symm.trans (he ▸ hy))
      obtain ⟨a,hya,hba⟩ := G.join_exists y b hyb
      have hal:a≠l := fun he => hyl (he ▸ hya)
      obtain ⟨w,hwa,hwl⟩ := G.meet_exists a l hal
      have hwi:c w=i := by
        rcases G.rf c hc hya hba hwa with hh|hh|hh
        · exact (hki (hbk.symm.trans (hh.symm.trans hy))).elim
        · exact hh.symm.trans hy
        · rcases hpal w hwl with h'|h'
          · exact h'
          · exact (hkj (hbk.symm.trans (hh.trans h'))).elim
      have hxa:x∈G.pts a := (hs w hwl hwi) ▸ hwa
      have hbx:b≠x := by intro he; exact hki (hbk.symm.trans (he ▸ hxi))
      exact (G.join_unique b x hbx a m hba hxa hbm hxm) ▸ hya
    right
    refine ⟨m,by simp [active],j,?_⟩
    ext y
    simp only [colorClass,visible,slice,Finset.inter_univ,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_sdiff]
    constructor
    · exact fun hy hm => hnonj y hm hy
    · intro hy
      have hall : ∀ a b d e:Fin 3,a≠b → d≠a → d≠b → e=a ∨ e=b ∨ e=d := by
        decide
      have hh := hall i j k (c y) hij hki hkj
      rcases hh with hh|hh|hh
      · exact (hy (hred y hh)).elim
      · exact hh
      · exact (hy (hblue y hh)).elim

private lemma pair_line (hu:G.usesAll none c) {i j:Fin 3} (hij:i≠j) :
    ∃ l:L,(G.lineColors c l i).Nonempty ∧ (G.lineColors c l j).Nonempty := by
  obtain ⟨x,_,hxi⟩ := hu i
  obtain ⟨y,_,hyj⟩ := hu j
  have hn : x≠y := by intro h; exact hij (hxi.symm.trans (h ▸ hyj))
  obtain ⟨l,hxl,hyl⟩ := G.join_exists x y hn
  exact ⟨l,⟨x,by simp [lineColors,hxl,hxi]⟩,⟨y,by simp [lineColors,hyl,hyj]⟩⟩

private lemma projection_card_le (hc:G.rainbowFree none c)
    (hbig:∀ l i, (G.lineColors c l i).Nonempty → 2≤(G.lineColors c l i).card)
    {l m:L} {i j k:Fin 3} (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (hli:(G.lineColors c l i).Nonempty) (hlj:(G.lineColors c l j).Nonempty)
    (hmi:(G.lineColors c m i).Nonempty) (hmk:(G.lineColors c m k).Nonempty) :
    (G.lineColors c l i).card ≤ (G.lineColors c m i).card := by
  classical
  have hpl := G.palette_from_pair c hc hij hli hlj
  have hpm := G.palette_from_pair c hc hik hmi hmk
  obtain ⟨a,ha⟩ := hlj
  obtain ⟨b,hb⟩ := hmk
  simp only [lineColors,Finset.mem_filter] at ha hb
  have ham : a∉G.pts m := by
    intro h
    rcases hpm a h with h|h
    · exact hij (h.symm.trans ha.2)
    · exact hjk (ha.2.symm.trans h)
  have hbl : b∉G.pts l := by
    intro h
    rcases hpl b h with h|h
    · exact hik (h.symm.trans hb.2)
    · exact hjk (h.symm.trans hb.2)
  have hab : a≠b := fun he => ham (he ▸ hb.1)
  obtain ⟨n,han,hbn⟩ := G.join_exists a b hab
  have hnj : (G.lineColors c n j).Nonempty := ⟨a,by simp [lineColors,han,ha.2]⟩
  have hcard : 1<(G.lineColors c n j).card := hbig n j hnj
  obtain ⟨g,hg,hga⟩ := Finset.exists_mem_ne hcard a
  simp only [lineColors,Finset.mem_filter] at hg
  have hgm : g∉G.pts m := by
    intro h
    rcases hpm g h with h|h
    · exact hij (h.symm.trans hg.2)
    · exact hjk (hg.2.symm.trans h)
  have hnl : n≠l := fun he => hbl (he ▸ hbn)
  have hgl : g∉G.pts l := fun h => hga (G.meet_eq hnl hg.1 h han ha.1)
  have hex : ∀ x : ↥(G.lineColors c l i), ∃ y : ↥(G.lineColors c m i), ∃ p : L,
      x.val∈G.pts p ∧ g∈G.pts p ∧ y.val∈G.pts p := by
    intro x
    have hx := x.property
    simp only [lineColors,Finset.mem_filter] at hx
    have hxg : x.val≠g := by intro h; exact hgl (h ▸ hx.1)
    obtain ⟨p,hxp,hgp⟩ := G.join_exists x.val g hxg
    have hpn : p≠m := fun h => hgm (h ▸ hgp)
    obtain ⟨y,hyp,hym⟩ := G.meet_exists p m hpn
    have hy : c y=i := by
      have hr := G.rf c hc hxp hgp hyp
      rw [hx.2,hg.2] at hr
      rcases hr with hr|hr|hr
      · exact (hij hr).elim
      · exact hr.symm
      · rcases hpm y hym with hh|hh
        · exact hh
        · exact (hjk (hr.trans hh)).elim
    exact ⟨⟨y,by simp [lineColors,hym,hy]⟩,p,hxp,hgp,hyp⟩
  choose f p hp hpg hpf using hex
  have hinj : Function.Injective f := by
    intro x y hxy
    have hgf : g≠(f x).val := by
      intro he
      exact hgm (he.symm ▸ (Finset.mem_filter.mp (f x).property).1)
    have hpy : (f x).val∈G.pts (p y) := hxy.symm ▸ hpf y
    have hpq := G.join_unique g (f x).val hgf (p x) (p y) (hpg x) (hpf x) (hpg y) hpy
    have hpn : p x≠l := fun he => hgl (he ▸ hpg x)
    apply Subtype.ext
    exact G.meet_eq hpn (hp x) (Finset.mem_filter.mp x.property).1
      (hpq.symm ▸ hp y) (Finset.mem_filter.mp y.property).1
  simpa using Fintype.card_le_of_injective f hinj

private lemma projection_card_eq (hc:G.rainbowFree none c)
    (hbig:∀ l i, (G.lineColors c l i).Nonempty → 2≤(G.lineColors c l i).card)
    {l m:L} {i j k:Fin 3} (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (hli:(G.lineColors c l i).Nonempty) (hlj:(G.lineColors c l j).Nonempty)
    (hmi:(G.lineColors c m i).Nonempty) (hmk:(G.lineColors c m k).Nonempty) :
    (G.lineColors c l i).card = (G.lineColors c m i).card :=
  le_antisymm (G.projection_card_le c hc hbig hij hik hjk hli hlj hmi hmk)
    (G.projection_card_le c hc hbig hik hij hjk.symm hmi hmk hli hlj)

private lemma same_color_count (hc:G.rainbowFree none c) (hu:G.usesAll none c)
    (hbig:∀ l i, (G.lineColors c l i).Nonempty → 2≤(G.lineColors c l i).card)
    {l m:L} {i:Fin 3}
    (hli:(G.lineColors c l i).Nonempty) (hmi:(G.lineColors c m i).Nonempty) :
    (G.lineColors c l i).card = (G.lineColors c m i).card := by
  have other : ∀ a:L,(G.lineColors c a i).Nonempty →
      ∃ j:Fin 3,j≠i ∧ (G.lineColors c a j).Nonempty := by
    intro a hi
    obtain ⟨j,k,hjk,hj,hk,_⟩ := G.line_pair_color c hc hu a
    by_cases he : j=i
    · exact ⟨k,by simpa [he] using hjk.symm,hk⟩
    · exact ⟨j,he,hj⟩
  obtain ⟨j,hji,hlj⟩ := other l hli
  obtain ⟨k,hki,hmk⟩ := other m hmi
  by_cases hjk:j=k
  · subst k
    have he : ∀ a b:Fin 3,a≠b → ∃ d:Fin 3,d≠a ∧ d≠b := by decide
    obtain ⟨k,hki,hkj⟩ := he i j hji.symm
    obtain ⟨n,hni,hnk⟩ := G.pair_line c hu hki.symm
    exact (G.projection_card_eq c hc hbig hji.symm hki.symm hkj.symm hli hlj hni hnk).trans
      (G.projection_card_eq c hc hbig hji.symm hki.symm hkj.symm hmi hmk hni hnk).symm
  · exact G.projection_card_eq c hc hbig hji.symm hki.symm hjk hli hlj hmi hmk

private lemma half_line_count (hc:G.rainbowFree none c) (hu:G.usesAll none c)
    (hbig:∀ l i, (G.lineColors c l i).Nonempty → 2≤(G.lineColors c l i).card)
    {l:L} {i:Fin 3} (hi:(G.lineColors c l i).Nonempty) :
    2*(G.lineColors c l i).card = G.q+1 := by
  obtain ⟨j,k,hjk,hj,hk,_⟩ := G.line_pair_color c hc hu l
  have hex : ∃ j:Fin 3,j≠i ∧ (G.lineColors c l j).Nonempty := by
    by_cases he:j=i
    · exact ⟨k,by simpa [he] using hjk.symm,hk⟩
    · exact ⟨j,he,hj⟩
  obtain ⟨a,hai,ha⟩ := hex
  have he : ∀ a b:Fin 3,a≠b → ∃ d:Fin 3,d≠a ∧ d≠b := by decide
  obtain ⟨b,hbi,hba⟩ := he i a hai.symm
  obtain ⟨m,hmi,hmb⟩ := G.pair_line c hu hbi.symm
  obtain ⟨n,hna,hnb⟩ := G.pair_line c hu hba.symm
  have h1 := G.palette_card c hai.symm (G.palette_from_pair c hc hai.symm hi ha)
  have h2 := G.palette_card c hbi.symm (G.palette_from_pair c hc hbi.symm hmi hmb)
  have h3 := G.palette_card c hba.symm (G.palette_from_pair c hc hba.symm hna hnb)
  rw [← G.same_color_count c hc hu hbig hi hmi] at h2
  rw [← G.same_color_count c hc hu hbig ha hna, ← G.same_color_count c hc hu hbig hmb hnb] at h3
  omega

private lemma global_class_count (hc:G.rainbowFree none c) (hu:G.usesAll none c)
    (hbig:∀ l i, (G.lineColors c l i).Nonempty → 2≤(G.lineColors c l i).card)
    (i:Fin 3) : 2*(G.colorClass none c i).card=G.q^2+1 := by
  classical
  obtain ⟨x,_,hxi⟩ := hu i
  let A := Finset.univ.filter (fun l:L => x∈G.pts l)
  let T := fun l:L => (G.lineColors c l i).erase x
  have hA : A.card=G.q+1 := G.through_card x
  have hT : ∀ l∈A,2*(T l).card=G.q-1 := by
    intro l hl
    have hx : x∈G.pts l := (Finset.mem_filter.mp hl).2
    have hxi' : x∈G.lineColors c l i := by simp [lineColors,hx,hxi]
    have hhalf := G.half_line_count c hc hu hbig ⟨x,hxi'⟩
    have hcard := Finset.card_erase_add_one hxi'
    change 2*((G.lineColors c l i).erase x).card=G.q-1
    omega
  have hdis : (A:Set L).PairwiseDisjoint T := by
    intro l hl m hm hne
    have hxl : x∈G.pts l := (Finset.mem_filter.mp hl).2
    have hxm : x∈G.pts m := (Finset.mem_filter.mp hm).2
    change Disjoint (T l) (T m)
    rw [Finset.disjoint_left]
    intro y hy hy'
    change y∈(G.lineColors c l i).erase x at hy
    change y∈(G.lineColors c m i).erase x at hy'
    have hne' := (Finset.mem_erase.mp hy).1
    have hyl := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).1
    have hym := (Finset.mem_filter.mp (Finset.mem_erase.mp hy').2).1
    exact hne' (G.meet_eq hne hyl hym hxl hxm)
  have he : A.biUnion T = (G.colorClass none c i).erase x := by
    ext y
    simp only [Finset.mem_biUnion,Finset.mem_erase,colorClass,visible,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨l,_,hy⟩
      exact ⟨(Finset.mem_erase.mp hy).1,(Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2⟩
    · rintro ⟨hyx,hy⟩
      obtain ⟨l,hyl,hxl⟩ := G.join_exists y x hyx
      exact ⟨l,by simp [A,hxl],by simp [T,lineColors,hyx,hyl,hy]⟩
  have hxs : x∈G.colorClass none c i := by simp [colorClass,visible,hxi]
  have hcard := Finset.card_erase_add_one hxs
  rw [← he,Finset.card_biUnion hdis] at hcard
  have hsum : 2*(∑ l∈A,(T l).card)=(G.q+1)*(G.q-1) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ l∈A,(G.q-1) := Finset.sum_congr rfl hT
      _ = _ := by simp [hA]
  have hq := G.q_ge
  have hsub : G.q-1+1=G.q := Nat.sub_add_cancel (by omega)
  nlinarith

theorem projective_color_shape (hc:G.rainbowFree none c) (hu:G.usesAll none c) :
    G.colorShape none c := by
  classical
  by_cases h : ∃ l i,(G.lineColors c l i).card=1
  · obtain ⟨l,i,hi⟩ := h
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hi
    have hxi : x∈G.lineColors c l i := by simp [hx]
    simp only [lineColors,Finset.mem_filter] at hxi
    obtain ⟨j,k,hjk,hj,hk,_⟩ := G.line_pair_color c hc hu l
    have hex : ∃ j:Fin 3,j≠i ∧ (G.lineColors c l j).Nonempty := by
      by_cases he:j=i
      · exact ⟨k,by simpa [he] using hjk.symm,hk⟩
      · exact ⟨j,he,hj⟩
    obtain ⟨j,hji,hj⟩ := hex
    have hit : (G.lineColors c l i).Nonempty := ⟨x,by simp [hx]⟩
    apply G.singleton_line_shape c hc hu hji.symm hxi.1 hxi.2
    · intro y hy hyi
      have hh : y∈G.lineColors c l i := by simp [lineColors,hy,hyi]
      simpa [hx] using hh
    · exact G.palette_from_pair c hc hji.symm hit hj
  · have hbig : ∀ l i,(G.lineColors c l i).Nonempty → 2≤(G.lineColors c l i).card := by
      intro l i hi
      have hp := Finset.card_pos.mpr hi
      have hn : (G.lineColors c l i).card≠1 := fun he => h ⟨l,i,he⟩
      omega
    have hdis : ((Finset.univ : Finset (Fin 3)):Set (Fin 3)).PairwiseDisjoint
        (G.colorClass none c) := by
      intro i _ j _ hne
      change Disjoint (G.colorClass none c i) (G.colorClass none c j)
      rw [Finset.disjoint_left]
      intro x hi hj
      simp only [colorClass,visible,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
      exact hne (hi.symm.trans hj)
    have he : (Finset.univ : Finset (Fin 3)).biUnion (G.colorClass none c)=Finset.univ := by
      ext x
      simp [colorClass,visible,Finset.mem_biUnion]
    have ht := Finset.card_biUnion hdis
    rw [he,Finset.card_univ,G.point_card] at ht
    have hsum : 2*(∑ i:Fin 3,(G.colorClass none c i).card)=3*(G.q^2+1) := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ _i:Fin 3,(G.q^2+1) := Finset.sum_congr rfl
          (fun i _ => G.global_class_count c hc hu hbig i)
        _ = _ := by simp
    rw [← ht] at hsum
    have hq := G.q_ge
    have hh : G.q*G.q ≥ 2*G.q := Nat.mul_le_mul_right G.q hq
    nlinarith

#print axioms projective_color_shape
end PlaneDeg.Plane
