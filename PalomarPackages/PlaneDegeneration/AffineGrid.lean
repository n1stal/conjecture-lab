module
public import AffineParallel
@[expose] public section
namespace PlaneDeg.Plane
open Finset
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) (i : L) (c : P → Fin 3)

lemma forbidden_pair {d:P} {a b k:Fin 3} (hab:a≠b) (hak:a≠k) (hbk:b≠k)
    (h:¬G.allowedColor i c d a) :
    ∃ l∈G.dirLines i d,G.pairPalette i c l b k := by
  classical
  unfold allowedColor at h
  push Not at h
  obtain ⟨l,hl,u,v,huv,hpair,hau,hav⟩:=h
  have hthree : ∀ a b k u v : Fin 3,a≠b → a≠k → b≠k → u≠v → a≠u → a≠v →
      (u=b ∧ v=k) ∨ (u=k ∧ v=b) := by decide
  rcases hthree a b k u v hab hak hbk huv hau hav with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨l,hl,hpair⟩
  · exact ⟨l,hl,hpair.2,hpair.1⟩

lemma allowed_exists (hc:G.rainbowFree (some i) c) {d:P} (hd:d∈G.pts i) :
    ∃ a:Fin 3,G.allowedColor i c d a := by
  classical
  by_contra h
  push Not at h
  obtain ⟨l,hl,hpl⟩:=G.forbidden_pair i c (a:=2) (b:=0) (k:=1) (by decide) (by decide) (by decide) (h 2)
  obtain ⟨m,hm,hpm⟩:=G.forbidden_pair i c (a:=1) (b:=0) (k:=2) (by decide) (by decide) (by decide) (h 1)
  obtain ⟨n,hn,hpn⟩:=G.forbidden_pair i c (a:=0) (b:=1) (k:=2) (by decide) (by decide) (by decide) (h 0)
  exact G.no_three_parallel_palettes i c hc hd hl hm hn (by decide) (by decide) (by decide) hpl hpm hpn

def forcedColor (d:P) (a:Fin 3) : Prop :=
  G.allowedColor i c d a ∧ ∀ b:Fin 3,G.allowedColor i c d b → b=a

noncomputable def colorLines (d:P) (a:Fin 3) : Finset L := by
  classical
  exact (G.dirLines i d).filter (fun l=>G.hasColor i c l a)

lemma mem_colorLines {d:P} {a:Fin 3} {l:L} :
    l∈G.colorLines i c d a ↔ l∈G.dirLines i d ∧ G.hasColor i c l a := by
  classical
  simp [colorLines]

noncomputable def cutPoints (t:L) (R:Finset L) : Finset P := by
  classical
  exact (G.slice (some i) t).filter (fun x=>∃ l∈R,x∈G.slice (some i) l)

lemma mem_cutPoints {t:L} {R:Finset L} {x:P} : x∈G.cutPoints i t R ↔
    x∈G.slice (some i) t ∧ ∃ l∈R,x∈G.slice (some i) l := by
  classical
  simp [cutPoints]

lemma dir_distinct {d e:P} (hd:d∈G.pts i) (he:e∈G.pts i) (hne:d≠e)
    {l t:L} (hl:l∈G.dirLines i d) (ht:t∈G.dirLines i e) : l≠t := by
  intro h
  exact ((G.mem_dirLines i).mp hl).1
    (G.join_unique d e hne l i ((G.mem_dirLines i).mp hl).2
      (h.symm ▸ ((G.mem_dirLines i).mp ht).2) hd he)

lemma cut_card {d e:P} (hd:d∈G.pts i) (he:e∈G.pts i) (hde:d≠e)
    {t:L} (ht:t∈G.dirLines i e) {R:Finset L} (hR:R⊆G.dirLines i d) :
    (G.cutPoints i t R).card=R.card := by
  classical
  have hx : ∀ l:↥R, ∃ x:↥(G.cutPoints i t R), x.val∈G.slice (some i) l.val := by
    intro l
    obtain ⟨x,hxl,hxt⟩:=G.dir_meet i hd he hde (hR l.property) ht
    exact ⟨⟨x,(G.mem_cutPoints i).2 ⟨hxt,l.val,l.property,hxl⟩⟩,hxl⟩
  choose f hf using hx
  have hinj:Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact G.dir_unique i hd (hR a.property) (hR b.property) (hf a) (h.symm ▸ hf b)
  have hsur:Function.Surjective f := by
    intro x
    obtain ⟨hxt,l,hl,hxl⟩:=
      (G.mem_cutPoints i).mp x.property
    have hlt:=G.dir_distinct i hd he hde (hR hl) ht
    refine ⟨⟨l,hl⟩,Subtype.ext ?_⟩
    have hf' := (G.mem_cutPoints i).mp (f ⟨l,hl⟩).property
    exact G.unique_meet hlt (G.slice_pts (hf ⟨l,hl⟩)) (G.slice_pts hf'.1)
      (G.slice_pts hxl) (G.slice_pts hxt)
  have h:=Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsur⟩)
  simpa using h.symm

lemma dir_no_pair {d:P} {a b k:Fin 3} (hab:a≠b) (hak:a≠k) (hbk:b≠k)
    (ha:G.allowedColor i c d a) {l:L} (hl:l∈G.dirLines i d) :
    ¬(G.hasColor i c l b ∧ G.hasColor i c l k) := by
  intro h
  exact (ha l hl b k hbk h).elim hab hak

lemma third_color : ∀ a b k u:Fin 3,a≠b→a≠k→b≠k→u≠b→u≠k→u=a := by
  intro a b k u
  fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases u <;> decide

lemma no_three_forced_colors {d e f:P} (hd:d∈G.pts i) (he:e∈G.pts i) (hf:f∈G.pts i)
    {a b k:Fin 3} (hab:a≠b) (hak:a≠k) (hbk:b≠k)
    (ha:G.forcedColor i c d a) (hb:G.forcedColor i c e b) (hk:G.forcedColor i c f k) :
    False := by
  classical
  have hde:d≠e := fun h=>hab (hb.2 a (h ▸ ha.1))
  have hdf:d≠f := fun h=>hak (hk.2 a (h ▸ ha.1))
  have hef:e≠f := fun h=>hbk (hk.2 b (h ▸ hb.1))
  have hnb:¬G.allowedColor i c d b:=fun h=>hab (ha.2 b h).symm
  have hnk:¬G.allowedColor i c d k:=fun h=>hak (ha.2 k h).symm
  have hna:¬G.allowedColor i c e a:=fun h=>hab (hb.2 a h)
  have hnk':¬G.allowedColor i c e k:=fun h=>hbk (hb.2 k h).symm
  obtain ⟨rC,hrC,hprC⟩:=G.forbidden_pair i c hab.symm hbk hak hnb
  obtain ⟨rB,hrB,hprB⟩:=G.forbidden_pair i c hak.symm hbk.symm hab hnk
  obtain ⟨sC,hsC,hpsC⟩:=G.forbidden_pair i c hab hak hbk hna
  obtain ⟨sA,hsA,hpsA⟩:=G.forbidden_pair i c hak.symm hbk.symm hab hnk'
  let R:=G.colorLines i c d k
  let C:=G.colorLines i c e k
  have hR:R⊆G.dirLines i d:=fun _ h=>(G.mem_colorLines i c).mp h |>.1
  have hC:C⊆G.dirLines i e:=fun _ h=>(G.mem_colorLines i c).mp h |>.1
  have hrc:rC∈R:=(G.mem_colorLines i c).mpr ⟨hrC,hprC.2⟩
  have hsc:sC∈C:=(G.mem_colorLines i c).mpr ⟨hsC,hpsC.2⟩
  have hrb0:¬G.hasColor i c rB k:=fun h=>
    G.dir_no_pair i c hab hak hbk ha.1 hrB ⟨hprB.2,h⟩
  have hsa0:¬G.hasColor i c sA k:=fun h=>
    G.dir_no_pair i c hab.symm hbk hak hb.1 hsA ⟨hpsA.1,h⟩
  -- The RC/CA and RB/CC intersections give both possible opposite excesses.
  obtain ⟨x,hxr,hxs⟩:=G.dir_meet i hd he hde hrC hsA
  obtain ⟨y,hyr,hys⟩:=G.dir_meet i hd he hde hrB hsC
  obtain ⟨tX,htX,hxt⟩:=G.dir_through i hf (G.slice_sub hxr)
  obtain ⟨tY,htY,hyt⟩:=G.dir_through i hf (G.slice_sub hyr)
  have hxR:x∈G.cutPoints i tX R:=(G.mem_cutPoints i).mpr ⟨hxt,rC,hrc,hxr⟩
  have hxC:x∉G.cutPoints i tX C:=by
    intro h
    obtain ⟨_,s,hs,hx'⟩:=(G.mem_cutPoints i).mp h
    have hEq:=G.dir_unique i he hsA (hC hs) hxs hx'
    exact hsa0 ((G.mem_colorLines i c).mp (hEq.symm ▸ hs)).2
  have hyC:y∈G.cutPoints i tY C:=(G.mem_cutPoints i).mpr ⟨hyt,sC,hsc,hys⟩
  have hyR:y∉G.cutPoints i tY R:=by
    intro h
    obtain ⟨_,r,hr,hy'⟩:=(G.mem_cutPoints i).mp h
    have hEq:=G.dir_unique i hd hrB (hR hr) hyr hy'
    exact hrb0 ((G.mem_colorLines i c).mp (hEq.symm ▸ hr)).2
  have hall:∀ u:Fin 3,u≠b → u≠k → u=a := by
    intro u hu hv
    exact third_color a b k u hab hak hbk hu hv
  have hdiffA : ∀ t:L, ∀ z, z∈G.cutPoints i t R → z∉G.cutPoints i t C → c z=a := by
    intro t z hzR hzC
    obtain ⟨hzt,r,hr,hzr⟩:=(G.mem_cutPoints i).mp hzR
    have hnk: c z≠k := by
      intro h
      obtain ⟨s,hs,hzs⟩:=G.dir_through i he (G.slice_sub hzt)
      have hsc:s∈C:=(G.mem_colorLines i c).mpr ⟨hs,z,hzs,h⟩
      exact hzC ((G.mem_cutPoints i).mpr ⟨hzt,s,hsc,hzs⟩)
    have hnb:c z≠b := by
      intro h
      exact G.dir_no_pair i c hab hak hbk ha.1 (hR hr)
        ⟨⟨z,hzr,h⟩,((G.mem_colorLines i c).mp hr).2⟩
    exact hall (c z) hnb hnk
  have hdiffB : ∀ t:L, ∀ z, z∈G.cutPoints i t C → z∉G.cutPoints i t R → c z=b := by
    intro t z hzC hzR
    obtain ⟨hzt,s,hs,hzs⟩:=(G.mem_cutPoints i).mp hzC
    have hnk:c z≠k:=by
      intro h
      obtain ⟨r,hr,hzr⟩:=G.dir_through i hd (G.slice_sub hzt)
      have hrc:r∈R:=(G.mem_colorLines i c).mpr ⟨hr,z,hzr,h⟩
      exact hzR ((G.mem_cutPoints i).mpr ⟨hzt,r,hrc,hzr⟩)
    have hna:c z≠a:=by
      intro h
      exact G.dir_no_pair i c hab.symm hbk hak hb.1 (hC hs)
        ⟨⟨z,hzs,h⟩,((G.mem_colorLines i c).mp hs).2⟩
    exact third_color b a k (c z) hab.symm hbk hak hna hnk
  have hsubX:G.cutPoints i tX C ⊆ G.cutPoints i tX R := by
    intro z hz
    by_contra h
    exact G.dir_no_pair i c hak.symm hbk.symm hab hk.1 htX
      ⟨⟨x,hxt,hdiffA tX x hxR hxC⟩,⟨z,((G.mem_cutPoints i).mp hz).1,hdiffB tX z hz h⟩⟩
  have hsubY:G.cutPoints i tY R ⊆ G.cutPoints i tY C := by
    intro z hz
    by_contra h
    exact G.dir_no_pair i c hak.symm hbk.symm hab hk.1 htY
      ⟨⟨z,((G.mem_cutPoints i).mp hz).1,hdiffA tY z hz h⟩,⟨y,hyt,hdiffB tY y hyC hyR⟩⟩
  have hltX:(G.cutPoints i tX C).card<(G.cutPoints i tX R).card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubX,fun h=>hxC (h.symm ▸ hxR)⟩
  have hltY:(G.cutPoints i tY R).card<(G.cutPoints i tY C).card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubY,fun h=>hyR (h.symm ▸ hyC)⟩
  rw [G.cut_card i he hf hef htX hC,G.cut_card i hd hf hdf htX hR] at hltX
  rw [G.cut_card i hd hf hdf htY hR,G.cut_card i he hf hef htY hC] at hltY
  exact (Nat.lt_asymm hltX hltY)

#print axioms no_three_forced_colors
end PlaneDeg.Plane
