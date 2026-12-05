/- Three actual interval probes and their incompatible literal witness pools.
All geometry is natural endpoint arithmetic. -/
module
public import LicensedIntervalPacking

@[expose] public section
namespace Erdos272Licensed
open Finset Szabo272

private lemma pair_ground_mem {N c x y:ℕ}
    (hx:x∈Icc 1 N)(hy:y∈Icc 1 N)(hxc:x≠c)(hyc:y≠c)(hxy:x≠y):
    ({x,y}:Finset ℕ)∈((Icc 1 N).erase c).powersetCard 2:=by
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_,?_⟩
  ·intro z hz
   have h:z=x ∨ z=y:=by simpa using hz
   rcases h with rfl|rfl
   ·exact Finset.mem_erase.mpr ⟨hxc,hx⟩
   ·exact Finset.mem_erase.mpr ⟨hyc,hy⟩
  ·rw [Finset.card_insert_of_notMem (by simpa using hxy),Finset.card_singleton]

/-- Every cross pair between the guaranteed outer subintervals meets both
outer probes but misses the middle probe. -/
lemma three_probe_cross_lower
    {N c m T q w x₁ z₁ x₂ z₂ x₃ z₃:ℕ}
    (hSum:c+m+T=N)(hw:1≤w)(hq:w≤q)(hqm:q≤m)(htq:T≤m+q)
    (hq4:q+4*w≤T)
    (h₁x:x₁<w)(_h₁z:z₁<w)
    (h₂x:q≤x₂)(h₂x':x₂<q+w)(h₂z:z₂<w)
    (h₃x:T-2*w≤x₃)(h₃x':x₃<T-w):
    (q+1-w)*(T-q-4*w)≤
      ((Qj N c (probeInterval c m x₁ z₁)∩Qj N c (probeInterval c m x₃ z₃))\
        Qj N c (probeInterval c m x₂ z₂)).card:=by
  let L₀:=Icc (c+w) (c+q)
  let R₀:=Icc (c+m+q+2*w+1) (N-2*w)
  let B₁:=probeInterval c m x₁ z₁
  let B₂:=probeInterval c m x₂ z₂
  let B₃:=probeInterval c m x₃ z₃
  let P₁:=Qj N c B₁
  let P₂:=Qj N c B₂
  let P₃:=Qj N c B₃
  let f(p:ℕ×ℕ):Finset ℕ:={p.1,p.2}
  have hLcard:L₀.card=q+1-w:=by dsimp [L₀];rw [Nat.card_Icc];omega
  have hRcard:R₀.card=T-q-4*w:=by dsimp [R₀];rw [Nat.card_Icc];omega
  have hsep (p:ℕ×ℕ)(hp:p∈L₀ ×ˢ R₀):p.1<p.2:=by
    have hxy:=Finset.mem_product.mp hp
    have hx:=Finset.mem_Icc.mp hxy.1
    have hy:=Finset.mem_Icc.mp hxy.2
    omega
  have hm:Set.MapsTo f (↑((L₀ ×ˢ R₀):Finset (ℕ×ℕ)):Set (ℕ×ℕ))
      (↑(((P₁∩P₃)\P₂):Finset (Finset ℕ)):Set (Finset ℕ)):=by
    intro p hp
    have hxy:=Finset.mem_product.mp hp
    have hx:=Finset.mem_Icc.mp hxy.1
    have hy:=Finset.mem_Icc.mp hxy.2
    have hlt:=hsep p hp
    have hxB:p.1∈B₁:=by
      apply Finset.mem_Icc.mpr
      exact ⟨by omega,by omega⟩
    have hyB:p.2∈B₃:=by
      apply Finset.mem_Icc.mpr
      exact ⟨by omega,by omega⟩
    have hxNo:p.1∉B₂:=by
      intro h
      have h':=Finset.mem_Icc.mp h
      omega
    have hyNo:p.2∉B₂:=by
      intro h
      have h':=Finset.mem_Icc.mp h
      omega
    have hground:f p∈((Icc 1 N).erase c).powersetCard 2:=by
      apply pair_ground_mem
      ·exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      ·exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      ·omega
      ·omega
      ·omega
    have hp₁:f p∈P₁:=Finset.mem_filter.mpr ⟨hground,⟨p.1,Finset.mem_inter.mpr
      ⟨by simp [f],hxB⟩⟩⟩
    have hp₃:f p∈P₃:=Finset.mem_filter.mpr ⟨hground,⟨p.2,Finset.mem_inter.mpr
      ⟨by simp [f],hyB⟩⟩⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hp₁,hp₃⟩,?_⟩
    intro hp₂
    obtain ⟨v,hv⟩:=(Finset.mem_filter.mp hp₂).2
    have hv':v=p.1 ∨ v=p.2:=by simpa [f] using (Finset.mem_inter.mp hv).1
    rcases hv' with rfl|rfl
    ·exact hxNo (Finset.mem_inter.mp hv).2
    ·exact hyNo (Finset.mem_inter.mp hv).2
  have hi:Set.InjOn f (↑((L₀ ×ˢ R₀):Finset (ℕ×ℕ)):Set (ℕ×ℕ)):=by
    intro p hp r hr he
    have hpsep:=hsep p hp
    have hrsep:=hsep r hr
    have hp1:p.1∈f p:=by simp [f]
    have hp2:p.2∈f p:=by simp [f]
    rw [he] at hp1 hp2
    have h1:p.1=r.1 ∨ p.1=r.2:=by simpa [f] using hp1
    have h2:p.2=r.1 ∨ p.2=r.2:=by simpa [f] using hp2
    exact Prod.ext (by omega) (by omega)
  have hcard:=Finset.card_le_card_of_injOn f hm hi
  rw [Finset.card_product,hLcard,hRcard] at hcard
  exact hcard

/-- Only the small exterior and the possible inter-probe gap remain
outside the union of the two actual outer probes. -/
lemma outer_probe_complement
    {N c m T w x₁ z₁ x₃ z₃:ℕ}
    (hSum:c+m+T=N)(h2w:2*w≤T)
    (h₁x:x₁<w)(h₃x:T-2*w≤x₃)(h₃x':x₃<T-w):
    ((Icc 1 N)\(probeInterval c m x₁ z₁∪probeInterval c m x₃ z₃)).card
       ≤c+3*w+(T-m):=by
  let B₁:=probeInterval c m x₁ z₁
  let B₃:=probeInterval c m x₃ z₃
  let E₁:=Icc 1 (c+w-1)
  let E₂:=Icc (c+m+1) (c+T)
  let E₃:=Icc (N-2*w+1) N
  have hsub:(Icc 1 N)\(B₁∪B₃)⊆E₁∪E₂∪E₃:=by
    intro v hv
    have hvg:=Finset.mem_Icc.mp (Finset.mem_sdiff.mp hv).1
    have hv₁:v∉B₁:=fun h=>(Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h)
    have hv₃:v∉B₃:=fun h=>(Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h)
    by_cases hleft:v<c+w
    ·exact Finset.mem_union_left _ (Finset.mem_union_left _
       (Finset.mem_Icc.mpr ⟨hvg.1,by omega⟩))
    ·by_cases hright:N-2*w<v
     ·exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,hvg.2⟩)
     ·have hl:c+m<v:=by
        by_contra h
        exact hv₁ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      have hr:v≤c+T:=by
        by_contra h
        exact hv₃ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_Icc.mpr ⟨by omega,hr⟩))
  have hcard:=Finset.card_le_card hsub
  have hunion₁:=Finset.card_union_le E₁ E₂
  have hunion₂:=Finset.card_union_le (E₁∪E₂) E₃
  have hE₁:E₁.card≤c+w:=by dsimp [E₁];rw [Nat.card_Icc];omega
  have hE₂:E₂.card=T-m:=by dsimp [E₂];rw [Nat.card_Icc];omega
  have hE₃:E₃.card≤2*w:=by dsimp [E₃];rw [Nat.card_Icc];omega
  change ((Icc 1 N)\(B₁∪B₃)).card ≤ c+3*w+(T-m)
  omega

lemma middle_only_pairs_upper {N c:ℕ}{B₁ B₂ B₃:Finset ℕ}:
    ( (Qj N c B₂\(Qj N c B₁∪Qj N c B₃)).card:ℝ)≤
      (((Icc 1 N)\(B₁∪B₃)).card:ℝ)^2/2:=by
  let E:=(Icc 1 N)\(B₁∪B₃)
  let R:=Qj N c B₂\(Qj N c B₁∪Qj N c B₃)
  have hsub:R⊆E.powersetCard 2:=by
    intro e he
    have hB₂: e∈Qj N c B₂:=(Finset.mem_sdiff.mp he).1
    have hpair: e∈((Icc 1 N).erase c).powersetCard 2:=(Finset.mem_filter.mp hB₂).1
    obtain ⟨hes,hec⟩:=Finset.mem_powersetCard.mp hpair
    refine Finset.mem_powersetCard.mpr ⟨?_,hec⟩
    intro x hx
    have hg:x∈Icc 1 N:=(Finset.mem_erase.mp (hes hx)).2
    refine Finset.mem_sdiff.mpr ⟨hg,?_⟩
    intro h
    rcases Finset.mem_union.mp h with h₁|h₃
    ·have he₁:e∈Qj N c B₁:=Finset.mem_filter.mpr ⟨hpair,
       ⟨x,Finset.mem_inter.mpr ⟨hx,h₁⟩⟩⟩
     exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ he₁)
    ·have he₃:e∈Qj N c B₃:=Finset.mem_filter.mpr ⟨hpair,
       ⟨x,Finset.mem_inter.mpr ⟨hx,h₃⟩⟩⟩
     exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ he₃)
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_powersetCard] at hcard
  have hNat:2*E.card.choose 2≤E.card^2:=by
    rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self E.card).two_dvd,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hh:2*(R.card:ℝ)≤(E.card:ℝ)^2:=by
    exact_mod_cast (le_trans (Nat.mul_le_mul_left 2 hcard) hNat)
  linarith only [hh]

#print axioms three_probe_cross_lower
#print axioms outer_probe_complement
#print axioms middle_only_pairs_upper
end Erdos272Licensed
