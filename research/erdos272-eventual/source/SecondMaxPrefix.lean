/- Actual AP prefix/spanning lemmas for the exact dense interval endgame.
Independent module. -/
module
public import SecondMaxQuarter

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior
open scoped Classical

/-- Keep the actual points at most b. -/
def rowPrefix (S:Finset ℕ)(b:ℕ):Finset ℕ := S.filter (fun x=>x≤b)

lemma rowPrefix_subset (S:Finset ℕ)(b:ℕ) : rowPrefix S b⊆S := Finset.filter_subset _ _

lemma rowPrefix_mono {S T:Finset ℕ}(h:S⊆T)(b:ℕ) : rowPrefix S b⊆rowPrefix T b := by
  intro x hx
  obtain ⟨hxS,hxb⟩:=Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨h hxS,hxb⟩

/-- A nonempty terminally truncated actual AP remains an actual AP. -/
lemma rowPrefix_isAP {S:Finset ℕ}{b:ℕ}
    (hAP:∃l:ℕ∞,(S:Set ℕ).IsAPOfLength l)(hne:(rowPrefix S b).Nonempty) :
    ∃l:ℕ∞,(rowPrefix S b:Set ℕ).IsAPOfLength l := by
  classical
  let T:=rowPrefix S b
  have hneT:T.Nonempty:=hne
  by_cases htwo:2≤T.card
  · let x:=T.min' hneT
    let y:=T.max' hneT
    have hxT:x∈T:=Finset.min'_mem _ _
    have hyT:y∈T:=Finset.max'_mem _ _
    have hxy:x≤y:=Finset.min'_le _ _ hyT
    have hxyne:x≠y:=by
      intro he
      have hs:T⊆{x}:=by
        intro z hz
        have hlo:=Finset.min'_le T z hz
        have hhi:=Finset.le_max' T z hz
        change x≤z at hlo
        change z≤y at hhi
        exact Finset.mem_singleton.mpr (by omega)
      have hc:=Finset.card_le_card hs
      simp at hc
      omega
    have hxb : x∈S := rowPrefix_subset S b hxT
    have hyb : y∈S := rowPrefix_subset S b hyT
    obtain ⟨d,hd,_hdiv,hclip,_hgrid⟩:=actual_AP_clip hxb hyb hxyne hAP
    have he : traceAt S x y=T:=by
      ext z
      constructor
      · intro hz
        obtain ⟨hzS,hzI⟩:=Finset.mem_inter.mp hz
        have hzy: z≤y:=by simpa [max_eq_right hxy] using (Finset.mem_Icc.mp hzI).2
        exact Finset.mem_filter.mpr ⟨hzS,hzy.trans (Finset.mem_filter.mp hyT).2⟩
      · intro hz
        have hlo:=Finset.min'_le T z hz
        have hhi:=Finset.le_max' T z hz
        exact Finset.mem_inter.mpr ⟨rowPrefix_subset S b hz,
          Finset.mem_Icc.mpr ⟨by simpa [min_eq_left hxy] using hlo,by simpa [max_eq_right hxy] using hhi⟩⟩
    rw [he] at hclip
    change ∃l:ℕ∞,(T:Set ℕ).IsAPOfLength l
    rw [hclip]
    exact apTrace_isAP hd
  · obtain ⟨l,_hl,hAP⟩:=nonempty_small_isAP hneT (by omega: T.card≤2)
    exact ⟨l,hAP⟩

/-- Private pair of a prefix lifts to a genuine private pair of the whole
row: any AP covering the pair in the whole row could be truncated. -/
lemma rowPrefix_witness_lift {S Q:Finset ℕ}{c b:ℕ}
    (hcb:c≤b)(hQ:IsWitnessPair (rowPrefix S b) c Q) : IsWitnessPair S c Q := by
  refine ⟨hQ.1,?_,?_⟩
  · intro x hx
    have hxp:=Finset.mem_erase.mp (hQ.2.1 hx)
    exact Finset.mem_erase.mpr ⟨hxp.1,rowPrefix_subset S b hxp.2⟩
  · rintro ⟨U,hUS,hAP,htriple⟩
    have hcU:c∈U:=htriple (Finset.mem_insert_self _ _)
    have hn:(rowPrefix U b).Nonempty:=⟨c,Finset.mem_filter.mpr ⟨hcU,hcb⟩⟩
    apply hQ.2.2
    refine ⟨rowPrefix U b,rowPrefix_mono hUS b,rowPrefix_isAP hAP hn,?_⟩
    intro x hx
    refine Finset.mem_filter.mpr ⟨htriple hx,?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hcb
    · exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hQ.2.1 hx)).2).2

lemma charged_pair_core_disjoint {a b u0 v0:ℕ}{J:Finset (Finset ℕ)}
    (hv0:0<v0) {Q:Finset ℕ}(hQ:Q∈chargedInteriorPairs a b u0 v0 J) :
    Disjoint Q (Icc a b) := by
  obtain ⟨u,v,_hu,hua,hbv,_hvv,_hJ,rfl⟩:=chargedInteriorPairs_spec hv0 hQ
  rw [Finset.disjoint_left]
  intro x hx hI
  obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp hI
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl <;> omega

/-- If every private pair is an actual charged interior pair, a core/high
pair necessarily has an actual AP cover; no approximation to a hull. -/
lemma allH_core_high_cover {S:Finset ℕ}{c a b u0 v0:ℕ}{J:Finset (Finset ℕ)}
    (hca:c<a)(hab:a≤b)(hv0:0<v0)
    (hAll:∀Q,IsWitnessPair S c Q→Q∈chargedInteriorPairs a b u0 v0 J)
    {p z:ℕ}(hp:p∈S)(hpI:p∈Icc a b)(hz:z∈S)(hbz:b<z) :
    HasAPCover S {c,p,z} := by
  classical
  obtain ⟨hap,hpb⟩:=Finset.mem_Icc.mp hpI
  by_contra hno
  have hW:IsWitnessPair S c {p,z}:=by
    refine ⟨by simp [show p≠z by omega],?_,hno⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_erase.mpr ⟨by omega,hp⟩
    · exact Finset.mem_erase.mpr ⟨by omega,hz⟩
  exact Finset.disjoint_left.mp (charged_pair_core_disjoint hv0 (hAll _ hW)) (by simp) hpI

/-- Convert the true AP covering the center, core point and high point into
its full grid between the center and the high anchor. -/
lemma allH_core_high_grid {S:Finset ℕ}{c a b u0 v0:ℕ}{J:Finset (Finset ℕ)}
    (hca:c<a)(hab:a≤b)(hv0:0<v0)
    (hAll:∀Q,IsWitnessPair S c Q→Q∈chargedInteriorPairs a b u0 v0 J)
    {p z:ℕ}(hp:p∈S)(hpI:p∈Icc a b)(hz:z∈S)(hbz:b<z) :
    ∃e:ℕ,0<e ∧ e∣(z-c) ∧ e∣(p-c) ∧ apTrace c z e⊆S := by
  obtain ⟨U,hUS,hUAP,htriple⟩:=allH_core_high_cover hca hab hv0 hAll hp hpI hz hbz
  have hcz:c<z:=by omega
  have hcp:c<p:=hca.trans_le (Finset.mem_Icc.mp hpI).1
  have hcU:c∈U:=htriple (by simp)
  have hpU:p∈U:=htriple (by simp)
  have hzU:z∈U:=htriple (by simp)
  obtain ⟨e,he,hez,hclip,hgrid⟩:=actual_AP_clip hcU hzU hcz.ne hUAP
  refine ⟨e,he,by simpa [trace_dist hcz.le] using hez,
    by simpa [trace_dist hcp.le] using hgrid p hpU,?_⟩
  rw [←hclip]
  exact traceAt_subset.trans hUS

/-- A single arbitrary high-cover grid makes the prefix step divide the
high displacement and supplies a large prefix point. -/
lemma prefix_grid_high_div {S T:Finset ℕ}{c b a0 k d p z e:ℕ}
    (hT:T=rowPrefix S b)(hrep:T=natAP a0 d k)
    (hcT:c∈T)(_hpT:p∈T)(hcp:c<p)(hpB:p≤b)(hbz:b<z)
    (_hd:0<d)(he:0<e)(hez:e∣(z-c))(hep:e∣(p-c))
    (hgrid:apTrace c z e⊆S) : d∣z-c := by
  have hcz:c<z:=by omega
  have hcNat:c∈natAP a0 d k:=(trace_mem_transport hrep).mp hcT
  have helow:e≤p-c:=Nat.le_of_dvd (by omega:p-c>0) hep
  have hce:c+e∈apTrace c z e:=by
    apply (mem_apTrace he).mpr
    rw [min_eq_left hcz.le,max_eq_right hcz.le]
    exact ⟨by omega,by omega,by simp⟩
  have hceT:c+e∈T:=by
    rw [hT]
    exact Finset.mem_filter.mpr ⟨hgrid hce,by omega⟩
  have hdE:=natAP_dvd_anchorDistance hcNat ((trace_mem_transport hrep).mp hceT)
  have hde:d∣e:=by simpa [anchorDistance,show c≤c+e by omega] using hdE
  exact hde.trans hez

lemma prefix_reaches_half {S:Finset ℕ}{c b p z e:ℕ}
    (hcp:c<p)(hpB:p≤b)(hp:p∈S)(hbz:b<z)(he:0<e)(hep:e∣(p-c))
    (hgrid:apTrace c z e⊆S) :
    ∃q∈rowPrefix S b,c≤q ∧ b-c≤2*(q-c) := by
  by_cases hpHalf:b-c≤2*(p-c)
  · exact ⟨p,Finset.mem_filter.mpr ⟨hp,hpB⟩,hcp.le,hpHalf⟩
  · let j:=(b-c)/e
    let q:=c+j*e
    have hE:e≤p-c:=Nat.le_of_dvd (by omega:p-c>0) hep
    have hjBound:j*e≤b-c:=Nat.div_mul_le_self _ _
    have hrem:=Nat.mod_lt (b-c) he
    have hdiv:=Nat.mod_add_div (b-c) e
    change (b-c)%e+e*j=b-c at hdiv
    rw [Nat.mul_comm e j] at hdiv
    have hqB:q≤b:=by dsimp [q];omega
    have hqC:c≤q:=by dsimp [q];omega
    have hqHalf:b-c≤2*(q-c):=by dsimp [q];omega
    have hcz:c≤z:=by omega
    have hqG:q∈apTrace c z e:=by
      apply (mem_apTrace he).mpr
      rw [min_eq_left hcz,max_eq_right hcz]
      refine ⟨hqC,hqB.trans hbz.le,?_⟩
      refine ⟨j,?_⟩
      dsimp [q]
      rw [Nat.add_sub_cancel_left,Nat.mul_comm]
    exact ⟨q,Finset.mem_filter.mpr ⟨hgrid hqG,hqB⟩,hqC,hqHalf⟩

end Erdos272Eventual
