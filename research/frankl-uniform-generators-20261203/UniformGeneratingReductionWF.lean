import UniformGeneratingCoreWF
import GeoFrequencyWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklWeighted
variable {V:Type} [Fintype V] [DecidableEq V]

theorem positive_large_layer (F:Finset (Finset V)) (hN:1<F.card) (m:ℕ) (hm:0<m) :
    ∃ k:ℕ,0<k ∧ F.card^m ≤ 2*(m*Fintype.card V+1)*(sizeLayer F m k).card := by
  classical
  let P:Finset (Fin m→↥F):=Finset.univ.filter (fun a=>0<tupleSize F a)
  let K:=Finset.range (m*Fintype.card V+1)
  have hmaps (a:Fin m→↥F) (ha:a∈P):tupleSize F a∈K := by
    apply Finset.mem_range.mpr
    have h : tupleSize F a≤m*Fintype.card V := by
      unfold tupleSize
      calc
        _ ≤ ∑ _j:Fin m,Fintype.card V := Finset.sum_le_sum (fun j _=>Finset.card_le_univ (a j).val)
        _ = _ := by simp
    omega
  have hzero : ((Finset.univ : Finset (Fin m→↥F)).filter (fun a=>¬0<tupleSize F a)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha':tupleSize F a=0 := by have h:¬0<tupleSize F a:=(Finset.mem_filter.mp ha).2; omega
    have hb':tupleSize F b=0 := by have h:¬0<tupleSize F b:=(Finset.mem_filter.mp hb).2; omega
    funext j
    apply Subtype.ext
    have hA:(a j).val.card=0 := Finset.sum_eq_zero_iff.mp ha' j (Finset.mem_univ _)
    have hB:(b j).val.card=0 := Finset.sum_eq_zero_iff.mp hb' j (Finset.mem_univ _)
    rw [Finset.card_eq_zero.mp hA,Finset.card_eq_zero.mp hB]
  have hsum := Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin m→↥F))) (fun a=>0<tupleSize F a)
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hsum
  change P.card+_ = F.card^m at hsum
  have hM : 2≤F.card^m := by
    have h:=Nat.pow_le_pow_left (show 2≤F.card by omega) m
    have h2 : 2≤2^m := by
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      rw [pow_succ]
      have hpos:0<(2:ℕ)^r := by positivity
      omega
    exact h2.trans h
  have hP : F.card^m≤2*P.card := by omega
  let f (k:ℕ):ℕ:=(P.filter (fun a=>tupleSize F a=k)).card
  have hK:K.Nonempty := Finset.nonempty_range_iff.mpr (by dsimp [K]; omega)
  obtain ⟨k,hk,hmax⟩:=K.exists_max_image f hK
  have hf : (∑ k∈K,f k)=P.card := by
    simp only [f,Finset.card_eq_sum_ones]
    exact Finset.sum_fiberwise_of_maps_to hmaps (fun _=>1)
  have hbound : P.card≤(m*Fintype.card V+1)*f k := by
    rw [←hf]
    calc
      _ ≤ ∑ _j∈K,f k := Finset.sum_le_sum (fun j hj=>hmax j hj)
      _ = _ := by simp [K]
  have hpos : 0<f k := by
    by_contra! h
    have he:f k=0 := Nat.eq_zero_of_le_zero h
    rw [he,mul_zero] at hbound
    omega
  have hkpos:0<k := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
    have he:=Finset.mem_filter.mp ha
    have hh:0<tupleSize F a:=(Finset.mem_filter.mp he.1).2
    omega
  have hle:f k≤(sizeLayer F m k).card := by
    apply Finset.card_le_card
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  refine ⟨k,hkpos,?_⟩
  calc
    _ ≤ 2*P.card := hP
    _ ≤ 2*((m*Fintype.card V+1)*f k) := Nat.mul_le_mul_left 2 hbound
    _ ≤ 2*((m*Fintype.card V+1)*(sizeLayer F m k).card) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hle)
    _ = _ := by ring

theorem actual_occ_sum (F:Finset (Finset V)) {m:ℕ} (G:Finset (Fin m→↥F)) (j:Fin m) (x:V) :
    (((G.map (flatEmb F m)).filter (fun A=>(j,x)∈A)).card:ℝ) =
      ∑ a∈G,(if x∈(a j).val then 1 else 0:ℝ) := by
  classical
  have he : (G.map (flatEmb F m)).filter (fun A=>(j,x)∈A) =
      (G.filter (fun a=>x∈(a j).val)).map (flatEmb F m) := by
    ext A
    constructor
    · intro hA
      obtain ⟨hA,hx⟩:=Finset.mem_filter.mp hA
      obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hA
      exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,(mem_flat a (j,x)).mp hx⟩,rfl⟩
    · intro hA
      obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hA
      obtain ⟨ha,hx⟩:=Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a,ha,rfl⟩,(mem_flat a (j,x)).mpr hx⟩
  rw [he,Finset.card_map]
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem source_indicator_mean (F:Finset (Finset V)) (_hn:F.Nonempty) (x:V) :
    (∑ a:↥F,(1:ℝ)/F.card * (if x∈a.val then 1 else 0:ℝ))=FranklGeo.rate F x := by
  classical
  rw [←Finset.mul_sum]
  unfold FranklGeo.rate
  have h : (∑ a:↥F,(if x∈a.val then 1 else 0:ℝ))=((F.filter (fun A=>x∈A)).card:ℝ) := by
    rw [Finset.sum_coe_sort F (fun A=>(if x∈A then 1 else 0:ℝ))]
    simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [h]
  ring

/-- Finite approximation by the union closure of an equicardinal
nonempty generating layer. Every coordinate on every product block
retains its original marginal up to the prescribed error. -/
theorem uniform_generator_approx (F:Finset (Finset V)) (hF:UnionClosed F) (hN:1<F.card)
    (ε:ℝ) (hε:0<ε) :
    ∃ m k:ℕ,0<m ∧ 0<k ∧
      ∃ A G:Finset (Finset (Fin m×V)),A.Nonempty ∧
      (∀ B∈A,B.card=k) ∧ UnionClosed G ∧ NontrivialSupport G ∧ ∅∉G ∧
      (∀ B,B∈G ↔ ∃ S:Finset (Finset (Fin m×V)),S⊆A ∧ S.Nonempty ∧ S.biUnion id=B) ∧
      ∀ j:Fin m,∀ x:V,(((G.filter (fun B=>(j,x)∈B)).card):ℝ)≤G.card*(FranklGeo.rate F x+ε) := by
  classical
  have hn:F.Nonempty := Finset.card_pos.mp (by omega)
  let N:ℝ:=F.card
  have hNR:0<N := by dsimp [N]; exact_mod_cast Finset.card_pos.mpr hn
  obtain ⟨m,hm⟩:=exists_nat_gt (max 1 (6*((Fintype.card V:ℝ)+1)/ε^4))
  have hmR:1<(m:ℝ):=(le_max_left _ _).trans_lt hm
  have hm0:0<m := by exact_mod_cast hmR.trans' zero_lt_one
  have hme : 6*((Fintype.card V:ℝ)+1)<(m:ℝ)*ε^4 :=
    (div_lt_iff₀ (pow_pos hε _)).mp ((le_max_right _ _).trans_lt hm)
  obtain ⟨k,hk,hlarge⟩:=positive_large_layer F hN m hm0
  let L:=sizeLayer F m k
  let Gt:=generatedTuples F L
  let A:=actualGenerators F L
  let G:=actualGenerated F L
  have hL:L.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! h
    have he:L.card=0 := Nat.eq_zero_of_le_zero h
    change F.card^m≤2*(m*Fintype.card V+1)*L.card at hlarge
    rw [he,mul_zero] at hlarge
    have hp:0<F.card^m := by positivity
    omega
  have hG: (N^m)≤2*((m:ℝ)*Fintype.card V+1)*(Gt.card:ℝ) := by
    have hle:=Finset.card_le_card (layer_subset_generated F L)
    have hh:=hlarge.trans (Nat.mul_le_mul_left _ hle)
    dsimp [N,L,Gt] at *
    exact_mod_cast hh
  have hA:A.Nonempty:=hL.map
  have hGne:G.Nonempty := (hL.mono (layer_subset_generated F L)).map
  have hGenPos : ∅∉G := generated_noEmpty F k hk
  have hnt:NontrivialSupport G := by
    obtain ⟨B,hB⟩:=hGne
    have hBn:B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h=>hGenPos (h▸hB))
    obtain ⟨z,hz⟩:=hBn
    exact ⟨B,hB,z,hz⟩
  refine ⟨m,k,hm0,hk,A,G,hA,?_,actualGenerated_uc F hF L,hnt,hGenPos,
    fun B=>actualGenerated_spec F hF L B,?_⟩
  · intro B hB
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hB
    exact (flat_card_tuple F a).trans (Finset.mem_filter.mp ha).2
  intro j x
  let f (a:↥F):ℝ := if x∈a.val then 1 else 0
  let p:=FranklGeo.rate F x
  let w (_:↥F):ℝ := 1/N
  let d (a:↥F):ℝ := f a-p
  have hp0:0≤p := by dsimp [p,FranklGeo.rate]; positivity
  have hp1:p≤1 := FranklGeo.rate_le_one F hn x
  have hw:∀ a,0≤w a := fun _=>div_nonneg zero_le_one hNR.le
  have hw1:∑ a,w a=1 := by simp [w,N,nsmul_eq_mul]; field_simp
  have hpf:∑ a,w a*f a=p := source_indicator_mean F hn x
  have hz:∑ a,w a*d a=0 := by
    simp only [d,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
    change (∑ a:↥F,w a*f a)-(∑ a:↥F,w a)*p=0
    rw [hpf,hw1,one_mul,sub_self]
  have hb:∀ a,-1≤d a ∧ d a≤1 := by
    intro a; dsimp [d,f]; split_ifs <;> constructor <;> linarith
  have h4:=fourth_moment_le w d hw hw1 hz hb m
  have hmass(a:Fin m→↥F):mass w a=1/N^m := by simp [mass,w]
  unfold EV at h4
  simp only [hmass,←Finset.mul_sum] at h4
  have h4full : (∑ a:Fin m→↥F,(total d a)^4)≤N^m* (3*(m:ℝ)^2) := by
    have hh:=mul_le_mul_of_nonneg_left h4 (pow_nonneg hNR.le m)
    have he:N^m*(1/N^m)=1 := by field_simp
    rw [←mul_assoc,he,one_mul] at hh
    exact hh
  have h4G:(∑ a∈Gt,(total d a)^4)≤6*(m:ℝ)^2*((m:ℝ)*Fintype.card V+1)*(Gt.card:ℝ) := by
    have hh:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gt)
      (f:=fun a=>(total d a)^4) (fun _ _ _=>by positivity)
    have hu:=mul_le_mul_of_nonneg_right hG (show 0≤3*(m:ℝ)^2 by positivity)
    nlinarith
  let t:ℝ := (m:ℝ)*ε
  have ht:0<t := mul_pos (by linarith) hε
  have hGt:0<(Gt.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (hL.mono (layer_subset_generated F L))
  have ht4:t^4>6*(m:ℝ)^2*((m:ℝ)*Fintype.card V+1) := by
    have hm1:1≤(m:ℝ) := hmR.le
    have h := mul_lt_mul_of_pos_left hme (show 0<(m:ℝ)^3 by positivity)
    have hh:=mul_nonneg (sub_nonneg.mpr hm1) (show 0≤(m:ℝ)^2 by positivity)
    dsimp [t]
    nlinarith [mul_nonneg (show 0≤(Fintype.card V:ℝ) by positivity) (show 0≤(m:ℝ)^3-(m:ℝ)^2 by nlinarith)]
  have hs: (∑ a∈Gt,total d a)≤t*Gt.card := by
    by_contra! bad
    have hpoint(a:Fin m→↥F):4*t^3*total d a-3*t^4≤(total d a)^4 := by
      nlinarith [mul_nonneg (sq_nonneg (total d a-t)) (show 0≤(total d a+t)^2+2*t^2 by positivity)]
    have hsum:=Finset.sum_le_sum (s:=Gt) (fun a _=>hpoint a)
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hsum
    have hbad:=mul_lt_mul_of_pos_left bad (show 0<4*t^3 by positivity)
    have htail:=mul_lt_mul_of_pos_right ht4 hGt
    nlinarith
  have he : (∑ a∈Gt,total d a)=(m:ℝ)*(∑ a∈Gt,f (a j)-(Gt.card:ℝ)*p) := by
    dsimp [Gt,L]
    rw [generated_sum_total F k d j]
    simp [d,Finset.sum_sub_distrib,nsmul_eq_mul]
  rw [he] at hs
  have hf : (∑ a∈Gt,f (a j))≤(Gt.card:ℝ)*(p+ε) := by
    have hm':0<(m:ℝ) := by linarith
    dsimp [t] at hs
    nlinarith
  change ((((Gt.map (flatEmb F m)).filter (fun B=>(j,x)∈B)).card):ℝ)≤(Gt.map (flatEmb F m)).card*(p+ε)
  rw [actual_occ_sum,Finset.card_map]
  exact hf

/-- The universal frequency problem restricted to union closures of
nonempty families of positive equicardinal generators. -/
def EquiGeneratedBound (c:ℝ) : Prop :=
  ∀ (V:Type) [Fintype V] [DecidableEq V]
    (k:ℕ) (A G:Finset (Finset V)),
    0<k → A.Nonempty → (∀ B∈A,B.card=k) →
    UnionClosed G → NontrivialSupport G → ∅∉G →
    (∀ B,B∈G ↔ ∃ S:Finset (Finset V),S⊆A ∧ S.Nonempty ∧ S.biUnion id=B) →
    ∃ x:V,c*G.card≤((G.filter (fun B=>x∈B)).card:ℝ)

/-- Full exact threshold equivalence, for either convention about empty rows. -/
theorem uniform_iff_equigenerated (noEmpty:Bool) (c:ℝ) (hc1:c≤1) :
    UniformBound noEmpty c ↔ EquiGeneratedBound c := by
  classical
  constructor
  · intro h V _ _ k A G hk ha hs huc hnt he hspec
    exact h V G huc hnt (fun _=>he)
  · intro h V _ _ F hF hnt he
    by_contra! bad
    obtain ⟨B,hB,x,hx⟩:=hnt
    have hFn:F.Nonempty := ⟨B,hB⟩
    have hn:0<(F.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hFn
    have hN:1<F.card := by
      by_contra! hh
      have he':F.card=1 := by have h0 := Finset.card_pos.mpr hFn; omega
      obtain ⟨D,hd⟩:=Finset.card_eq_one.mp he'
      have hDX:x∈D := by
        have hBD:B=D := by simpa [hd] using hB
        exact hBD ▸ hx
      have hb:=bad x
      rw [hd] at hb
      have hf : ({D}:Finset (Finset V)).filter (fun A=>x∈A)={D} := by ext A; simp; intro h; subst A; exact hDX
      rw [hf] at hb
      simp at hb
      linarith
    have hV: (Finset.univ:Finset V).Nonempty := ⟨x,Finset.mem_univ _⟩
    obtain ⟨y,hy,hymax⟩:=Finset.univ.exists_max_image (FranklGeo.rate F) hV
    have hyr:FranklGeo.rate F y<c := (div_lt_iff₀ hn).mpr (bad y)
    let ε:ℝ := (c-FranklGeo.rate F y)/2
    have hε:0<ε := by dsimp [ε]; linarith
    obtain ⟨m,k,hm,hk,A,G,hA,hAk,huc,hnt',hE,hspec,hfreq⟩ :=
      uniform_generator_approx F hF hN ε hε
    obtain ⟨z,hz⟩ := @h (Fin m×V) inferInstance inferInstance k A G hk hA hAk huc hnt' hE hspec
    obtain ⟨j,v⟩:=z
    have hGpos:0<(G.card:ℝ) := by
      obtain ⟨B,hB,_⟩:=hnt'
      exact_mod_cast Finset.card_pos.mpr (show G.Nonempty from ⟨B,hB⟩)
    have hv:FranklGeo.rate F v+ε<c := by
      have hh:=hymax v (Finset.mem_univ v)
      dsimp [ε]; linarith
    have hh:=hfreq j v
    exact (not_lt_of_ge hz) (hh.trans_lt (by simpa [mul_comm] using mul_lt_mul_of_pos_left hv hGpos))

#print axioms uniform_iff_equigenerated
#print axioms uniform_generator_approx
end FranklWeighted
