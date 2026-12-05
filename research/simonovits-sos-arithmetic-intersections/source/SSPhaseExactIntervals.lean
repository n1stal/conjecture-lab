module
public import SSPhaseExactLower
public import SSPhaseLarge
public import SSPhaseLower

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def intervalArmMax (U:ℕ) : ℕ := ((U+2)/2)*((U+3)/2)

lemma intervalArm_sum (U:ℕ) : (U+2)/2+(U+3)/2=U+2 := by omega

lemma intervalArm_square (U:ℕ) :
    4*intervalArmMax U=(U+2)^2-U%2 := by
  unfold intervalArmMax
  let a:=(U+2)/2
  let b:=(U+3)/2
  have hsum:a+b=U+2:=intervalArm_sum U
  rcases (show U%2=0 ∨ U%2=1 by omega) with h|h
  · have he:a=b:=by dsimp [a,b];omega
    have htwice:2*a=U+2:=by omega
    have hsq:=congrArg (fun x:ℕ=>x^2) htwice
    change 4*(a*b)=(U+2)^2-U%2
    rw [h,Nat.sub_zero,←he]
    nlinarith only [hsq]
  · have he:b=a+1:=by dsimp [a,b];omega
    have htwice:2*a+1=U+2:=by omega
    have hsq:=congrArg (fun x:ℕ=>x^2) htwice
    change 4*(a*b)=(U+2)^2-U%2
    rw [h,he]
    have hq : (U+2)^2=4*(a*(a+1))+1 := by
      nlinarith only [hsq]
    omega

lemma intervalArm_rect_bound {U L R:ℕ} (h:L+R≤U) :
    (L+1)*(R+1) ≤ intervalArmMax U := by
  have hsq:=Nat.pow_le_pow_left (show L+1+(R+1)≤U+2 by omega) 2
  have hAM : 4*((L+1)*(R+1))≤(L+1+(R+1))^2 := by
    have h' := sq_nonneg ((L:ℤ)-(R:ℤ))
    zify
    nlinarith only [h']
  have ht:=hAM.trans hsq
  have hI:=intervalArm_square U
  have hm:U%2≤1 := by omega
  omega

lemma intervalArm_strict {U V:ℕ} (h:U<V) :
    intervalArmMax U < intervalArmMax V := by
  unfold intervalArmMax
  let a:=(U+2)/2
  let b:=(U+3)/2
  let c:=(V+2)/2
  let d:=(V+3)/2
  have hac:a≤c := by dsimp [a,c];omega
  have hbd:b≤d := by dsimp [b,d];omega
  have ha:0<a := by dsimp [a];omega
  have hb:0<b := by dsimp [b];omega
  have hs1:a+b=U+2:=intervalArm_sum U
  have hs2:c+d=V+2:=intervalArm_sum V
  change a*b<c*d
  by_cases hle:a<c
  · exact (Nat.mul_lt_mul_of_pos_right hle hb).trans_le (Nat.mul_le_mul_left c hbd)
  · have hlt:b<d := by omega
    exact (Nat.mul_lt_mul_of_pos_left hlt ha).trans_le (Nat.mul_le_mul_right d hac)

/-- All native-step-one families obey the exact balanced rectangle bound. -/
theorem phaseExact_pure_one_upper {k n:ℕ} {F:Finset (Finset ℕ)}
    (hk:2≤k) (hbig:2≤F.card) (hF:AdmissibleK k n F)
    (hdir:∀ S∈F,HasStep S 1) :
    F.card≤phaseExactI (n-1) (k-1) := by
  classical
  have hEq:apDir F 1=F := by
    ext S
    constructor
    · exact fun hS=>(mem_filter.mp hS).1
    · intro hS; exact mem_filter.mpr ⟨hS,hdir S hS⟩
  have hne:(apDir F 1).Nonempty := by rw [hEq]; exact card_pos.mp (by omega)
  obtain ⟨P,hP,hL⟩:=(apDir F 1).exists_max_image armL hne
  obtain ⟨Q,hQ,hR⟩:=(apDir F 1).exists_max_image (armR n) hne
  let L:=armL P
  let R:=armR n Q
  have hspan:=phase_margin_cross hk hbig hF hP hQ
  change (k-1)*max 1 1+L+R≤n-1 at hspan
  norm_num at hspan
  have hLR:L+R≤(n-1)-(k-1) := by omega
  have hinj:(apDir F 1).card≤(phaseBox L R).card := by
    apply card_le_card_of_injOn (fun S=>(armL S,armR n S)) _ (phase_arm_inj hF)
    intro S hS
    apply mem_product.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (hL S hS)),
      mem_range.mpr (Nat.lt_succ_of_le (hR S hS))⟩
  have hc:(phaseBox L R).card=(L+1)*(R+1) := by simp [phaseBox,card_product]
  rw [hEq,hc] at hinj
  exact hinj.trans (intervalArm_rect_bound hLR)

/-- A family entirely on step two cannot be extremal. The loss is
strict even before asymptotics, by projecting to its smaller lattice. -/
theorem phaseExact_pure_two_strict {k n:ℕ} {F:Finset (Finset ℕ)}
    (hk:2≤k) (hbig:2≤F.card) (hF:AdmissibleK k n F)
    (hdir:∀ S∈F,HasStep S 2) :
    F.card<phaseExactI (n-1) (k-1) := by
  classical
  have hEq:apDir F 2=F := by
    ext S
    constructor
    · exact fun hS=>(mem_filter.mp hS).1
    · intro hS; exact mem_filter.mpr ⟨hS,hdir S hS⟩
  have hne:(apDir F 2).Nonempty := by rw [hEq]; exact card_pos.mp (by omega)
  obtain ⟨P,hP,hL⟩:=(apDir F 2).exists_max_image armL hne
  obtain ⟨Q,hQ,hR⟩:=(apDir F 2).exists_max_image (armR n) hne
  let L:=armL P/2
  let R:=armR n Q/2
  have hspan:=phase_margin_cross hk hbig hF hP hQ
  change (k-1)*max 2 2+armL P+armR n Q≤n-1 at hspan
  norm_num at hspan
  have hLR:L+R<(n-1)-(k-1) := by dsimp [L,R];omega
  have hinj:(apDir F 2).card≤(phaseBox L R).card := by
    apply card_le_card_of_injOn (fun S=>(armL S/2,armR n S/2)) _ (phase_even_arm_inj hF)
    intro S hS
    apply mem_product.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hL S hS))),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hR S hS)))⟩
  have hc:(phaseBox L R).card=(L+1)*(R+1) := by simp [phaseBox,card_product]
  rw [hEq,hc] at hinj
  exact lt_of_le_of_lt (hinj.trans (intervalArm_rect_bound (U:=L+R) le_rfl))
    (intervalArm_strict hLR)

/-- Exact pure-interval comparator from the two balanced endpoint
ranges, on the literal ground, for the equality case as well. -/
theorem phaseExact_interval_attained {X s:ℕ} (hs:0<s) (hx:s≤X) :
    ∃ F:Finset (Finset ℕ),AdmissibleK (s+1) (X+1) F ∧
      (∀ S∈F,HasStep S 1) ∧ F.card=phaseExactI X s := by
  classical
  let U:=X-s
  let a:=(U+2)/2
  let b:=a+s
  let Q:=(Icc 1 a).product (Icc b (X+1))
  let F:=Q.image (fun p=>Icc p.1 p.2)
  have ha:1≤a:=by dsimp [a];omega
  have hab:a<b:=by dsimp [b];omega
  have hbn:b≤X+1:=by dsimp [b,a,U];omega
  have hh (p:ℕ×ℕ) (hp:p∈Q) : 1≤p.1 ∧ p.1≤a ∧ b≤p.2 ∧ p.2≤X+1 := by
    have h1:=mem_Icc.mp (mem_product.mp hp).1
    have h2:=mem_Icc.mp (mem_product.mp hp).2
    exact ⟨h1.1,h1.2,h2.1,h2.2⟩
  have hrow : ∀ S∈F,S⊆Icc 1 (X+1) ∧ Icc a b⊆S ∧ HasStep S 1 := by
    intro S hS
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
    obtain ⟨h1,h2,h3,h4⟩:=hh p hp
    exact ⟨leftRight_interval_sub h1 h4,leftRight_interval_sub h2 h3,
      interval_hasStep (by omega)⟩
  have hsize:s+1≤(Icc a b).card := by rw [Nat.card_Icc];dsimp [b];omega
  have hin : ∀ S∈F,∀ T∈F,s+1≤(S∩T).card :=
    fun S hS T hT=>hsize.trans (card_le_card (subset_inter (hrow S hS).2.1 (hrow T hT).2.1))
  have hgood:AdmissibleK (s+1) (X+1) F := by
    refine ⟨⟨fun S hS=>mem_powerset.mpr (hrow S hS).1,?_⟩,fun S hS T hT _=>hin S hS T hT⟩
    intro S hS T hT _
    exact ap_inter_positive (hasStep_prog (hrow S hS).2.2) (hasStep_prog (hrow T hT).2.2)
      ((by omega:2≤s+1).trans (hin S hS T hT))
  refine ⟨F,hgood,fun S hS=>(hrow S hS).2.2,?_⟩
  have hcard:F.card=Q.card := card_image_of_injOn (icc_map_inj (by
    intro p hp;obtain ⟨_,h1,h2,_⟩:=hh p hp;omega))
  rw [hcard]
  change Q.card=a*((U+3)/2)
  rw [show Q.card=(Icc 1 a).card*(Icc b (X+1)).card from card_product _ _,
    Nat.card_Icc,Nat.card_Icc]
  congr 1; dsimp [a,b,U]; omega

lemma phaseExact_split {F:Finset (Finset ℕ)}
    (h:∀ S∈F,HasStep S 1 ∨ HasStep S 2) :
    F.card=(apDir F 1).card+(apDir F 2).card := by
  classical
  have hEq:F=apDir F 1∪apDir F 2 := by
    ext S
    constructor
    · intro hS
      rcases h S hS with hh|hh
      · exact mem_union_left _ (mem_filter.mpr ⟨hS,hh⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hS,hh⟩)
    · intro hS
      rcases mem_union.mp hS with hS|hS <;> exact (mem_filter.mp hS).1
  have hd:Disjoint (apDir F 1) (apDir F 2) := by
    apply disjoint_left.mpr
    intro S hS hT
    have he:=hasStep_unique (mem_filter.mp hS).2 (mem_filter.mp hT).2
    omega
  exact (congrArg Finset.card hEq).trans (card_union_of_disjoint hd)

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_pure_one_upper
#print axioms SimonovitsSos.phaseExact_pure_two_strict
#print axioms SimonovitsSos.phaseExact_interval_attained
