module
public import SupportPackingBridge
public import FixedRootLeverage
@[expose] public section
namespace GillBell.Frustration
open scoped BigOperators
open GillBell.Packing
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def latticeTerm (H:Bool→Bool→ℝ) (p p' q q':Bool) : ℝ :=
  H (p&&p') (q&&q') + H (p||p') (q||q') - H p q - H p' q'

theorem term_nonneg (H:Bool→Bool→ℝ) (p p' q q':Bool)
    (h:p=p' ∨ 0≤H false false-H false true-H true false+H true true) :
    0≤latticeTerm H p p' q q' := by
  cases p <;> cases p' <;> cases q <;> cases q' <;> simp_all [latticeTerm] <;> linarith

omit [DecidableEq Y] in
/-- When deleting one input leaves nonnegative interactions, tight deterministic words that
agree at that input cannot disagree in opposite directions across any remaining positive edge. -/
theorem no_opposed_crossing (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hvalid:∀a b,payoff W a b≤L)
    (x₀:X) (hbal:∀i j,i≠x₀→0≤cross W i j)
    (a a':X→Bool) (b b':Y→Bool) (h:payoff W a b=L) (h':payoff W a' b'=L)
    (he:a x₀=a' x₀) (x:X) (y:Y) (hx:a x=false) (hx':a' x=true)
    (hy:b y=true) (hy':b' y=false) : cross W x y=0 := by
  let T : X×Y→ℝ := fun e=>latticeTerm (W e.1 e.2) (a e.1) (a' e.1) (b e.2) (b' e.2)
  have hT (e:X×Y):0≤T e:=by
    apply term_nonneg
    by_cases hi:e.1=x₀
    · left
      simpa [hi] using he
    · exact Or.inr (hbal _ _ hi)
  have hs:∑e,T e=payoff W (fun i=>a i&&a' i) (fun j=>b j&&b' j)+
      payoff W (fun i=>a i||a' i) (fun j=>b j||b' j)-payoff W a b-payoff W a' b' := by
    simp [T,latticeTerm,payoff,Fintype.sum_prod_type,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have ht:=Finset.single_le_sum (f:=T) (fun e _=>hT e) (Finset.mem_univ (x,y))
  have hq0:=hvalid (fun i=>a i&&a' i) (fun j=>b j&&b' j)
  have hq1:=hvalid (fun i=>a i||a' i) (fun j=>b j||b' j)
  rw [hs,h,h'] at ht
  have hz:T (x,y)=0:=le_antisymm (by linarith) (hT _)
  simp [T,latticeTerm,hx,hx',hy,hy',cross] at hz ⊢
  linarith

abbrev Edge (W:X→Y→Bool→Bool→ℝ) := {p:X×Y//cross W p.1 p.2≠0}

omit [DecidableEq Y] in
/-- In either fibre of a fixed input, each edge indicator is one of its
two unary endpoint indicators on every tight word in that fibre. -/
theorem choose_side (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hvalid:∀a b,payoff W a b≤L)
    (x₀:X) (hbal:∀i j,i≠x₀→0≤cross W i j) :
    ∃side:Bool→Edge W→Bool,∀ a b,payoff W a b=L → ∀ e:Edge W,
      bit (a e.1.1)*bit (b e.1.2) =
        (if side (a x₀) e then bit (a e.1.1) else bit (b e.1.2)) := by
  classical
  let side := fun (c:Bool) (e:Edge W)=>decide (∃a b,payoff W a b=L ∧ a x₀=c ∧ a e.1.1=false ∧ b e.1.2=true)
  refine ⟨side,?_⟩
  intro a b h e
  by_cases hc:∃a' b',payoff W a' b'=L ∧ a' x₀=a x₀ ∧ a' e.1.1=false ∧ b' e.1.2=true
  · obtain ⟨a',b',h',eq,hx',hy'⟩:=hc
    have hs:side (a x₀) e=true:=by
      apply decide_eq_true
      exact ⟨a',b',h',eq,hx',hy'⟩
    rw [hs]
    cases hx:a e.1.1 <;> cases hy:b e.1.2 <;> simp_all only [ite_true,bit_true,bit_false,zero_mul,one_mul]
    exact False.elim (e.2 (no_opposed_crossing W L hvalid x₀ hbal a' a b' b h' h eq _ _ hx' hx hy' hy))
  · have hs:side (a x₀) e=false:=decide_eq_false hc
    rw [hs]
    cases hx:a e.1.1 <;> cases hy:b e.1.2 <;> simp_all only [Bool.false_eq_true,ite_false,bit_true,bit_false,zero_mul,one_mul]
    exact False.elim (hc ⟨a,b,h,rfl,hx,hy⟩)

noncomputable instance (W:X→Y→Bool→Bool→ℝ) : Fintype (Edge W) := Fintype.ofFinite _
abbrev CF (X Y E:Type):=ℝ × (X→ℝ) × (Y→ℝ) × (E→ℝ)

def feval (W:X→Y→Bool→Bool→ℝ) (z:CF X Y (Edge W)) (a:X→Bool) (b:Y→Bool):ℝ :=
  z.1+(∑i,z.2.1 i*bit (a i))+(∑j,z.2.2.1 j*bit (b j))+
    ∑e:Edge W,z.2.2.2 e*(bit (a e.1.1)*bit (b e.1.2))

def fmap (W:X→Y→Bool→Bool→ℝ):CF X Y (Edge W)→ₗ[ℝ] (((X→Bool)×(Y→Bool))→ℝ) where
  toFun z:=fun t=>feval W z t.1 t.2
  map_add' z z' := by funext t;simp [feval,add_mul,Finset.sum_add_distrib];ring
  map_smul' c z := by funext t;simp [feval,mul_assoc,←Finset.mul_sum,←mul_add]

theorem fmap_inj (W:X→Y→Bool→Bool→ℝ) : Function.Injective (fmap W) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro z hz
  have hh (a:X→Bool) (b:Y→Bool):feval W z a b=0:=
    congrFun (show fmap W z=0 from hz) (a,b)
  have hc:=hh (fun _=>false) (fun _=>false)
  simp [feval] at hc
  have hx (i:X):z.2.1 i=0:=by simpa [feval,hc,mul_ite] using hh (spike i) (fun _=>false)
  have hy (j:Y):z.2.2.1 j=0:=by simpa [feval,hc,mul_ite] using hh (fun _=>false) (spike j)
  have hE (e:Edge W):z.2.2.2 e=0:=by
    have h:=hh (spike e.1.1) (spike e.1.2)
    have he (f:Edge W):
        z.2.2.2 f*(bit (spike e.1.1 f.1.1)*bit (spike e.1.2 f.1.2)) =
        if f=e then z.2.2.2 e else 0 := by
      by_cases hx':f.1.1=e.1.1 <;> by_cases hy':f.1.2=e.1.2
      · have hfe:f=e:=Subtype.ext (Prod.ext hx' hy')
        simp [hfe]
      · have hfe:f≠e:=fun h=>hy' (congrArg (fun s:Edge W=>s.1.2) h)
        simp [hy',hfe]
      · have hfe:f≠e:=fun h=>hx' (congrArg (fun s:Edge W=>s.1.1) h)
        simp [hx',hfe]
      · have hfe:f≠e:=fun h=>hx' (congrArg (fun s:Edge W=>s.1.1) h)
        simp [hx',hfe]
    simpa only [feval,hc,hx,hy,zero_mul,Finset.sum_const_zero,zero_add,he,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] using h
  exact Prod.ext hc (Prod.ext (funext hx) (Prod.ext (funext hy) (funext hE)))

theorem actualF (W:X→Y→Bool→Bool→ℝ) (x₀:X) (y₀:Y) (z:CF X Y (Edge W)):
    actualFn (fun a b=>feval W z a b-z.1) := by
  have ha:actualFn (fun (a:X→Bool) (_:Y→Bool)=>∑i,z.2.1 i*bit (a i)) :=
    actual_sum _ (fun i=>actual_cell i y₀ (fun p _=>z.2.1 i*bit p))
  have hb:actualFn (fun (_:X→Bool) (b:Y→Bool)=>∑j,z.2.2.1 j*bit (b j)):=
    actual_sum _ (fun j=>actual_cell x₀ j (fun _ q=>z.2.2.1 j*bit q))
  have he:actualFn (fun (a:X→Bool) (b:Y→Bool)=>∑e:Edge W,z.2.2.2 e*(bit (a e.1.1)*bit (b e.1.2))):=
    actual_sum _ (fun e=>actual_cell e.1.1 e.1.2 (fun p q=>z.2.2.2 e*(bit p*bit q)))
  convert actual_add _ _ (actual_add _ _ ha hb) he using 1
  funext a b
  simp [feval]
  ring

def shiftedX (W:X→Y→Bool→Bool→ℝ) (side:Bool→Edge W→Bool) (z:CF X Y (Edge W))
    (c:Bool) (i:X):ℝ :=
  z.2.1 i+∑e:Edge W,if e.1.1=i ∧ side c e=true then z.2.2.2 e else 0
def shiftedY (W:X→Y→Bool→Bool→ℝ) (side:Bool→Edge W→Bool) (z:CF X Y (Edge W))
    (c:Bool) (j:Y):ℝ :=
  z.2.2.1 j+∑e:Edge W,if e.1.2=j ∧ side c e=false then z.2.2.2 e else 0

theorem to_unaries (W:X→Y→Bool→Bool→ℝ) (side:Bool→Edge W→Bool) (z:CF X Y (Edge W))
    (a:X→Bool) (b:Y→Bool) (c:Bool)
    (h:∀e:Edge W,bit (a e.1.1)*bit (b e.1.2)=if side c e then bit (a e.1.1) else bit (b e.1.2)) :
    feval W z a b=z.1+(∑i,shiftedX W side z c i*bit (a i))+
      ∑j,shiftedY W side z c j*bit (b j) := by
  have hx (e:Edge W):(∑i:X,(if e.1.1=i ∧ side c e=true then z.2.2.2 e else 0)*bit (a i))=
       if side c e then z.2.2.2 e*bit (a e.1.1) else 0 := by
    cases hh:side c e <;> simp [ite_mul,Finset.sum_ite_eq]
  have hy (e:Edge W):(∑j:Y,(if e.1.2=j ∧ side c e=false then z.2.2.2 e else 0)*bit (b j))=
       if side c e then 0 else z.2.2.2 e*bit (b e.1.2) := by
    cases hh:side c e <;> simp [ite_mul,Finset.sum_ite_eq]
  have he (e:Edge W):
      z.2.2.2 e*(bit (a e.1.1)*bit (b e.1.2))=
      (if side c e then z.2.2.2 e*bit (a e.1.1) else 0)+
      (if side c e then 0 else z.2.2.2 e*bit (b e.1.2)) := by
    rw [h]
    cases hh:side c e <;> simp
  unfold feval shiftedX shiftedY
  simp_rw [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=X)) (t:=Finset.univ (α:=Edge W)),
      Finset.sum_comm (s:=Finset.univ (α:=Y)) (t:=Finset.univ (α:=Edge W))]
  simp_rw [hx,hy,he,Finset.sum_add_distrib]
  ring


theorem scaled_if (p:Prop) [Decidable p] (c x:ℝ) : (if p then c*x else 0)=c*(if p then x else 0) := by split <;> simp

def coeffSplit (W:X→Y→Bool→Bool→ℝ) (x₀:X) (side:Bool→Edge W→Bool) :
    CF X Y (Edge W)→ₗ[ℝ] (Bool→ℝ×({i:X//i≠x₀}→ℝ)×(Y→ℝ)) where
  toFun z:=fun c=>(z.1+shiftedX W side z c x₀*bit c,
    fun i=>shiftedX W side z c i.1,fun j=>shiftedY W side z c j)
  map_add' z u:=by
    funext c
    apply Prod.ext
    · simp [shiftedX,ite_add_zero,Finset.sum_add_distrib,add_mul]
      ring
    · apply Prod.ext
      · funext i
        simp [shiftedX,ite_add_zero,Finset.sum_add_distrib]
        ring
      · funext j
        simp [shiftedY,ite_add_zero,Finset.sum_add_distrib]
        ring
  map_smul' k z:=by
    funext c
    apply Prod.ext
    · simp [shiftedX,scaled_if,-mul_ite,←Finset.mul_sum,mul_add]
      ring
    · apply Prod.ext
      · funext i
        simp [shiftedX,scaled_if,-mul_ite,←Finset.mul_sum,mul_add]
      · funext j
        simp [shiftedY,scaled_if,-mul_ite,←Finset.mul_sum,mul_add]

theorem fibre_zero (W:X→Y→Bool→Bool→ℝ) (x₀:X) (side:Bool→Edge W→Bool)
    (z:CF X Y (Edge W)) (hz:coeffSplit W x₀ side z=0) (a:X→Bool) (b:Y→Bool)
    (hs:∀e:Edge W,bit (a e.1.1)*bit (b e.1.2)=
      if side (a x₀) e then bit (a e.1.1) else bit (b e.1.2)) :
    feval W z a b=0 := by
  rw [to_unaries W side z a b (a x₀) hs]
  have hv:=congrFun hz (a x₀)
  have h0:z.1+shiftedX W side z (a x₀) x₀*bit (a x₀)=0:=congrArg Prod.fst hv
  have hX (i:X) (hi:i≠x₀):shiftedX W side z (a x₀) i=0 :=congrFun
    (congrArg (fun p:ℝ×({i:X//i≠x₀}→ℝ)×(Y→ℝ)=>p.2.1) hv) ⟨i,hi⟩
  have hY (j:Y):shiftedY W side z (a x₀) j=0:=congrFun
    (congrArg (fun p:ℝ×({i:X//i≠x₀}→ℝ)×(Y→ℝ)=>p.2.2) hv) j
  simp_rw [hY,zero_mul,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single x₀]
  · exact h0
  · intro i _ hi
    rw [hX i hi,zero_mul]
  · simp

/-- If deleting one Alice setting leaves interactions that can be simultaneously
gauged nonnegative, any classical proper facet already has at most as many
active cross coefficients as settings. No quantum hypotheses in this rank bound.
The statement is in the gauge where the surviving coefficients are nonnegative. -/
theorem one_vertex_rank (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hvalid:∀a b,payoff W a b≤L) (x₀:X) (y₀:Y)
    (hbal:∀i j,i≠x₀→0≤cross W i j) :
    Fintype.card (Edge W)≤Fintype.card X+Fintype.card Y := by
  classical
  obtain ⟨side,hside⟩:=choose_side W L hvalid x₀ hbal
  let S:=coeffSplit W x₀ side
  let G:=fmap W
  let F:((X→Bool)×(Y→Bool))→ℝ:=fun t=>L-payoff W t.1 t.2
  have hK:(LinearMap.ker S).map G≤Submodule.span ℝ {F} := by
    rintro _ ⟨z,hz,rfl⟩
    have hz0 (a:X→Bool) (b:Y→Bool) (h:payoff W a b=L) : feval W z a b=0 :=
      fibre_zero W x₀ side z hz a b (hside a b h)
    obtain ⟨H,hH⟩:=actualF W x₀ y₀ z
    have hn (a:X→Bool) (b:Y→Bool):
        z.1-payoff (fun i j p q=> -H i j p q) a b=feval W z a b := by
      have h:=hH a b
      simp [payoff,Finset.sum_neg_distrib] at h ⊢
      linarith
    obtain ⟨k,hk⟩:=hf.1 (fun i j p q=> -H i j p q) z.1
      (fun a b h=>by rw [hn];exact hz0 a b h)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨k,?_⟩
    funext t
    have h:=hk t.1 t.2
    rw [hn] at h
    exact h.symm
  have hk : Module.finrank ℝ (LinearMap.ker S) ≤ 1 := by
    calc
      _=Module.finrank ℝ ((LinearMap.ker S).map G) :=
        (Submodule.equivMapOfInjective G (fmap_inj W) (LinearMap.ker S)).finrank_eq
      _≤Module.finrank ℝ (Submodule.span ℝ {F}) :=Submodule.finrank_mono hK
      _≤1:=by
        by_cases h:F=0
        · rw [h,Submodule.span_zero_singleton,finrank_bot]
          decide
        · exact (finrank_span_singleton h).le
  have hdom:Module.finrank ℝ (CF X Y (Edge W))=
      1+Fintype.card X+Fintype.card Y+Fintype.card (Edge W):=by
    simp [CF,Module.finrank_prod,Nat.add_assoc]
  have hc:Fintype.card {i:X//i≠x₀}=Fintype.card X-1 := by
    rw [Fintype.card_subtype_compl (fun i:X=>i=x₀)]
    simp
  have ht:Module.finrank ℝ S.range ≤ 2*(1+(Fintype.card X-1)+Fintype.card Y) := by
    have hh:=S.range.finrank_le
    simpa [Module.finrank_pi,Module.finrank_prod,Module.finrank_pi_fintype,hc,Nat.add_assoc] using hh
  have hx:0<Fintype.card X:=Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hr:=S.finrank_range_add_finrank_ker
  rw [hdom] at hr
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem abs_root (W:X→Y→Bool→Bool→ℝ) (a:X→Bool) (b:Y→Bool) (i:X) (j:Y) :
    |signedRoot W a b i j|=|cross W i j|/4 := by
  have ht : signedRoot W a b i j=cross W i j/4 ∨ signedRoot W a b i j=-(cross W i j/4) := by
    cases ha:a i <;> cases hb:b j <;> simp [signedRoot,localCross,cross,ha,hb] <;> first | (left; ring; done) | (right; ring)
  rcases ht with h|h <;> simp [h,abs_div]

theorem negative_root (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (i:X) (j:Y) (hne:cross W i j≠0) : ∃a b,payoff W a b=L ∧ signedRoot W a b i j<0 := by
  by_cases hh:0<cross W i j
  · obtain ⟨a,b,h,ha,hb⟩:=facet_event_coverage W L hf i j false true
    refine ⟨a,b,h,?_⟩
    simp [signedRoot,localCross,ha,hb,cross] at hh ⊢
    linarith
  · obtain ⟨a,b,h,ha,hb⟩:=facet_event_coverage W L hf i j false false
    have hn:cross W i j<0:=lt_of_le_of_ne (not_lt.mp hh) hne
    refine ⟨a,b,h,?_⟩
    simp [signedRoot,localCross,ha,hb,cross] at hn ⊢
    linarith

theorem cap_min_three {I:Type} [Fintype I] [DecidableEq I] (C:I→ℝ)
    (ha:∃i,C i≠0)
    (ht:∀i,C i≠0→∃p:I→ℝ,p i=0 ∧ (∀k,0≤p k ∧ p k≤|C k|/4) ∧ |C i|/4<∑k,p k) :
    3≤(Finset.univ.filter (fun i=>C i≠0)).card := by
  classical
  let S:=Finset.univ.filter (fun i=>C i≠0)
  obtain ⟨i₀,h₀⟩:=ha
  have hS:S.Nonempty:=⟨i₀,by simpa [S] using h₀⟩
  obtain ⟨i,hi,hm⟩:=Finset.exists_max_image S (fun k=>|C k|/4) hS
  have hne:C i≠0:=by simpa [S] using hi
  obtain ⟨p,hp,hp',hope⟩:=ht i hne
  by_contra! hc
  have hk:(S.erase i).card≤1:=by
    rw [Finset.card_erase_of_mem hi]
    change S.card<3 at hc
    omega
  have hdom (k:I) : p k≤ if k∈S.erase i then |C i|/4 else 0 := by
    by_cases hz:k∈S.erase i
    · simpa [hz] using (hp' k).2.trans (hm k (Finset.mem_of_mem_erase hz))
    · simp only [hz,ite_false]
      by_cases hx:k=i
      · simp [hx,hp]
      · have hC:C k=0:=by
          by_contra hn
          exact hz (Finset.mem_erase.mpr ⟨hx,by simpa [S] using hn⟩)
        simpa [hC] using (hp' k).2
  have hb:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>hdom k)
  have hf : (∑ k:I,if k∈S.erase i then |C i|/4 else 0)=((S.erase i).card:ℝ)*(|C i|/4) := by
    rw [←Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  rw [hf] at hb
  have hcast:((S.erase i).card:ℝ)≤1:=by exact_mod_cast hk
  have hh:=mul_le_mul_of_nonneg_right hcast (show 0≤|C i|/4 by positivity)
  linarith

theorem min_three_both (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hn:∀ a₀ a₁ b₀ b₁ ε x y,0<ε → restrictedBornScore W a₀ a₁ b₀ b₁ ε x y≤L) :
    (∀i,(∃j,cross W i j≠0) → 3≤(Finset.univ.filter (fun j=>cross W i j≠0)).card) ∧
    (∀j,(∃i,cross W i j≠0) → 3≤(Finset.univ.filter (fun i=>cross W i j≠0)).card) := by
  have hd (a:X→Bool) (b:Y→Bool) (k:X) (l:Y) : 0≤max (signedRoot W a b k l) 0 ∧
      max (signedRoot W a b k l) 0≤|cross W k l|/4 := by
    rw [←abs_root W a b k l]
    exact ⟨le_max_right _ _,max_le (le_abs_self _) (abs_nonneg _)⟩
  constructor
  · intro i ha
    apply cap_min_three _ ha
    intro j he
    obtain ⟨a,b,h,hs⟩:=negative_root W L hf i j he
    have hq: -signedRoot W a b i j=|cross W i j|/4:=by
      rw [←abs_root W a b i j,abs_of_neg hs]
    have heq := (incident_positive_mass W L hf hn a b h i j hs).2.1
    rw [hq] at heq
    exact ⟨_,max_eq_right hs.le,fun k=>hd a b i k,heq⟩
  · intro j ha
    apply cap_min_three _ ha
    intro i he
    obtain ⟨a,b,h,hs⟩:=negative_root W L hf i j he
    have hq: -signedRoot W a b i j=|cross W i j|/4:=by
      rw [←abs_root W a b i j,abs_of_neg hs]
    have heq := (incident_positive_mass W L hf hn a b h i j hs).2.2
    rw [hq] at heq
    exact ⟨_,max_eq_right hs.le,fun k=>hd a b k j,heq⟩


omit [DecidableEq X] [DecidableEq Y] in
theorem count_rows (W:X→Y→Bool→Bool→ℝ) :
    (∑i:X,(Finset.univ.filter (fun j:Y=>cross W i j≠0)).card)=Fintype.card (Edge W) := by
  classical
  have e (p:X×Y):p∈Finset.univ.filter (fun t:X×Y=>cross W t.1 t.2≠0) ↔ cross W p.1 p.2≠0:=by simp
  have hc:Fintype.card (Edge W)=(Finset.univ.filter (fun t:X×Y=>cross W t.1 t.2≠0)).card:=
    Fintype.card_subtype _
  rw [hc,Finset.card_filter]
  rw [Fintype.sum_prod_type]
  simp only [Finset.card_filter]
  
omit [DecidableEq X] [DecidableEq Y] in
theorem count_cols (W:X→Y→Bool→Bool→ℝ) :
    (∑j:Y,(Finset.univ.filter (fun i:X=>cross W i j≠0)).card)=Fintype.card (Edge W) := by
  rw [←count_rows]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

/-- No restriction on settings, marginal biases or interactions at the distinguished
setting. Measured scenario is interaction-minimal (no irrelevant settings);
the remaining coefficient graph is in the nonnegative sign gauge. -/
theorem switched_vertex_violation (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hvalid:∀a b,payoff W a b≤L) (x₀:X) (y₀:Y)
    (hbal:∀i j,i≠x₀→0≤cross W i j)
    (ha:∀i,∃j,cross W i j≠0) (hb:∀j,∃i,cross W i j≠0):
    ∃ a₀ a₁ b₀ b₁ ε x y,0<ε ∧ L<restrictedBornScore W a₀ a₁ b₀ b₁ ε x y := by
  by_contra! hn
  obtain ⟨h1,h2⟩:=min_three_both W L hf hn
  have hA:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h1 i (ha i))
  have hB:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>h2 j (hb j))
  rw [count_rows] at hA
  rw [count_cols] at hB
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hA hB
  have ht:=one_vertex_rank W L hf hvalid x₀ y₀ hbal
  have hz:0<Fintype.card X:=Fintype.card_pos_iff.mpr ⟨x₀⟩
  omega
#print axioms one_vertex_rank
#print axioms switched_vertex_violation
end
end GillBell.Frustration

