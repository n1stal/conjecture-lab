module
public import InfiniteOrdinaryScore
public import TernaryPhysicalModel
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators Pointwise
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
variable {X Y C:Type} [Fintype X][Fintype Y][Fintype C]
def fullDet (a:X→C)(b:Y→C):Beh X Y C:=by
  classical exact fun x y u v=>if u=a x∧v=b y then 1 else 0
def fullAtoms (X Y C:Type):Set (Beh X Y C):={p|∃a:X→C,∃b:Y→C,p=fullDet a b}
def fullBody (X Y C:Type):Set (Beh X Y C):=convexHull ℝ (fullAtoms X Y C)
omit [Fintype X][Fintype Y][Fintype C] in
theorem fullDet_mem (a:X→C)(b:Y→C):fullDet a b∈fullBody X Y C:=
  subset_convexHull ℝ _ ⟨a,b,rfl⟩
omit [Fintype X][Fintype Y] in
theorem det_margA (a:X→C)(b:Y→C)(x:X)(y:Y)(u:C):
    (∑v,fullDet a b x y u v)=(by classical exact if u=a x then 1 else 0):=by
  classical by_cases h:u=a x<;>simp[fullDet,h]
omit [Fintype X][Fintype Y] in
theorem det_margB (a:X→C)(b:Y→C)(x:X)(y:Y)(v:C):
    (∑u,fullDet a b x y u v)=(by classical exact if v=b y then 1 else 0):=by
  classical by_cases h:v=b y<;>simp[fullDet,h]
omit [Fintype X][Fintype Y] in
theorem det_mass (a:X→C)(b:Y→C)(x:X)(y:Y):
    (∑u,∑v,fullDet a b x y u v)=1:=by
  classical simp_rw[det_margA];simp
abbrev Ret (r:C):= {u:C//u≠r}
instance retFintype (r:C):Fintype (Ret r):=by classical infer_instance
theorem retCard (r:C):Fintype.card (Ret r)=Fintype.card C-1:=by
  classical
  simp[Ret]
abbrev K (X:Type)(r:C):=Option (X×Ret r)
abbrev Small (X Y:Type)(r:C):=K X r→K Y r→ℝ
def oneCode (r:C)(a:X→C):K X r→ℝ
  | none =>1
  | some (x,c) =>by classical exact if c.val=a x then 1 else 0
def smallDet (r:C)(a:X→C)(b:Y→C):Small X Y r:=fun i j=>oneCode r a i*oneCode r b j
def readCode (r:C)(x:X)(u:C):(K X r→ℝ)→ₗ[ℝ]ℝ where
  toFun z:=by classical exact if h:u=r then z none-∑c:Ret r,z (some (x,c)) else z (some (x,⟨u,h⟩))
  map_add' z z':=by
    classical by_cases h:u=r<;>simp[h,Finset.sum_add_distrib];ring
  map_smul' t z:=by
    classical by_cases h:u=r<;>simp[h,Finset.mul_sum,mul_sub]
omit [Fintype X][Fintype Y] in
theorem read_one (r:C)(a:X→C)(x:X)(u:C):
    readCode r x u (oneCode r a)=(by classical exact if u=a x then 1 else 0):=by
  classical
  by_cases h:u=r
  · subst u
    by_cases ax:a x=r
    · have z(c:Ret r):(oneCode r a (some (x,c)))=0:=by simp[oneCode,ax,c.property]
      simp[readCode,ax,z,oneCode]
    · have S:(∑c:Ret r,oneCode r a (some (x,c)))=1:=by
        rw[Finset.sum_eq_single (⟨a x,ax⟩:Ret r)]
        · simp[oneCode]
        · intro c _ ne
          have z:c.val≠a x:=fun e=>ne (Subtype.ext e)
          simp[oneCode,z]
        · simp
      change (if h:r=r then oneCode r a none-∑c:Ret r,oneCode r a (some (x,c))
          else oneCode r a (some (x,⟨r,h⟩)))=(if r=a x then 1 else 0)
      rw[dite_eq_left rfl,S]
      simp[oneCode,Ne.symm ax]
  · simp[readCode,h,oneCode]
def liftSmall (r:C):Small X Y r→ₗ[ℝ]Beh X Y C where
  toFun z:=fun x y a b=>readCode r x a (fun k=>readCode r y b (z k))
  map_add' z w:=by
    funext x y a b
    change readCode r x a (fun k=>readCode r y b (z k+w k))=_
    simp only[map_add]
    exact (readCode r x a).map_add _ _
  map_smul' t z:=by
    funext x y a b
    change readCode r x a (fun k=>readCode r y b (t•z k))=_
    simp only[map_smul]
    exact (readCode r x a).map_smul _ _
omit [Fintype X][Fintype Y] in
theorem small_lift (r:C)(a:X→C)(b:Y→C):liftSmall r (smallDet r a b)=fullDet a b:=by
  classical funext x y u v
  change readCode r x u (fun k=>readCode r y v (oneCode r a k•oneCode r b))=_
  simp only[map_smul,smul_eq_mul,read_one]
  by_cases h:v=b y
  · by_cases z:u=a x <;>simp[h,z,fullDet,read_one]
  · simp only[h,ite_false,mul_zero]
    change readCode r x u (0: K X r→ℝ)=fullDet a b x y u v
    rw[map_zero]
    simp[fullDet,h]
def encode (r:C)(x0:X)(y0:Y):Beh X Y C→ₗ[ℝ]Small X Y r where
  toFun p:=fun i j=>match i,j with
    | none,none =>∑u:C,∑v:C,p x0 y0 u v
    | some (x,u),none =>∑v:C,p x y0 u.val v
    | none,some (y,v) =>∑u:C,p x0 y u v.val
    | some (x,u),some (y,v) =>p x y u.val v.val
  map_add' p q:=by funext i j;cases i<;>cases j<;>simp[Finset.sum_add_distrib]
  map_smul' t p:=by funext i j;cases i<;>cases j<;>simp[Finset.mul_sum]
omit [Fintype X][Fintype Y] in
theorem encode_det (r:C)(x0:X)(y0:Y)(a:X→C)(b:Y→C):
    encode r x0 y0 (fullDet a b)=smallDet r a b:=by
  classical funext i j
  cases i with
  | none =>cases j with
    | none =>simp[encode,smallDet,oneCode,det_mass]
    | some j =>rcases j with ⟨y,v⟩;simp[encode,smallDet,oneCode,det_margB]
  | some i =>rcases i with ⟨x,u⟩;cases j with
    | none =>simp[encode,smallDet,oneCode,det_margA]
    | some j =>
      rcases j with ⟨y,v⟩
      by_cases h:u.val=a x<;>by_cases k:v.val=b y<;>simp[encode,smallDet,oneCode,fullDet,h,k]
def mass (x0:X)(y0:Y):Beh X Y C→ₗ[ℝ]ℝ where
  toFun p:=∑u:C,∑v:C,p x0 y0 u v
  map_add' p q:=by simp[Finset.sum_add_distrib]
  map_smul' t p:=by simp[Finset.mul_sum]
omit [Fintype X][Fintype Y] in
theorem mass_on_body (x0:X)(y0:Y):∀p∈fullBody X Y C,mass x0 y0 p=1:=by
  apply convexHull_min _ (convex_hyperplane (mass x0 y0).isLinear 1)
  rintro _ ⟨a,b,rfl⟩;exact det_mass _ _ _ _
omit [Fintype X][Fintype Y] in
theorem body_range (r:C):∀p∈fullBody X Y C,p∈LinearMap.range (liftSmall (X:=X) (Y:=Y) r):=by
  apply convexHull_min _ (LinearMap.range (liftSmall _)).convex
  rintro _ ⟨a,b,rfl⟩;exact ⟨smallDet r a b,small_lift r a b⟩
def smallUnit (r:C)(i:K X r)(j:K Y r):Small X Y r:=by
  classical exact fun u v=>if u=i∧v=j then 1 else 0
def codeUnit {r:C}{T:Type}(i:K T r):K T r→ℝ:=by
  classical exact fun j=>if j=i then 1 else 0
omit [Fintype X][Fintype Y][Fintype C] in
theorem small_unit_mul (r:C)(i:K X r)(j:K Y r)(u:K X r)(v:K Y r):
    smallUnit r i j u v=codeUnit i u*codeUnit j v:=by
  classical by_cases h:u=i<;>by_cases k:v=j<;>simp[smallUnit,codeUnit,h,k]
omit [Fintype X][Fintype Y][Fintype C] in
theorem code_zero (r:C)(i:K X r):oneCode r (fun _:X=>r) i=codeUnit none i:=by
  classical cases i with
  | none =>simp[oneCode,codeUnit]
  | some i =>rcases i with ⟨x,u⟩;simp[oneCode,codeUnit,u.property]
omit [Fintype X][Fintype Y][Fintype C] in
theorem code_patch (r:C)(x:X)(u:Ret r)(i:K X r):
    oneCode r (patch (fun _:X=>r) x u.val) i=codeUnit none i+codeUnit (some (x,u)) i:=by
  classical cases i with
  | none =>simp[oneCode,codeUnit]
  | some i =>
    rcases i with ⟨y,v⟩
    by_cases h:y=x
    · subst y
      have e:v.val=u.val↔v=u:=Subtype.ext_iff.symm
      simp[oneCode,codeUnit,patch_self,e]
    · simp[oneCode,codeUnit,patch_ne _ h,v.property,h]
omit [Fintype X][Fintype Y] in
theorem image_unit (r:C)(x0:X)(y0:Y)(i:K X r)(j:K Y r)(h:i≠none∨j≠none):
    smallUnit r i j∈(vectorSpan ℝ (fullBody X Y C)).map (encode r x0 y0):=by
  classical
  let U:=vectorSpan ℝ (fullBody X Y C)
  let a0:X→C:=fun _=>r
  let b0:Y→C:=fun _=>r
  have diff(a a':X→C)(b b':Y→C):fullDet a b-fullDet a' b'∈U:=
    vsub_mem_vectorSpan ℝ (fullDet_mem a b) (fullDet_mem a' b')
  cases i with
  | none =>cases j with
    | none =>simp at h
    | some j =>
      rcases j with ⟨y,v⟩
      let b1:=patch b0 y v.val
      refine ⟨fullDet a0 b1-fullDet a0 b0,diff _ _ _ _,?_⟩
      rw[map_sub,encode_det,encode_det]
      funext i j
      change smallDet r a0 b1 i j-smallDet r a0 b0 i j=_
      unfold smallDet a0 b1 b0
      rw[code_zero,code_patch,code_zero,small_unit_mul];ring
  | some i =>
    rcases i with ⟨x,u⟩
    let a1:=patch a0 x u.val
    cases j with
    | none =>
      refine ⟨fullDet a1 b0-fullDet a0 b0,diff _ _ _ _,?_⟩
      rw[map_sub,encode_det,encode_det]
      funext i j
      change smallDet r a1 b0 i j-smallDet r a0 b0 i j=_
      unfold smallDet a1 a0 b0
      rw[code_patch,code_zero,code_zero,small_unit_mul];ring
    | some j =>
      rcases j with ⟨y,v⟩
      let b1:=patch b0 y v.val
      refine ⟨(fullDet a1 b1-fullDet a1 b0)-(fullDet a0 b1-fullDet a0 b0),
        U.sub_mem (diff _ _ _ _) (diff _ _ _ _),?_⟩
      rw[map_sub,map_sub,map_sub,encode_det,encode_det,encode_det,encode_det]
      funext i j
      change smallDet r a1 b1 i j-smallDet r a1 b0 i j-(smallDet r a0 b1 i j-smallDet r a0 b0 i j)=_
      unfold smallDet a1 a0 b1 b0
      simp only[code_patch,code_zero,small_unit_mul]
      ring
def smallMass (r:C):Small X Y r→ₗ[ℝ]ℝ where
  toFun z:=z none none
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem small_expand (r:C)(z:Small X Y r):
    z=∑p:K X r×K Y r,z p.1 p.2•smallUnit r p.1 p.2:=by
  classical funext i j
  simp only[smallUnit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  symm
  rw[Finset.sum_eq_single (i,j)]
  · simp
  · rintro ⟨u,v⟩ _ h
    have z:¬(i=u∧j=v):=by intro ⟨rfl,rfl⟩;exact h rfl
    simp[z]
  · simp
theorem image_mass (r:C)(x0:X)(y0:Y):
    LinearMap.ker (smallMass (X:=X) (Y:=Y) r)≤
      (vectorSpan ℝ (fullBody X Y C)).map (encode r x0 y0):=by
  classical
  intro z hz
  have h:z none none=0:=hz
  rw[small_expand r z]
  apply Submodule.sum_mem
  rintro ⟨i,j⟩ _
  by_cases e:i=none∧j=none
  · rcases e with ⟨rfl,rfl⟩;simp[h]
  · apply Submodule.smul_mem
    exact image_unit r x0 y0 i j (by tauto)
theorem small_dim (r:C):Module.finrank ℝ (Small X Y r)=
    (1+Fintype.card X*(Fintype.card C-1))*(1+Fintype.card Y*(Fintype.card C-1)):=by
  change Module.finrank ℝ (K X r→K Y r→ℝ)=_
  rw[Module.finrank_pi_fintype,Module.finrank_pi]
  simp[K,retCard,Nat.add_comm]
/-- Exact ordinary local affine dimension, independent of the score. -/
theorem fullBody_dim (r:C)(x0:X)(y0:Y):
    Module.finrank ℝ (vectorSpan ℝ (fullBody X Y C))+1=
    (1+Fintype.card X*(Fintype.card C-1))*(1+Fintype.card Y*(Fintype.card C-1)):=by
  let U:=vectorSpan ℝ (fullBody X Y C)
  let T:=LinearMap.range (liftSmall (X:=X) (Y:=Y) r)
  have sub:U≤T:=by
    change vectorSpan ℝ (fullBody X Y C)≤T
    rw[vectorSpan_def];apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,q,hq,rfl⟩
    exact T.sub_mem (body_range r p hp) (body_range r q hq)
  have uk:U≤LinearMap.ker (mass x0 y0):=by
    change vectorSpan ℝ (fullBody X Y C)≤_
    rw[vectorSpan_def];apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,q,hq,rfl⟩
    change mass x0 y0 (p-q)=0
    rw[map_sub,mass_on_body x0 y0 p hp,mass_on_body x0 y0 q hq,sub_self]
  have strict:U<T:=lt_of_le_of_ne sub (by
    intro e
    let a:X→C:=fun _=>r
    let b:Y→C:=fun _=>r
    have p:fullDet a b∈T:=body_range r _ (fullDet_mem a b)
    have z:=uk (e.symm ▸ p)
    change mass x0 y0 (fullDet a b)=0 at z
    have h:=det_mass a b x0 y0
    change mass x0 y0 (fullDet a b)=1 at h
    rw[h] at z; exact one_ne_zero z)
  have top:=Submodule.finrank_lt_finrank_of_lt strict
  have upper:=LinearMap.finrank_range_le (liftSmall (X:=X) (Y:=Y) r)
  change Module.finrank ℝ T≤_ at upper
  let m:=smallMass (X:=X) (Y:=Y) r
  have surj:Function.Surjective m:=fun t=>⟨fun _ _=>t,rfl⟩
  have md:=LinearMap.finrank_range_add_finrank_ker m
  rw[LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_self,small_dim] at md
  have low:=Submodule.finrank_mono (image_mass r x0 y0)
  have mapLe:Module.finrank ℝ (U.map (encode r x0 y0))≤Module.finrank ℝ U:=by
    have h:=LinearMap.finrank_range_le ((encode r x0 y0).comp U.subtype)
    have e:LinearMap.range ((encode r x0 y0).comp U.subtype)=U.map (encode r x0 y0):=by
      ext z;constructor
      · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
      · rintro ⟨x,hx,rfl⟩;exact ⟨⟨x,hx⟩,rfl⟩
    rwa[e] at h
  change Module.finrank ℝ (LinearMap.ker m)≤Module.finrank ℝ (U.map (encode r x0 y0)) at low
  rw[small_dim] at upper
  change Module.finrank ℝ U+1=_
  apply le_antisymm
  · exact (Nat.succ_le_of_lt top).trans upper
  · have h:=low.trans mapLe
    omega
#print axioms fullBody_dim
end
end InfiniteEquality

