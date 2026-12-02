module

public import GridBase

@[expose] public section

set_option linter.unusedSectionVars false
namespace GridCayley
open Finset
variable {Γ:Type*} [AddCommGroup Γ] [DecidableEq Γ]

def center : Point := (2,2)
def dir (f:Point→Γ) (i:Fin 4) : Γ := f (around center i)-f center

theorem dir_mem {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f) (hr:5≤r) (i:Fin 4) :
    dir f i∈S := label_around_mem E (center_inner hr) i

theorem dir_inj {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f) (hr:5≤r) :
    Function.Injective (dir f) := label_around_inj E (center_inner hr)

theorem common_preimage {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) (i j:Fin 4) (u:Γ)
    (hi:u-dir f i∈S) (hj:u-dir f j∈S) :
    ∃ p∈grid r, f p=f center+u ∧ Adj (around center i) p ∧ Adj (around center j) p := by
  have hii : Inner r (around center i) := center_around_inner hr i
  have hjj : Inner r (around center j) := center_around_inner hr j
  obtain ⟨k,hk⟩ := saturated E hd hii _ hi
  let p := around (around center i) k
  have hp : p∈grid r := around_mem hii k
  have hfp : f p=f center+u := by
    calc
      f p=(f p-f (around center i))+f (around center i) := by abel
      _ = (u-dir f i)+f (around center i) := by rw [show f p-f (around center i)=u-dir f i from hk]
      _ = f center+u := by unfold dir; abel
  refine ⟨p,hp,hfp,around_adj _ _,?_⟩
  apply (E.adj _ (inner_mem hjj) p hp).mp
  rw [hfp]
  convert hj using 1
  unfold dir
  abel

theorem dir_opp_neg {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) (i:Fin 4) : dir f (opp i)=-dir f i := by
  let u := dir f i+dir f (opp i)
  have hi : u-dir f i∈S := by
    rw [show u-dir f i=dir f (opp i) by dsimp [u]; abel]
    exact dir_mem E hr _
  have hj : u-dir f (opp i)∈S := by
    rw [show u-dir f (opp i)=dir f i by dsimp [u]; abel]
    exact dir_mem E hr _
  obtain ⟨p,_,hfp,hpi,hpj⟩ := common_preimage E hr hd i (opp i) u hi hj
  have he : p=center := around_opp_common center p i hpi hpj
  rw [he] at hfp
  have hz : u=0 := by
    have hh := congrArg (fun x=>x-f center) hfp
    simpa [sub_add_cancel,add_sub_cancel_left] using hh.symm
  dsimp [u] at hz
  exact eq_neg_of_add_eq_zero_right hz

theorem dir_surj {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) {s:Γ} (hs:s∈S) : ∃ i, dir f i=s :=
  saturated E hd (center_inner hr) s hs

theorem no_involution {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) {s:Γ} (hs:s∈S) : s≠-s := by
  obtain ⟨i,hi⟩ := dir_surj E hr hd hs
  intro he
  have h : dir f (opp i)=dir f i := by rw [dir_opp_neg E hr hd,hi,←he]
  exact opp_ne i (dir_inj E hr h)

theorem common_nonzero_eq_sum {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) {s t u:Γ}
    (hs:s∈S) (ht:t∈S) (hst:s≠t) (hu:u≠0) (hus:u-s∈S) (hut:u-t∈S) :
    u=s+t := by
  obtain ⟨i,hi⟩ := dir_surj E hr hd hs
  obtain ⟨j,hj⟩ := dir_surj E hr hd ht
  have hij : i≠j := by
    intro he
    apply hst
    rw [←hi,←hj,he]
  obtain ⟨p,hp,hfp,hpi,hpj⟩ := common_preimage E hr hd i j u (by rwa [hi]) (by rwa [hj])
  have hpne : p≠center := by
    intro he
    apply hu
    rw [he] at hfp
    have hh := congrArg (fun x=>x-f center) hfp
    simpa [sub_add_cancel,add_sub_cancel_left] using hh.symm
  have hst0 : s+t≠0 := by
    intro he
    have htneg : t=-s := eq_neg_of_add_eq_zero_right he
    have hdir : dir f j=dir f (opp i) := by rw [hj,dir_opp_neg E hr hd,hi,htneg]
    have hjopp := dir_inj E hr hdir
    rw [hjopp] at hpj
    exact hpne (around_opp_common center p i hpi hpj)
  have ha : s+t-dir f i∈S := by rw [hi,show s+t-s=t by abel]; exact ht
  have hb : s+t-dir f j∈S := by rw [hj,show s+t-t=s by abel]; exact hs
  obtain ⟨q,hq,hfq,hqi,hqj⟩ := common_preimage E hr hd i j (s+t) ha hb
  have hqne : q≠center := by
    intro he
    apply hst0
    rw [he] at hfq
    have hh := congrArg (fun x=>x-f center) hfq
    simpa [sub_add_cancel,add_sub_cancel_left] using hh.symm
  have he : p=q := around_common_unique center p q i j hij hpi hpj hqi hqj hpne hqne
  rw [he,hfq] at hfp
  exact add_left_cancel hfp.symm

/-- Any four-cycle in the embedded grid is a group parallelogram. -/
theorem parallelogram {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) {v w x y:Point}
    (hv:v∈grid r) (hw:w∈grid r) (hx:x∈grid r) (hy:y∈grid r)
    (hvw:Adj v w) (hvx:Adj v x) (hwy:Adj w y) (hxy:Adj x y)
    (hne:w≠x) (hneq:y≠v) :
    f y=f w+f x-f v := by
  let s := f w-f v
  let t := f x-f v
  let u := f y-f v
  have hs : s∈S := (E.adj v hv w hw).mpr hvw
  have ht : t∈S := (E.adj v hv x hx).mpr hvx
  have hst : s≠t := by
    intro h
    exact hne (E.inj hw hx (sub_left_inj.mp h))
  have hu : u≠0 := by
    intro h
    exact hneq (E.inj hy hv (sub_eq_zero.mp h))
  have hus : u-s∈S := by
    have h := (E.adj w hw y hy).mpr hwy
    convert h using 1
    dsimp [u,s]; abel
  have hut : u-t∈S := by
    have h := (E.adj x hx y hy).mpr hxy
    convert h using 1
    dsimp [u,t]; abel
  have h := common_nonzero_eq_sum E hr hd hs ht hst hu hus hut
  change f y-f v=(f w-f v)+(f x-f v) at h
  calc
    f y = (f y-f v)+f v := by abel
    _ = f w+f x-f v := by rw [h]; abel


theorem opposite_of_three {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) {s t v:Γ}
    (hs:s∈S) (ht:t∈S) (hv:v∈S)
    (hst:s≠t) (hsv:s≠v) (htv:t≠v)
    (hsum:s+v≠0) (htum:t+v≠0) :
    s+t=0 := by
  obtain ⟨i,hi⟩ := dir_surj E hr hd hs
  obtain ⟨j,hj⟩ := dir_surj E hr hd ht
  obtain ⟨k,hk⟩ := dir_surj E hr hd hv
  have hij : i≠j := by intro he; apply hst; rw [←hi,←hj,he]
  have hik : i≠k := by intro he; apply hsv; rw [←hi,←hk,he]
  have hjk : j≠k := by intro he; apply htv; rw [←hj,←hk,he]
  have hiopp : i≠opp k := by
    intro he
    apply hsum
    rw [←hi,←hk,he,dir_opp_neg E hr hd]
    abel
  have hjopp : j≠opp k := by
    intro he
    apply htum
    rw [←hj,←hk,he,dir_opp_neg E hr hd]
    abel
  have he : j=opp i := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [opp] at hij hik hjk hiopp hjopp ⊢
  rw [←hi,←hj,he,dir_opp_neg E hr hd]
  abel

theorem square_eq {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) (i j:ℤ)
    (hi:0≤i) (hi':i+1<(r:ℤ)) (hj:0≤j) (hj':j+1<(r:ℤ)) :
    f (i+1,j+1)=f (i+1,j)+f (i,j+1)-f (i,j) := by
  apply parallelogram E hr hd
  all_goals first | (rw [mem_grid]; simp; omega) | (unfold Adj; simp) | (simp [Prod.ext_iff])

theorem square_hdiff {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) (i j:ℤ)
    (hi:0≤i) (hi':i+1<(r:ℤ)) (hj:0≤j) (hj':j+1<(r:ℤ)) :
    f (i+1,j+1)-f (i,j+1)=f (i+1,j)-f (i,j) := by
  rw [square_eq E hr hd i j hi hi' hj hj']
  abel

theorem square_vdiff {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) (i j:ℤ)
    (hi:0≤i) (hi':i+1<(r:ℤ)) (hj:0≤j) (hj':j+1<(r:ℤ)) :
    f (i+1,j+1)-f (i+1,j)=f (i,j+1)-f (i,j) := by
  rw [square_eq E hr hd i j hi hi' hj hj']
  abel

theorem bottom_hdiff {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) (i:ℤ) (hi:0≤i) (hi':i+2<(r:ℤ)) :
    f (i+2,0)-f (i+1,0)=f (i+1,0)-f (i,0) := by
  let v : Point := (i+1,0)
  let w : Point := (i+2,0)
  let x : Point := (i,0)
  let u : Point := (i+1,1)
  let y : Point := (i+2,1)
  let z : Point := (i,1)
  have hv:v∈grid r := by rw [mem_grid]; dsimp [v]; omega
  have hw:w∈grid r := by rw [mem_grid]; dsimp [w]; omega
  have hx:x∈grid r := by rw [mem_grid]; dsimp [x]; omega
  have hu:u∈grid r := by rw [mem_grid]; dsimp [u]; omega
  have hy:y∈grid r := by rw [mem_grid]; dsimp [y]; omega
  have hz:z∈grid r := by rw [mem_grid]; dsimp [z]; omega
  have hvw:Adj v w := by dsimp [v,w,Adj]; omega
  have hvx:Adj v x := by dsimp [v,x,Adj]; omega
  have hvu:Adj v u := by dsimp [v,u,Adj]; omega
  have hwy:Adj w y := by dsimp [w,y,Adj]; omega
  have huy:Adj u y := by dsimp [u,y,Adj]; omega
  have hxz:Adj x z := by dsimp [x,z,Adj]; omega
  have huz:Adj u z := by dsimp [u,z,Adj]; omega
  have hwu:w≠u := by dsimp [w,u]; simp
  have hxu:x≠u := by dsimp [x,u]; simp
  have hyv:y≠v := by dsimp [y,v]; simp
  have hzv:z≠v := by dsimp [z,v]; simp
  have hwx:w≠x := by dsimp [w,x]; simp
  have h₁ := parallelogram E hr hd hv hw hu hy hvw hvu hwy huy hwu hyv
  have h₂ := parallelogram E hr hd hv hx hu hz hvx hvu hxz huz hxu hzv
  let s := f w-f v
  let t := f x-f v
  let a := f u-f v
  have hs:s∈S := (E.adj v hv w hw).mpr hvw
  have ht:t∈S := (E.adj v hv x hx).mpr hvx
  have ha:a∈S := (E.adj v hv u hu).mpr hvu
  have hst:s≠t := by intro he; exact hwx (E.inj hw hx (sub_left_inj.mp he))
  have hsa:s≠a := by intro he; exact hwu (E.inj hw hu (sub_left_inj.mp he))
  have hta:t≠a := by intro he; exact hxu (E.inj hx hu (sub_left_inj.mp he))
  have hsum:s+a≠0 := by
    intro he
    apply hyv
    apply E.inj hy hv
    rw [h₁]
    dsimp [s,a] at he
    calc
      f w+f u-f v = (f w-f v)+(f u-f v)+f v := by abel
      _ = f v := by rw [he,zero_add]
  have htsum:t+a≠0 := by
    intro he
    apply hzv
    apply E.inj hz hv
    rw [h₂]
    dsimp [t,a] at he
    calc
      f x+f u-f v = (f x-f v)+(f u-f v)+f v := by abel
      _ = f v := by rw [he,zero_add]
  have he := opposite_of_three E hr hd hs ht ha hst hsa hta hsum htsum
  dsimp [s,t,w,v,x] at he
  calc
    f (i+2,0)-f (i+1,0) =
        (f (i+2,0)-f (i+1,0))+(f (i,0)-f (i+1,0))+(f (i+1,0)-f (i,0)) := by abel
    _ = _ := by rw [he,zero_add]


def transpose (v:Point) :Point := (v.2,v.1)

theorem transpose_mem {r:ℕ} {v:Point} (h:v∈grid r) : transpose v∈grid r := by
  rw [mem_grid] at h ⊢
  unfold transpose
  omega

theorem transpose_adj {u v:Point} : Adj (transpose u) (transpose v) ↔ Adj u v := by
  unfold transpose Adj
  omega

theorem transpose_embeds {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f) :
    Embeds r S (f ∘ transpose) where
  inj := by
    intro u hu v hv he
    have hh := E.inj (transpose_mem hu) (transpose_mem hv) he
    simpa [transpose,Prod.ext_iff,and_comm] using hh
  adj := by
    intro u hu v hv
    exact (E.adj _ (transpose_mem hu) _ (transpose_mem hv)).trans transpose_adj
  sym := E.sym
  zero := E.zero

theorem left_vdiff {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) (j:ℤ) (hj:0≤j) (hj':j+2<(r:ℤ)) :
    f (0,j+2)-f (0,j+1)=f (0,j+1)-f (0,j) := by
  simpa [Function.comp_def,transpose] using bottom_hdiff (transpose_embeds E) hr hd j hj hj'

theorem int_const (g:ℤ→Γ) (N:ℤ) (hstep:∀ i:ℤ,0≤i→i+1<N→g (i+1)=g i)
    (i:ℤ) (hi:0≤i) (hiN:i<N) : g i=g 0 := by
  have aux : ∀ n:ℕ, (n:ℤ)<N →g (n:ℤ)=g 0 := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      rw [Int.natCast_succ]
      exact (hstep n (by omega) (by omega)).trans (ih (by omega))
  have he : (i.toNat:ℤ)=i := Int.toNat_of_nonneg hi
  rw [←he]
  exact aux _ (by omega)

theorem horizontal_step {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) (i j:ℤ)
    (hi:0≤i) (hi':i+1<(r:ℤ)) (hj:0≤j) (hj':j<(r:ℤ)) :
    f (i+1,j)-f (i,j)=f (1,0)-f (0,0) := by
  have H₁ := int_const (fun y=>f (i+1,y)-f (i,y)) r
    (fun y hy hy' => square_hdiff E hr hd i y hi hi' hy hy') j hj hj'
  have H₂ := int_const (fun x=>f (x+1,0)-f (x,0)) ((r:ℤ)-1)
    (fun x hx hx' => by
      have h := bottom_hdiff E hr hd x hx (by omega)
      simpa only [show x+1+1=x+2 by omega] using h) i hi (by omega)
  exact H₁.trans (by simpa using H₂)

theorem vertical_step {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) (i j:ℤ)
    (hi:0≤i) (hi':i<(r:ℤ)) (hj:0≤j) (hj':j+1<(r:ℤ)) :
    f (i,j+1)-f (i,j)=f (0,1)-f (0,0) := by
  simpa [Function.comp_def,transpose] using horizontal_step (transpose_embeds E) hr hd j i hj hj' hi hi'

theorem int_affine (g:ℤ→Γ) (a:Γ) (N:ℤ)
    (hstep:∀ i:ℤ,0≤i→i+1<N→g (i+1)-g i=a)
    (i:ℤ) (hi:0≤i) (hiN:i<N) : g i=g 0+i • a := by
  have aux : ∀ n:ℕ, (n:ℤ)<N → g (n:ℤ)=g 0+(n:ℤ) • a := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
      intro hn
      have h := hstep n (by omega) (by omega)
      rw [Int.natCast_succ,add_zsmul,one_zsmul]
      calc
        g ((n:ℤ)+1) = (g ((n:ℤ)+1)-g n)+g n := by abel
        _ = g 0+((n:ℤ) • a+a) := by rw [h,ih (by omega)]; abel
  have he : (i.toNat:ℤ)=i := Int.toNat_of_nonneg hi
  rw [←he]
  exact aux _ (by omega)

theorem affine {r:ℕ} {S:Finset Γ} {f:Point→Γ} (E:Embeds r S f)
    (hr:5≤r) (hd:S.card=4) (i j:ℤ)
    (hi:0≤i) (hi':i<(r:ℤ)) (hj:0≤j) (hj':j<(r:ℤ)) :
    f (i,j)=f (0,0)+i • (f (1,0)-f (0,0))+j • (f (0,1)-f (0,0)) := by
  have h₁ := int_affine (fun x=>f (x,0)) (f (1,0)-f (0,0)) r
    (fun x hx hx' => horizontal_step E hr hd x 0 hx hx' (by omega) (by omega)) i hi hi'
  have h₂ := int_affine (fun y=>f (i,y)) (f (0,1)-f (0,0)) r
    (fun y hy hy' => vertical_step E hr hd i y hi hi' hy hy') j hj hj'
  rw [h₂,h₁]

end GridCayley

