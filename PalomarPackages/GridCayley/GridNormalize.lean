module

public import GridCheck

@[expose] public section
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
namespace GridCayley.Check
def reps : List (ℕ×ℕ) := [(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(1,10),(1,12),(1,13),(1,14),(1,16),(2,4),(2,6),(2,8),(2,10)]
def table : Array (ℕ×ℕ×ℕ) := #[(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(5,1,5),(1,1,8),(1,1,9),(1,1,10),(3,1,3),(1,1,12),(1,1,13),(1,1,14),(9,1,9),(1,1,16),(1,1,2),(1,1,2),(1,1,2),(11,1,12),(1,2,4),(7,1,14),(1,2,6),(5,1,10),(1,2,8),(15,1,4),(1,2,10),(3,1,6),(3,2,6),(13,1,8),(5,2,10),(9,1,16),(15,2,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(11,1,10),(7,1,13),(11,1,2),(11,1,9),(11,1,14),(11,1,3),(11,1,8),(3,1,9),(11,1,4),(13,1,5),(11,1,16),(11,1,5),(11,1,6),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(7,1,6),(11,2,10),(5,1,14),(9,2,4),(15,1,8),(7,2,6),(3,1,12),(9,2,6),(13,1,16),(9,2,10),(9,1,2),(9,2,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(7,1,8),(5,1,9),(7,1,12),(7,1,5),(7,1,2),(7,1,9),(7,1,16),(13,1,3),(7,1,4),(7,1,3),(7,1,10),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(5,1,4),(13,2,10),(15,1,12),(7,2,8),(3,1,16),(11,2,4),(13,1,10),(5,2,4),(9,1,14),(11,2,6),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(5,1,6),(15,1,3),(5,1,16),(3,1,13),(5,1,8),(5,1,3),(5,1,2),(9,1,5),(5,1,12),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(15,1,16),(13,2,6),(3,1,10),(3,2,10),(13,1,2),(5,2,6),(9,1,4),(13,2,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(15,1,14),(15,1,5),(15,1,10),(15,1,9),(15,1,6),(9,1,13),(15,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(3,1,4),(3,2,4),(13,1,6),(7,2,4),(9,1,12),(7,2,10),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(3,1,2),(3,1,5),(3,1,8),(9,1,3),(3,1,14),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(13,1,14),(3,2,8),(9,1,6),(15,2,10),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(13,1,12),(13,1,9),(13,1,4),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(9,1,10),(15,2,6),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(9,1,8),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2),(1,1,2)]
def normPair (a b:ℕ) : ℕ×ℕ×ℕ := table.getD (17*a+b) (1,1,2)
def validNorm (a b:ℕ) : Prop :=
 let t:=normPair a b
 t.1.Coprime 34 ∧ t.1<34 ∧ t.2∈reps ∧
 ∀ x:Fin 34, allowed a b x.val=allowed t.2.1 t.2.2 ((t.1*x.val)%34)

instance (a b:ℕ) : Decidable (validNorm a b) := by unfold validNorm; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem norm_valid : ∀ a b:Fin 17, 0<a.val → a.val<b.val → validNorm a.val b.val := by decide
#print axioms norm_valid

section Normalize
attribute [local irreducible] run search normPair table reps
theorem no_embedding_given_pair {a b:ℕ} (hRun:run a b=false)
 {S:Finset (ZMod 34)} {f:Point→ZMod 34} (E:Embeds 5 S f)
 (hS:∀ x:ZMod 34, x∈S ↔ x.val=17 ∨ x.val=a ∨ x.val=34-a ∨ x.val=b ∨ x.val=34-b) : False := by
 let g : P→ZMod 34 := fun p=>f (intPoint p)-f (intPoint (2,2))
 let l : P→ℕ := fun p=>(g p).val
 have hval : ∀ p:P,l p<34 := fun p=>ZMod.val_lt (g p)
 have hcenter : l (2,2)=0 := by simp [l,g]
 have hok : ∀ p q:P, p.1<5 ∧ p.2<5 → q.1<5 ∧ q.2<5 → p≠q →
   ok a b (p,l p) (q,l q)=true := by
   intro p q hp hq hpq
   have hp' := intPoint_mem hp
   have hq' := intPoint_mem hq
   have hdif : g p-g q=f (intPoint p)-f (intPoint q) := by unfold g; abel
   have hneq : l p≠l q := by
     intro h
     have hg : g p=g q := ZMod.val_injective 34 h
     have hf : f (intPoint p)=f (intPoint q) := sub_left_inj.mp hg
     have he := E.inj hp' hq' hf
     apply hpq
     apply Prod.ext
     · have H : (p.1:ℤ)=(q.1:ℤ) := congrArg Prod.fst he
       exact_mod_cast H
     · have H : (p.2:ℤ)=(q.2:ℤ) := congrArg Prod.snd he
       exact_mod_cast H
   have hAdj : adj p q=true ↔ allowed a b ((l p+34-l q)%34)=true := by
     rw [adj_equiv]
     have hE := E.adj (intPoint q) hq' (intPoint p) hp'
     have hequiv := (hS (f (intPoint p)-f (intPoint q)))
     rw [←hdif,val_diff] at hequiv
     have hx : Adj (intPoint p) (intPoint q) ↔ Adj (intPoint q) (intPoint p) :=
       ⟨adj_symm,adj_symm⟩
     rw [hx,←hE,←hdif,hequiv]
     simp [allowed,l]
   have hBool : adj p q=allowed a b ((l p+34-l q)%34) := Bool.eq_iff_iff.mpr hAdj
   simp [ok,hneq,hBool]
 have hcross : ∀ p∈order.tail,∀ z∈[((2,2),0)],ok a b (p,l p) z=true := by
   intro p hp z hz
   simp at hz; subst z
   have hh := order_good p hp
   simpa only [hcenter] using hok p (2,2) ⟨hh.1,hh.2.1⟩ (by decide) hh.2.2
 have hpair : (order.tail.map (fun p=>(p,l p))).Pairwise (fun p q=>ok a b q p=true) := by
   rw [List.pairwise_map]
   apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp order_nodup)
   intro p q hp hq hne
   have hh := order_good p hp
   have hh' := order_good q hq
   exact hok q p ⟨hh'.1,hh'.2.1⟩ ⟨hh.1,hh.2.1⟩ hne.symm
 have hs : run a b=true := by
   unfold run
   exact search_complete a b [((2,2),0)] order.tail l (fun p _=>hval p) (by simp) hcross hpair
 have hn : run a b=false := hRun
 rw [hs] at hn
 contradiction


def unitMul (u:(ZMod 34)ˣ) : ZMod 34≃+ZMod 34 where
 toEquiv := Units.mulLeft u
 map_add' x y := mul_add (u:ZMod 34) x y

theorem no_embedding_reps (hRepRuns:∀ p∈reps, run p.1 p.2=false)
 {S:Finset (ZMod 34)} {f:Point→ZMod 34} (E:Embeds 5 S f) (hd:S.card=5) : False := by
 obtain ⟨a,b,ha,hab,hb,hS⟩ := classify_S S hd E.zero E.sym
 let t := normPair a b
 have hv : validNorm a b := norm_valid ⟨a,by omega⟩ ⟨b,hb⟩ ha hab
 change t.1.Coprime 34 ∧ t.1<34 ∧ t.2∈reps ∧
   ∀ x:Fin 34, allowed a b x.val=allowed t.2.1 t.2.2 ((t.1*x.val)%34) at hv
 obtain ⟨hcop,hlt,hr,hv⟩ := hv
 let u := ZMod.unitOfCoprime t.1 hcop
 let e := unitMul u
 have E' := map_embedding E e
 have hmul : ∀ y:ZMod 34, (e y).val = (t.1*y.val)%34 := by
   intro y
   change ((u:ZMod 34)*y).val=_
   rw [ZMod.val_mul]
   have hu : (u:ZMod 34)=(t.1:ZMod 34) := ZMod.coe_unitOfCoprime _ _
   rw [hu,ZMod.val_natCast,Nat.mod_eq_of_lt hlt]
 have hS' : ∀ x:ZMod 34, x∈S.image e ↔ x.val=17 ∨ x.val=t.2.1 ∨
   x.val=34-t.2.1 ∨ x.val=t.2.2 ∨ x.val=34-t.2.2 := by
   intro x
   let y := e.symm x
   have hey : e y=x := e.apply_symm_apply x
   have hmem : x∈S.image e ↔ y∈S := by
     constructor
     · intro hx
       obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
       have he' : z=y := e.injective (he.trans hey.symm)
       rwa [←he']
     · intro hy
       exact Finset.mem_image.mpr ⟨y,hy,hey⟩
   have hz : allowed a b y.val=allowed t.2.1 t.2.2 ((t.1*y.val)%34) :=
     hv ⟨y.val,ZMod.val_lt y⟩
   rw [←hmul y,hey] at hz
   rw [hmem,hS]
   have hEq : allowed a b y.val=true ↔ allowed t.2.1 t.2.2 x.val=true := by rw [hz]
   simpa [allowed] using hEq
 exact no_embedding_given_pair (hRepRuns t.2 hr) E' hS'
end Normalize
#print axioms no_embedding_reps
end GridCayley.Check
