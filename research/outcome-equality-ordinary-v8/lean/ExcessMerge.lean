module
public import ExcessClean
@[expose] public section
namespace ExcessSharp
open InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
attribute [local instance] Classical.propDecidable
variable {n:ℕ}
def merge (i j:C n)(x:C n):C n:=if x=i then j else x
theorem merge_at(i j:C n):merge i j i=j:=by simp[merge]
theorem merge_else {i j x:C n}(h:x≠i):merge i j x=x:=by simp[merge,h]
theorem merge_no {i j:C n}(ne:i≠j)(x:C n):merge i j x≠i:=by
  by_cases h:x=i
  · subst x;simpa[merge] using ne.symm
  · simp[merge,h]
theorem merge_rel {i j:C n}(ne:i≠j)(x y:C n):
    merge i j x=merge i j y↔x=y∨(x=i∧y=j)∨(x=j∧y=i):=by
  by_cases a:x=i <;>by_cases b:y=i <;>simp_all[merge,eq_comm]
theorem merge_hits_other {i j x c:C n}(hc:c≠j)(he:merge i j x=c):x=c:=by
  by_cases h:x=i
  · subst x;rw[merge_at] at he;exact (hc he.symm).elim
  · simpa[merge,h] using he
theorem merge_tight (i j:C n)(ne:i≠j)(e:P→C n)(z:T→C n)
    (A:EAok (merge i j) e)(B:ABok (merge i j) z)(D:EBok e z):
    loss (w n) (aw (merge i j) e) (bw (merge i j) z)=1:=by
  rcases goes_total ne with g|g
  · apply tightAA _ _ _ _ i j ?_ ?_ A B D
    · intro H;exact H.2 g (by simp[merge,ne.symm])
    · intro x y notpair
      refine ⟨fun h=>congrArg (merge i j) h,?_⟩
      intro xy he
      rcases (merge_rel ne x y).mp he with h|⟨h1,h2⟩|⟨h1,h2⟩
      · exact goes_ne xy h
      · exact notpair (Prod.ext h1 h2)
      · subst x;subst y;exact goes_asym g xy
  · apply tightAA _ _ _ _ j i ?_ ?_ A B D
    · intro H;exact H.2 g (by simp[merge,ne.symm])
    · intro x y notpair
      refine ⟨fun h=>congrArg (merge i j) h,?_⟩
      intro xy he
      rcases (merge_rel ne x y).mp he with h|⟨h1,h2⟩|⟨h1,h2⟩
      · exact goes_ne xy h
      · subst x;subst y;exact goes_asym g xy
      · exact notpair (Prod.ext h1 h2)
def mergeSafe (i j:C n)(t:T):C n:=tag t (Classical.choose (tag_avoid t i j))
theorem mergeSafe_tag (i j:C n)(t:T):inTag t (mergeSafe i j t):=tag_mem t _
theorem mergeSafe_ne (i j:C n)(t:T):mergeSafe i j t≠i∧mergeSafe i j t≠j:=Classical.choose_spec (tag_avoid t i j)
theorem safeAB (i j:C n)(z:T→C n)(tagged:∀t,inTag t (z t))(no:∀t,z t≠j):
    ABok (merge i j) z:=by
  intro x t e
  have h:=merge_hits_other (no t) e
  exact h.symm ▸ tagged t
theorem spareEA (i j:C n)(ne:i≠j):EAok (merge i j) (fun _=>i):=by
  intro p x e;exact (merge_no ne x e.symm).elim
theorem spareEB (i:C n)(z:T→C n)(h:∀t,z t≠i):EBok (fun _=>i) z:=by
  intro p t;exact (h t).symm
theorem merge_spare (i j:C n)(ne:i≠j):
    loss (w n) (aw (merge i j) (fun _=>i)) (bw (merge i j) (mergeSafe i j))=1:=by
  apply merge_tight i j ne _ _ (spareEA i j ne)
  · exact safeAB _ _ _ (mergeSafe_tag i j) (fun t=>(mergeSafe_ne i j t).2)
  · exact spareEB _ _ (fun t=>(mergeSafe_ne i j t).1)

theorem tag_not_same_palette (r q:P)(ne:q≠r)(i:C n)(h:allowed r i)(t:T):tag t q≠i:=by
  intro e;exact allowed_disjoint ne (e ▸ tag_allowed t q) h
theorem merge_palette (i j h:C n)(r p q:P)(ne:i≠j)
    (ip:allowed r i)(jp:allowed r j)(qr:q≠r)(qp:q≠p)(hp:allowed p h)(hj:h≠j):
    loss (w n) (aw (merge i j) (Function.update (fun _:P=>i) p h))
      (bw (merge i j) (fun t=>tag t q))=1:=by
  classical
  apply merge_tight i j ne
  · intro x l e
    by_cases eq:x=p
    · subst x
      have E:merge i j l=h:=by simpa using e.symm
      have L:=merge_hits_other hj E
      exact L.symm ▸ hp
    · have E:i=merge i j l:=by simpa[Function.update_of_ne eq] using e
      exact (merge_no ne l E.symm).elim
  · exact safeAB _ _ _ (fun t=>tag_mem t q) (tag_not_same_palette r q qr j jp)
  · intro x t
    by_cases eq:x=p
    · subst x;intro e
      have E:h=tag (n:=n) t q:=by simpa using e
      exact allowed_disjoint qp (E.symm ▸ tag_allowed t q) hp
    · intro e
      have E:i=tag (n:=n) t q:=by simpa[Function.update_of_ne eq] using e
      exact tag_not_same_palette r q qr i ip t E.symm
theorem merge_palette_spare (i j:C n)(r q:P)(ne:i≠j)
    (ip:allowed r i)(jp:allowed r j)(qr:q≠r):
    loss (w n) (aw (merge i j) (fun _=>i)) (bw (merge i j) (fun t=>tag t q))=1:=by
  apply merge_tight i j ne _ _ (spareEA i j ne)
  · exact safeAB _ _ _ (fun t=>tag_mem t q) (tag_not_same_palette r q qr j jp)
  · exact spareEB _ _ (tag_not_same_palette r q qr i ip)
theorem merge_block_variant (i j v:C n)(ne:i≠j)(t:T)(iv:inTag t i)(jv:inTag t j)
    (tagged:inTag t v)(noti:v≠i)(either:v=j∨v≠j):
    loss (w n) (aw (merge i j) (fun _=>i))
      (bw (merge i j) (Function.update (mergeSafe i j) t v))=1:=by
  classical
  apply merge_tight i j ne _ _ (spareEA i j ne)
  · intro x s e
    by_cases eq:s=t
    · subst s
      have E:merge i j x=v:=by simpa using e
      by_cases z:x=i
      · subst x;exact iv
      · have xx:x=v:=by simpa[merge,z] using E
        exact xx.symm ▸ tagged
    · have E:merge i j x=mergeSafe i j s:=by simpa[Function.update_of_ne eq] using e
      exact safeAB i j _ (mergeSafe_tag i j) (fun t=>(mergeSafe_ne i j t).2) x s E
  · apply spareEB
    intro s
    by_cases eq:s=t
    · subst s;simpa using noti
    · simpa[Function.update_of_ne eq] using (mergeSafe_ne i j s).1
def hits (a:C n→C n)(c:C n):ℝ:=∑i,if a i=c then 1 else 0
theorem hits_id (c:C n):hits id c=1:=by simp[hits]
theorem hits_merge (i j c:C n):hits (merge i j) c=1+(if j=c then 1 else 0)-(if i=c then 1 else 0):=by
  classical
  have h:=sum_delta i (fun x=>if merge i j x=c then (1:ℝ) else 0) (fun x=>if x=c then 1 else 0)
    (by intro x hx;simp[merge,hx])
  change hits (merge i j) c-hits id c=_ at h
  rw[hits_id] at h
  simp[merge] at h
  linarith
theorem hits_drop {i j:C n}(ne:i≠j):hits (merge i j) i=0:=by rw[hits_merge];simp[ne.symm]
theorem hits_keep {i j:C n}(ne:i≠j):hits (merge i j) j=2:=by rw[hits_merge];norm_num[ne]
theorem hits_other {i j c:C n}(a:c≠i)(b:c≠j):hits (merge i j) c=1:=by rw[hits_merge];simp[a.symm,b.symm]
#print axioms merge_tight
#print axioms merge_block_variant
end
end ExcessSharp
