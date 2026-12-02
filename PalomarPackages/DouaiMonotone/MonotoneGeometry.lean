module
public import MonotoneCircuit
public import CircuitVolume
@[expose] public section
open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric
namespace DouaiSharp
variable {I C J:Type*} [DecidableEq I] [DecidableEq C]
theorem circuit_of_small_ridges {n:ℕ} {V:Type*} (A:Finset I) (u:I→Fin n→ℤ) (x:V→Fin n→ℤ)
    (a:I→ℝ) (M:I→I→ℝ)
    (ha:∀i∈A,0≤a i) (ht:(∑i∈A,a i)=1) (hbal:∀j,(∑i∈A,a i*(u i j:ℝ))=0)
    (hw:∀i∈A,∀v,DouaiVariance.dotZ (u i) (x v)≤1)
    (hu:∀i∈A,u i≠0) (hdist:∀i∈A,∀j∈A,i≠j→u i≠u j)
    (hsep:∀z:Fin n→ℤ,z≠0→∃v,0<DouaiVariance.dotZ z (x v))
    (hm:∀i∈A,∀j∈A,i≠j→0≤M i j) (mass:(∑i∈A,∑j∈A,M i j)=1)
    (psd:∀y:I→ℝ,(∑i∈A,∑j∈A,M i j*(y i*y j))≤(∑i∈A,a i*y i)^2) (hn:2≤n)
    (low:(∑i∈A,∑j∈A,if i=j then 0 else M i j*(latticeLength (u i) (u j):ℝ)^2)<1-cut n):
    GoodCircuit A u := by
  classical
  let c:=fun i=>fun j=>(u i j:ZMod 2)
  have g:=variance_ge_one_sub_penalty A c a M (fun i j=>(latticeLength (u i) (u j):ℝ)) ha hm mass psd (by
    intro i hi j hj hij _
    have hl := length_pos (hdist i hi j hj hij)
    by_cases h:c i=c j
    · simp [h]
      have hdvd := even_length (u:=u i) (v:=u j) (fun k=>congrFun h k)
      have h2: 2≤latticeLength (u i) (u j) := Nat.le_of_dvd hl hdvd
      have h2':(2:ℝ)≤latticeLength (u i) (u j):=by exact_mod_cast h2
      nlinarith [sq_nonneg ((latticeLength (u i) (u j):ℝ)-1)]
    · simp [h]
      have h1:(1:ℝ)≤latticeLength (u i) (u j):=by exact_mod_cast hl
      nlinarith [sq_nonneg ((latticeLength (u i) (u j):ℝ)-1)])
  by_contra no
  have high:cut n<penalty A c a:=by linarith
  let B:ℝ:=(cut n+penalty A c a)/2
  have hB:cut n<B:=by dsimp [B];linarith
  have L:=penalty_extremal A c (fun i j=>(u i j:ℝ)) B (by
    intro b hb h1 hv hi
    apply lt_of_le_of_lt _ hB
    by_contra! h
    exact no (terminal_high_circuit A u x b hb h1 hv hi hw hu hsep hn h)) a ha ht hbal
  dsimp [B] at L
  linarith

theorem small_ridge_volume {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u)
    (low:(∑i∈A,∑j∈A,if i=j then 0 else ridgeMatrix A i j*(latticeLength i j:ℝ)^2)<1-cut (n+2)):
    ((n+2).factorial:ℝ)*(volume (bodyOn P.normals)).toReal≤2*(den (n+2):ℝ):=by
  classical
  obtain ⟨a,unit,bal,rows,off⟩:=hv_weights_normalized P A sub same exp
  have mass:(∑i∈A,∑j∈A,ridgeMatrix A i j)=1:=by
    rw [←unit];apply sum_congr rfl;intro i hi;exact rows i hi
  have good:=circuit_of_small_ridges (I:=Fin (n+2)→ℤ) (V:=↥P.vertices) A id (fun v=>v.1)
    (areaWeight A) (ridgeMatrix A) a unit bal (by
    intro i hi v
    have H:=P.vertex_bound i (sub hi) v.1 v.2
    change (∑j,(i j:ℝ)*(v.1 j:ℝ))≤1 at H
    exact_mod_cast H
    ) (by
    intro i hi eq
    obtain ⟨x,hx,_⟩:=exp i hi
    change i=0 at eq;subst i
    have H:(castVec (0:Fin (n+2)→ℤ))=0:=by ext;simp [castVec]
    rw [H,zero_dotProduct] at hx;norm_num at hx
    ) (by intro i _ j _ eq;exact eq)
    (by intro z nz;obtain ⟨v,hv,gt⟩:=hv_separating_vertices P z nz;exact ⟨⟨v,hv⟩,gt⟩)
    off mass (hv_ridge_quadratic P A sub same exp) (by omega) low
  obtain ⟨p,b,mem,pos,tot,bal',ind,prod⟩:=good
  have V:=circuit_reflexive_volume P p b (fun j=>sub (mem j)) pos tot bal' ind
  apply V.trans
  have T:0<(2:ℝ)*(den (n+2):ℝ):=by exact_mod_cast Nat.mul_pos (by decide:0<2) (den_pos _)
  have PP:0<∏i:Fin (n+2),b i.castSucc:=prod_pos (fun i _=>pos _)
  rw [←one_div,div_le_iff₀ PP]
  have L:=(div_le_iff₀ T).mp prod
  linarith
end DouaiSharp
#print axioms DouaiSharp.small_ridge_volume
