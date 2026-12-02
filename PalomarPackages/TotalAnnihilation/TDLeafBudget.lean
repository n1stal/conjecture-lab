module
public import TDLeafSetup
@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [LinearOrder V]

def liveCost (N:Finset V):ℕ:=if N.card=1 then 4 else if N.card=2 then 2 else 1

def degreeBudget (S:Finset V)(E:Finset (V×V))(v:V):ℕ:=
  if deg S E v=1 then 5 else if deg S E v=2 then 4 else 3

def nonleafBudget (S:Finset V)(E:Finset (V×V))(v:V):ℕ:=
  (if v∈leaves S E then 0 else degreeBudget S E v)+5*leafCount S E v

theorem degreeBudget_ge_three (S:Finset V)(E:Finset (V×V))(v:V):3≤degreeBudget S E v:=by
  unfold degreeBudget
  split_ifs <;> omega

theorem liveCost_le_four (N:Finset V):liveCost N≤4:=by
  unfold liveCost
  split_ifs <;> omega

theorem LeafSelection.point_budget {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E)
    (h:Good S E){v:V}(hv:v∈S):
    (if v∈supports S E then 6 else 0) + (if v∈freeVerts S E then 2 else 0) +
      (if v∈leafStar S E then 6 else 0) + (if v∈leafBad S E then 3 else 0) +
      (if v∈Q.U then 1 else 0) + (if v∈Q.labels then liveCost (liveNbr S E v) else 0)
      ≤nonleafBudget S E v:=by
  classical
  let k:=deg S E v
  let r:=leafCount S E v
  have hk:1≤k:=h.2.1 v hv
  have hrk:r≤k:=leafCount_le S E v
  have hZ:v∈leafStar S E→v∈supports S E:=fun hz=>(mem_filter.mp hz).1
  have hB:v∈leafBad S E→v∈supports S E:=fun hb=>(mem_filter.mp hb).1
  have hL:v∈leaves S E↔k=1:=by simp[leaves,hv,k]
  have hP:v∈supports S E↔0<r:=by simp[supports,hv,r]
  have hR:v∈freeVerts S E↔v∉leaves S E ∧ v∉supports S E:=by simp[freeVerts,hv]
  have hLb:=liveNbr_card S E v
  change (liveNbr S E v).card=k-r at hLb
  have hdb:3≤degreeBudget S E v:=degreeBudget_ge_three S E v
  by_cases hl:v∈leaves S E
  · have hp:v∉supports S E:=fun he=>disjoint_left.mp (support_disjoint h) hl he
    have hR':v∉freeVerts S E:=fun he=>(hR.mp he).1 hl
    have hz:v∉leafStar S E:=fun he=>hp (hZ he)
    have hb:v∉leafBad S E:=fun he=>hp (hB he)
    have hu:v∉Q.U:=fun he=>hR' (Q.hU he)
    have ht:=Q.no_leaf_label h hl
    simp[hl,hp,hR',hz,hb,hu,ht,nonleafBudget]
  · have h2:2≤k:=by
      have hne:k≠1:=fun he=>hl (hL.mpr he)
      omega
    by_cases hp:v∈supports S E
    · have hR':v∉freeVerts S E:=fun he=>(hR.mp he).2 hp
      have hu:v∉Q.U:=fun he=>hR' (Q.hU he)
      have hr:1≤r:=hP.mp hp
      by_cases hz:v∈leafStar S E
      · have he:r=k:=(mem_filter.mp hz).2
        have hb:v∉leafBad S E:=by
          intro hb
          have hrr:r=1:=(mem_filter.mp hb).2.2.1
          omega
        have ht:=Q.no_star_label h hz
        simp only[hp,ite_true,hR',ite_false,hz,hb,hu,ht,nonleafBudget,hl]
        change 6+0+6+0+0+0≤degreeBudget S E v+5*r
        omega
      · by_cases hb:v∈leafBad S E
        · have he:k=2:=(mem_filter.mp hb).2.1
          have hrr:r=1:=(mem_filter.mp hb).2.2.1
          have ht:=Q.no_bad_label h hb
          have hdb':degreeBudget S E v=4:=by simp[degreeBudget,show deg S E v=2 from he]
          simp only[hp,ite_true,hR',ite_false,hz,hb,hu,ht,nonleafBudget,hl,hdb']
          change 6+0+0+3+0+0≤4+5*r
          omega
        · have hcost4:=liveCost_le_four (liveNbr S E v)
          by_cases ht:v∈Q.labels
          · by_cases hrr:r=1
            · have hpk:k≠2:=by
                intro he
                have hd:Disjoint (nbr S E v) (supports S E):=
                  disjoint_left.mpr (fun u hn hu=>Q.label_undominated h.1 ht ((nbr_mem h.1 _ _).1 hn) (mem_union_left _ hu))
                exact hb (mem_filter.mpr ⟨hp,he,hrr,hd⟩)
              have hcard: (liveNbr S E v).card≠1:=by omega
              have hc:liveCost (liveNbr S E v)≤2:=by
                unfold liveCost
                rw[ite_eq_right hcard]
                split_ifs <;> omega
              simp only[hp,ite_true,hR',ite_false,hz,hb,hu,ht,nonleafBudget,hl]
              change 6+0+0+0+0+liveCost (liveNbr S E v)≤degreeBudget S E v+5*r
              omega
            · simp only[hp,ite_true,hR',ite_false,hz,hb,hu,ht,nonleafBudget,hl]
              change 6+0+0+0+0+liveCost (liveNbr S E v)≤degreeBudget S E v+5*r
              omega
          · simp only[hp,ite_true,hR',ite_false,hz,hb,hu,ht,nonleafBudget,hl]
            change 6+0+0+0+0+0≤degreeBudget S E v+5*r
            omega
    · have hR':v∈freeVerts S E:=hR.mpr ⟨hl,hp⟩
      have hz:v∉leafStar S E:=fun h=>hp (hZ h)
      have hb:v∉leafBad S E:=fun h=>hp (hB h)
      have hr:r=0:=by
        have hn:¬0<r:=fun he=>hp (hP.mpr he)
        omega
      by_cases hu:v∈Q.U
      · have ht:=Q.no_U_label h hu
        simp only[hp,ite_true,hR',ite_false,hz,hb,hu,ht,nonleafBudget,hl]
        change 0+2+0+0+1+0≤degreeBudget S E v+5*r
        omega
      · by_cases ht:v∈Q.labels
        · have hc:(liveNbr S E v).card=k:=by omega
          by_cases hk2:k=2
          · have hdb':degreeBudget S E v=4:=by simp[degreeBudget,show deg S E v=2 from hk2]
            have hcost:liveCost (liveNbr S E v)=2:=by simp[liveCost,hc,hk2]
            simp only[hp,ite_true,hR',ite_false,hz,hb,hu,ht,nonleafBudget,hl,hdb',hcost]
            change 0+2+0+0+0+2≤4+5*r
            omega
          · have hcost:liveCost (liveNbr S E v)=1:=by
              have hne:k≠1:=by omega
              simp[liveCost,hc,hk2,hne]
            simp only[hp,ite_true,hR',ite_false,hz,hb,hu,ht,nonleafBudget,hl,hcost]
            change 0+2+0+0+0+1≤degreeBudget S E v+5*r
            omega
        · simp only[hp,ite_true,hR',ite_false,hz,hb,hu,ht,nonleafBudget,hl]
          change 0+2+0+0+0+0≤degreeBudget S E v+5*r
          omega

end TotalAnnihilation
