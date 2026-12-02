module
public import GerlingQuotient
@[expose] public section
namespace Gerling
open Finset

def graphOfEdges {n:ℕ}(es:List (ℕ×ℕ)):Graph n :=
  fun i j=>es.contains (min i.val j.val,max i.val j.val)
def graphA:Graph 8:=graphOfEdges [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]
def graphB:Graph 8:=graphOfEdges [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7)]
def graphQA:Graph 7:=graphOfEdges [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
def graphQB:Graph 7:=graphOfEdges [(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)]
theorem graphA_sym : ∀ i j,graphA i j=graphA j i := by decide
theorem graphA_clique : EarlierClique graphA := by unfold EarlierClique;decide
theorem graphB_sym : ∀ i j,graphB i j=graphB j i := by decide
theorem graphB_clique : EarlierClique graphB := by unfold EarlierClique;decide
theorem graphQA_sym : ∀ i j,graphQA i j=graphQA j i := by decide
theorem graphQA_clique : EarlierClique graphQA := by unfold EarlierClique;decide
theorem graphQB_sym : ∀ i j,graphQB i j=graphQB j i := by decide
theorem graphQB_clique : EarlierClique graphQB := by unfold EarlierClique;decide
theorem graphA_simple : ∀i,graphA i i=false := by decide
theorem graphA_autom : ∀i j,graphA (swap01 i) (swap01 j)=graphA i j := by decide
theorem graphA_quotient : QuotientExact graphA graphQA := by unfold QuotientExact;decide
theorem graphB_simple : ∀i,graphB i i=false := by decide
theorem graphB_autom : ∀i j,graphB (swap01 i) (swap01 j)=graphB i j := by decide
theorem graphB_quotient : QuotientExact graphB graphQB := by unfold QuotientExact;decide
end Gerling
