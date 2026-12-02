module
public import OrderedB
@[expose] public section
namespace OrderedPhylo
/-- All minors of the ordered phylogenetic tree triangle are nonnegative. -/
theorem ordered_triangle_tp : TP D := ordered_triangle_tp_proof
/-- All minors of the literal row reversal are nonnegative. -/
theorem ordered_reversed_tp : TP Drev := ordered_reversed_tp_proof
end OrderedPhylo
#print axioms OrderedPhylo.ordered_triangle_tp
#print axioms OrderedPhylo.ordered_reversed_tp
