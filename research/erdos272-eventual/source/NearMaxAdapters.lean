/- Literal independently authored target; structural input now supplied by
LicensedDenseStructure and LicensedDenseAvoiders. -/
module
public import Erdos272Prior
@[expose] public section
namespace Erdos272Eventual
/-- Exact candidate maximum and star-kernel threshold. -/
def targetSize (n : ℕ) : ℕ := n.choose 2 + 1 + (n-1)/4
end Erdos272Eventual
