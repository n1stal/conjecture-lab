module

public import GridCheck

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GridCayley.Check
 theorem case1_12 : run 1 12=false := by decide
#print axioms case1_12
end GridCayley.Check
