module

public import GridCheck

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GridCayley.Check
 theorem case1_13 : run 1 13=false := by decide
#print axioms case1_13
end GridCayley.Check
