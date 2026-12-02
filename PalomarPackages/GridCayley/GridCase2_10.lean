module

public import GridCheck

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GridCayley.Check
 theorem case2_10 : run 2 10=false := by decide
#print axioms case2_10
end GridCayley.Check
