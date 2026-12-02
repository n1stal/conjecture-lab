module

public import GridCheck

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GridCayley.Check
 theorem case1_10 : run 1 10=false := by decide
#print axioms case1_10
end GridCayley.Check
