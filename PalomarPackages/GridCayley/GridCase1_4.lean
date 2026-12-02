module

public import GridCheck

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GridCayley.Check
 theorem case1_4 : run 1 4=false := by decide
#print axioms case1_4
end GridCayley.Check
