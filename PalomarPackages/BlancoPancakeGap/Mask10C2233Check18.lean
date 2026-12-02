module

public import Mask10C2233Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask10C2233P00233 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,0,2] [3,3,2,0,0]=true := rfl
theorem checkMask10C2233P0030000 : checkPacked 10 95500000 valMask10C2233 3 [2,2,3] [0,0,0,0,3,0,0]=true := rfl
theorem checkMask10C2233P0030002 : checkPacked 10 95500000 valMask10C2233 3 [0,2,3] [2,0,0,0,3,0,0]=true := rfl
theorem checkMask10C2233P0030003 : checkPacked 10 95500000 valMask10C2233 3 [0,2,2] [3,0,0,0,3,0,0]=true := rfl
end Pancake
