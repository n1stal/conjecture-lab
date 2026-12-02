module

public import Mask10C2233Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask10C2233P033002 : checkPacked 10 95500000 valMask10C2233 4 [0,0,0,2] [2,0,0,3,3,0]=true := rfl
theorem checkMask10C2233P03302 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,0,2] [2,0,3,3,0]=true := rfl
theorem checkMask10C2233P0332 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,0,2] [2,3,3,0]=true := rfl
theorem checkMask10C2233P2000000 : checkPacked 10 95500000 valMask10C2233 3 [2,3,3] [0,0,0,0,0,0,2]=true := rfl
end Pancake
