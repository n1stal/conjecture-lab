module

public import Mask10C2233Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask10C2233P2000300 : checkPacked 10 95500000 valMask10C2233 3 [0,2,3] [0,0,3,0,0,0,2]=true := rfl
theorem checkMask10C2233P2000302 : checkPacked 10 95500000 valMask10C2233 3 [0,0,3] [2,0,3,0,0,0,2]=true := rfl
theorem checkMask10C2233P2000303 : checkPacked 10 95500000 valMask10C2233 3 [0,0,2] [3,0,3,0,0,0,2]=true := rfl
theorem checkMask10C2233P200032 : checkPacked 10 95500000 valMask10C2233 4 [0,0,0,3] [2,3,0,0,0,2]=true := rfl
end Pancake
