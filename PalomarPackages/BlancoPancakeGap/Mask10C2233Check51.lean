module

public import Mask10C2233Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask10C2233P20302 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,0,3] [2,0,3,0,2]=true := rfl
theorem checkMask10C2233P20303 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,0,2] [3,0,3,0,2]=true := rfl
theorem checkMask10C2233P2032 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,0,3] [2,3,0,2]=true := rfl
theorem checkMask10C2233P2033 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,0,2] [3,3,0,2]=true := rfl
end Pancake
