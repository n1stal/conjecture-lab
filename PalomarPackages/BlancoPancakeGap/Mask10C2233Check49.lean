module

public import Mask10C2233Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask10C2233P202003 : checkPacked 10 95500000 valMask10C2233 4 [0,0,0,3] [3,0,0,2,0,2]=true := rfl
theorem checkMask10C2233P20203 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,0,3] [3,0,2,0,2]=true := rfl
theorem checkMask10C2233P2023 : checkPacked 10 95500000 valMask10C2233 6 [0,0,0,0,0,3] [3,2,0,2]=true := rfl
theorem checkMask10C2233P2030000 : checkPacked 10 95500000 valMask10C2233 3 [0,2,3] [0,0,0,0,3,0,2]=true := rfl
end Pancake
