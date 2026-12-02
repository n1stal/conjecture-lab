module

public import Mask7C223Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask7C223P2003 : checkPacked 7 88745500 valMask7C223 3 [0,0,2] [3,0,0,2]=true := rfl
theorem checkMask7C223P202 : checkPacked 7 88745500 valMask7C223 4 [0,0,0,3] [2,0,2]=true := rfl
theorem checkMask7C223P203 : checkPacked 7 88745500 valMask7C223 4 [0,0,0,2] [3,0,2]=true := rfl
theorem checkMask7C223P22 : checkPacked 7 88745500 valMask7C223 5 [0,0,0,0,3] [2,2]=true := rfl
end Pancake
