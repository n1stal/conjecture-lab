module

public import Mask7C223Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask7C223P030 : checkPacked 7 88745500 valMask7C223 4 [0,0,2,2] [0,3,0]=true := rfl
theorem checkMask7C223P032 : checkPacked 7 88745500 valMask7C223 4 [0,0,0,2] [2,3,0]=true := rfl
theorem checkMask7C223P2000 : checkPacked 7 88745500 valMask7C223 3 [0,2,3] [0,0,0,2]=true := rfl
theorem checkMask7C223P2002 : checkPacked 7 88745500 valMask7C223 3 [0,0,3] [2,0,0,2]=true := rfl
end Pancake
