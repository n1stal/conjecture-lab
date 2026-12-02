module

public import Mask7C223Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask7C223P23 : checkPacked 7 88745500 valMask7C223 5 [0,0,0,0,2] [3,2]=true := rfl
theorem checkMask7C223P300 : checkPacked 7 88745500 valMask7C223 4 [0,0,2,2] [0,0,3]=true := rfl
theorem checkMask7C223P302 : checkPacked 7 88745500 valMask7C223 4 [0,0,0,2] [2,0,3]=true := rfl
theorem checkMask7C223P32 : checkPacked 7 88745500 valMask7C223 5 [0,0,0,0,2] [2,3]=true := rfl
end Pancake
