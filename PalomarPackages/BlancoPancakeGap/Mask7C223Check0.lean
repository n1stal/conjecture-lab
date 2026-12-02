module

public import Mask7C223Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask7C223P0000 : checkPacked 7 88745500 valMask7C223 3 [2,2,3] [0,0,0,0]=true := rfl
theorem checkMask7C223P0002 : checkPacked 7 88745500 valMask7C223 3 [0,2,3] [2,0,0,0]=true := rfl
theorem checkMask7C223P0003 : checkPacked 7 88745500 valMask7C223 3 [0,2,2] [3,0,0,0]=true := rfl
theorem checkMask7C223P0020 : checkPacked 7 88745500 valMask7C223 3 [0,2,3] [0,2,0,0]=true := rfl
end Pancake
