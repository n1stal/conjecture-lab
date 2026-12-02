module

public import Mask8C223Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask8C223P02003 : checkPacked 8 95500000 valMask8C223 3 [0,0,2] [3,0,0,2,0]=true := rfl
theorem checkMask8C223P0202 : checkPacked 8 95500000 valMask8C223 4 [0,0,0,3] [2,0,2,0]=true := rfl
theorem checkMask8C223P0203 : checkPacked 8 95500000 valMask8C223 4 [0,0,0,2] [3,0,2,0]=true := rfl
theorem checkMask8C223P022 : checkPacked 8 95500000 valMask8C223 5 [0,0,0,0,3] [2,2,0]=true := rfl
end Pancake
