module

public import Mask8C223Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask8C223P023 : checkPacked 8 95500000 valMask8C223 5 [0,0,0,0,2] [3,2,0]=true := rfl
theorem checkMask8C223P0300 : checkPacked 8 95500000 valMask8C223 4 [0,0,2,2] [0,0,3,0]=true := rfl
theorem checkMask8C223P0302 : checkPacked 8 95500000 valMask8C223 4 [0,0,0,2] [2,0,3,0]=true := rfl
theorem checkMask8C223P032 : checkPacked 8 95500000 valMask8C223 5 [0,0,0,0,2] [2,3,0]=true := rfl
end Pancake
