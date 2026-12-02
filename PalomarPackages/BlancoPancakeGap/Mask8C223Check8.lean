module

public import Mask8C223Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask8C223P23 : checkPacked 8 95500000 valMask8C223 6 [0,0,0,0,0,2] [3,2]=true := rfl
theorem checkMask8C223P3000 : checkPacked 8 95500000 valMask8C223 4 [0,0,2,2] [0,0,0,3]=true := rfl
theorem checkMask8C223P3002 : checkPacked 8 95500000 valMask8C223 4 [0,0,0,2] [2,0,0,3]=true := rfl
theorem checkMask8C223P302 : checkPacked 8 95500000 valMask8C223 5 [0,0,0,0,2] [2,0,3]=true := rfl
end Pancake
