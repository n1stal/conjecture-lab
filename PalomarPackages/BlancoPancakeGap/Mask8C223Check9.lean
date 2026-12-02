module

public import Mask8C223Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask8C223P32 : checkPacked 8 95500000 valMask8C223 6 [0,0,0,0,0,2] [2,3]=true := rfl
end Pancake
