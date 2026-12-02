module

public import Mask6C122Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask6C122P12 : checkPacked 6 95500000 valMask6C122 4 [0,0,0,2] [2,1]=true := rfl
theorem checkMask6C122P200 : checkPacked 6 95500000 valMask6C122 3 [0,1,2] [0,0,2]=true := rfl
theorem checkMask6C122P201 : checkPacked 6 95500000 valMask6C122 3 [0,0,2] [1,0,2]=true := rfl
theorem checkMask6C122P202 : checkPacked 6 95500000 valMask6C122 3 [0,0,1] [2,0,2]=true := rfl
end Pancake
