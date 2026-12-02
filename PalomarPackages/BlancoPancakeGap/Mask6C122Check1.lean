module

public import Mask6C122Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask6C122P020 : checkPacked 6 95500000 valMask6C122 3 [0,1,2] [0,2,0]=true := rfl
theorem checkMask6C122P021 : checkPacked 6 95500000 valMask6C122 3 [0,0,2] [1,2,0]=true := rfl
theorem checkMask6C122P022 : checkPacked 6 95500000 valMask6C122 3 [0,0,1] [2,2,0]=true := rfl
theorem checkMask6C122P10 : checkPacked 6 95500000 valMask6C122 4 [0,0,2,2] [0,1]=true := rfl
end Pancake
