module

public import Mask9C2233Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask9C2233P000030 : checkPacked 9 91338500 valMask9C2233 3 [2,2,3] [0,3,0,0,0,0]=true := rfl
theorem checkMask9C2233P000032 : checkPacked 9 91338500 valMask9C2233 3 [0,2,3] [2,3,0,0,0,0]=true := rfl
theorem checkMask9C2233P000033 : checkPacked 9 91338500 valMask9C2233 3 [0,2,2] [3,3,0,0,0,0]=true := rfl
theorem checkMask9C2233P000200 : checkPacked 9 91338500 valMask9C2233 3 [2,3,3] [0,0,2,0,0,0]=true := rfl
end Pancake
