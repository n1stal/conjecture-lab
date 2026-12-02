module

public import Mask9C2233Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask9C2233P23002 : checkPacked 9 91338500 valMask9C2233 4 [0,0,0,3] [2,0,0,3,2]=true := rfl
theorem checkMask9C2233P23003 : checkPacked 9 91338500 valMask9C2233 4 [0,0,0,2] [3,0,0,3,2]=true := rfl
theorem checkMask9C2233P2302 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,0,3] [2,0,3,2]=true := rfl
theorem checkMask9C2233P2303 : checkPacked 9 91338500 valMask9C2233 5 [0,0,0,0,2] [3,0,3,2]=true := rfl
end Pancake
