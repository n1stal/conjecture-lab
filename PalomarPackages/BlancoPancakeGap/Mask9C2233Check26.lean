module

public import Mask9C2233Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask9C2233P20020 : checkPacked 9 91338500 valMask9C2233 4 [0,0,3,3] [0,2,0,0,2]=true := rfl
theorem checkMask9C2233P20023 : checkPacked 9 91338500 valMask9C2233 4 [0,0,0,3] [3,2,0,0,2]=true := rfl
theorem checkMask9C2233P200300 : checkPacked 9 91338500 valMask9C2233 3 [0,2,3] [0,0,3,0,0,2]=true := rfl
theorem checkMask9C2233P200302 : checkPacked 9 91338500 valMask9C2233 3 [0,0,3] [2,0,3,0,0,2]=true := rfl
end Pancake
