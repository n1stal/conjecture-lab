module

public import Mask10C2233Data

@[expose] public section
namespace Pancake
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checkMask10C2233P200033 : checkPacked 10 95500000 valMask10C2233 4 [0,0,0,2] [3,3,0,0,0,2]=true := rfl
theorem checkMask10C2233P200200 : checkPacked 10 95500000 valMask10C2233 4 [0,0,3,3] [0,0,2,0,0,2]=true := rfl
theorem checkMask10C2233P200203 : checkPacked 10 95500000 valMask10C2233 4 [0,0,0,3] [3,0,2,0,0,2]=true := rfl
theorem checkMask10C2233P20023 : checkPacked 10 95500000 valMask10C2233 5 [0,0,0,0,3] [3,2,0,0,2]=true := rfl
end Pancake
