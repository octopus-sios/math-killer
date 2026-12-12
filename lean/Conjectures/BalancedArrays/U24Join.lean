import Conjectures.BalancedArrays.U24Pack

/-! Lower-ray cells. Each check generates signed polynomials from the
height recurrence, evaluates them by exact digit arithmetic, and checks
the independent bound which prevents carries at every difference. -/
namespace BalancedArrays.U24.Low

set_option maxHeartbeats 15000000

def band14 : Cell := ⟨138,149,109,25,true⟩
theorem band14_left : packed band14 .left = true := by decide +kernel
theorem band14_right : packed band14 .right = true := by decide +kernel

def band15 : Cell := ⟨147,156,119,27,true⟩
theorem band15_mid : packed band15 .mid = true := by decide +kernel

def band16 : Cell := ⟨154,165,127,28,false⟩
theorem band16_left : packed band16 .left = true := by decide +kernel
theorem band16_right : packed band16 .right = true := by decide +kernel

end BalancedArrays.U24.Low
