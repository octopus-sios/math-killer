import Conjectures.BalancedArrays.U24Pack

/-! Lower-ray cells. Each check generates signed polynomials from the
height recurrence, evaluates them by exact digit arithmetic, and checks
the independent bound which prevents carries at every difference. -/
namespace BalancedArrays.U24.Low

set_option maxHeartbeats 15000000

def band0 : Cell := ⟨15,26,14,6,false⟩
theorem band0_left : packed band0 .left = true := by decide +kernel
theorem band0_right : packed band0 .right = true := by decide +kernel

def band1 : Cell := ⟨25,32,20,6,false⟩
theorem band1_mid : packed band1 .mid = true := by decide +kernel

def band2 : Cell := ⟨31,42,26,9,true⟩
theorem band2_left : packed band2 .left = true := by decide +kernel
theorem band2_right : packed band2 .right = true := by decide +kernel

def band3 : Cell := ⟨41,50,32,9,true⟩
theorem band3_mid : packed band3 .mid = true := by decide +kernel

def band4 : Cell := ⟨49,60,39,10,false⟩
theorem band4_left : packed band4 .left = true := by decide +kernel
theorem band4_right : packed band4 .right = true := by decide +kernel

def band5 : Cell := ⟨59,68,45,12,false⟩
theorem band5_mid : packed band5 .mid = true := by decide +kernel

def band6 : Cell := ⟨67,78,51,13,true⟩
theorem band6_left : packed band6 .left = true := by decide +kernel
theorem band6_right : packed band6 .right = true := by decide +kernel

end BalancedArrays.U24.Low
