import Conjectures.BalancedArrays.U24Pack

/-! Lower-ray cells. Each check generates signed polynomials from the
height recurrence, evaluates them by exact digit arithmetic, and checks
the independent bound which prevents carries at every difference. -/
namespace BalancedArrays.U24.Low

set_option maxHeartbeats 15000000

def band7 : Cell := ⟨77,86,56,17,true⟩
theorem band7_mid : packed band7 .mid = true := by decide +kernel

def band8 : Cell := ⟨85,96,59,18,false⟩
theorem band8_left : packed band8 .left = true := by decide +kernel
theorem band8_right : packed band8 .right = true := by decide +kernel

def band9 : Cell := ⟨95,104,67,18,false⟩
theorem band9_mid : packed band9 .mid = true := by decide +kernel

def band10 : Cell := ⟨103,114,75,21,true⟩
theorem band10_left : packed band10 .left = true := by decide +kernel
theorem band10_right : packed band10 .right = true := by decide +kernel

def band11 : Cell := ⟨113,122,84,21,true⟩
theorem band11_mid : packed band11 .mid = true := by decide +kernel

def band12 : Cell := ⟨121,132,93,22,false⟩
theorem band12_left : packed band12 .left = true := by decide +kernel
theorem band12_right : packed band12 .right = true := by decide +kernel

def band13 : Cell := ⟨130,139,106,24,false⟩
theorem band13_mid : packed band13 .mid = true := by decide +kernel

end BalancedArrays.U24.Low
