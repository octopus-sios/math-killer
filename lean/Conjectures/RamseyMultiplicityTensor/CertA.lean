import Conjectures.RamseyMultiplicityTensor.Chunks

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem Ap : pSum 16 (row false) = 5982 := by decide +kernel

theorem Aj : jSum 16 (row false) = 2956548 := by decide +kernel

theorem Ah : hSum 16 (row false) = 13743108 := by decide +kernel

private def auxAl : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => mass 16 (row false) x * mass 16 (row false) y * plusSum 16 (row false) (x ^^^ y))

private theorem sAl0 : chunk 0 auxAl = 8026638848 := by decide +kernel

private theorem sAl8 : chunk 8 auxAl = 24079916544 := by decide +kernel

private theorem sAl16 : chunk 16 auxAl = 8026638848 := by decide +kernel

private theorem sAl24 : chunk 24 auxAl = 8026638848 := by decide +kernel

private theorem sAl32 : chunk 32 auxAl = 8026638848 := by decide +kernel

private theorem sAl40 : chunk 40 auxAl = 8026638848 := by decide +kernel

private theorem sAl48 : chunk 48 auxAl = 24079916544 := by decide +kernel

private theorem sAl56 : chunk 56 auxAl = 19598460416 := by decide +kernel

theorem Al : lSum 16 (row false) = 107891487744 := by
  change tot 64 auxAl = _
  rw [chunks, sAl0, sAl8, sAl16, sAl24, sAl32, sAl40, sAl48, sAl56]

private def auxAr : ℕ → ℕ :=
  fun x => gate (special x) (over (trSum 16 (row false) x))

private theorem sAr0 : chunk 0 auxAr = 34966432 := by decide +kernel

private theorem sAr8 : chunk 8 auxAr = 104899296 := by decide +kernel

private theorem sAr16 : chunk 16 auxAr = 24179872 := by decide +kernel

private theorem sAr24 : chunk 24 auxAr = 24179872 := by decide +kernel

private theorem sAr32 : chunk 32 auxAr = 24179872 := by decide +kernel

private theorem sAr40 : chunk 40 auxAr = 24179872 := by decide +kernel

private theorem sAr48 : chunk 48 auxAr = 104899296 := by decide +kernel

private theorem sAr56 : chunk 56 auxAr = 223191904 := by decide +kernel

theorem Ar : rSum 16 (row false) = 564676416 := by
  change tot 64 auxAr = _
  rw [chunks, sAr0, sAr8, sAr16, sAr24, sAr32, sAr40, sAr48, sAr56]

private def auxAe : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => trSum 16 (row false) x y * plusSum 16 (row false) (x ^^^ y))

private theorem sAe0 : chunk 0 auxAe = 60107296608 := by decide +kernel

private theorem sAe8 : chunk 8 auxAe = 180321889824 := by decide +kernel

private theorem sAe16 : chunk 16 auxAe = 41565199968 := by decide +kernel

private theorem sAe24 : chunk 24 auxAe = 41565199968 := by decide +kernel

private theorem sAe32 : chunk 32 auxAe = 41565199968 := by decide +kernel

private theorem sAe40 : chunk 40 auxAe = 41565199968 := by decide +kernel

private theorem sAe48 : chunk 48 auxAe = 180321889824 := by decide +kernel

private theorem sAe56 : chunk 56 auxAe = 538952897376 := by decide +kernel

theorem Ae : eSum 16 (row false) = 1125964773504 := by
  change tot 64 auxAe = _
  rw [chunks, sAe0, sAe8, sAe16, sAe24, sAe32, sAe40, sAe48, sAe56]

private def auxAc : ℕ → ℕ :=
  fun z => gate (pos z) (tot 16 fun t => cv 16 (row false) z t * cv 16 (row false) z t)

private theorem sAc0 : chunk 0 auxAc = 755794321960 := by decide +kernel

private theorem sAc8 : chunk 8 auxAc = 96958230528 := by decide +kernel

private theorem sAc16 : chunk 16 auxAc = 96958230528 := by decide +kernel

private theorem sAc24 : chunk 24 auxAc = 32319410176 := by decide +kernel

private theorem sAc32 : chunk 32 auxAc = 96958230528 := by decide +kernel

private theorem sAc40 : chunk 40 auxAc = 32319410176 := by decide +kernel

private theorem sAc48 : chunk 48 auxAc = 32319410176 := by decide +kernel

private theorem sAc56 : chunk 56 auxAc = 32319410176 := by decide +kernel

theorem Acert : cSum 16 (row false) = 1175946654248 := by
  change tot 64 auxAc = _
  rw [chunks, sAc0, sAc8, sAc16, sAc24, sAc32, sAc40, sAc48, sAc56]

private def auxAf : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => gate (special (x ^^^ y)) (over fun z => gate (special (x ^^^ z) && special (y ^^^ z)) (fCell 16 (nz (row false)) (row false) x y z)))

private theorem sAf0 : chunk 0 auxAf = 152831420851328 := by decide +kernel

private theorem sAf8 : chunk 8 auxAf = 458494262553984 := by decide +kernel

private theorem sAf16 : chunk 16 auxAf = 36541638121024 := by decide +kernel

private theorem sAf24 : chunk 24 auxAf = 36541638121024 := by decide +kernel

private theorem sAf32 : chunk 32 auxAf = 36541638121024 := by decide +kernel

private theorem sAf40 : chunk 40 auxAf = 36541638121024 := by decide +kernel

private theorem sAf48 : chunk 48 auxAf = 458494262553984 := by decide +kernel

private theorem sAf56 : chunk 56 auxAf = 837240380498688 := by decide +kernel

theorem Af : fSum 16 (nz (row false)) (row false) = 2053226878942080 := by
  change tot 64 auxAf = _
  rw [chunks, sAf0, sAf8, sAf16, sAf24, sAf32, sAf40, sAf48, sAf56]

end RamseyTensor
