import Conjectures.RamseyMultiplicityTensor.Chunks

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem Wp : pSum 16 (wrow rad (rad^7)) = 7 + 96 * rad^1 + 9 * rad^7 := by decide +kernel

theorem Wj : jSum 16 (wrow rad (rad^7)) = 49 + 768 * rad^2 + 126 * rad^7 + 81 * rad^14 := by decide +kernel

theorem Wh : hSum 16 (wrow rad (rad^7)) = 49 + 4608 * rad^2 + 126 * rad^7 + 81 * rad^14 := by decide +kernel

private def auxWl : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => mass 16 (wrow rad (rad^7)) x * mass 16 (wrow rad (rad^7)) y * plusSum 16 (wrow rad (rad^7)) (x ^^^ y))

private theorem sWl0 : chunk 0 auxWl = 5376 * rad^2 + 40960 * rad^3 + 6912 * rad^9 := by decide +kernel

private theorem sWl8 : chunk 8 auxWl = 16128 * rad^2 + 122880 * rad^3 + 20736 * rad^9 := by decide +kernel

private theorem sWl16 : chunk 16 auxWl = 5376 * rad^2 + 40960 * rad^3 + 6912 * rad^9 := by decide +kernel

private theorem sWl24 : chunk 24 auxWl = 5376 * rad^2 + 40960 * rad^3 + 6912 * rad^9 := by decide +kernel

private theorem sWl32 : chunk 32 auxWl = 5376 * rad^2 + 40960 * rad^3 + 6912 * rad^9 := by decide +kernel

private theorem sWl40 : chunk 40 auxWl = 5376 * rad^2 + 40960 * rad^3 + 6912 * rad^9 := by decide +kernel

private theorem sWl48 : chunk 48 auxWl = 16128 * rad^2 + 122880 * rad^3 + 20736 * rad^9 := by decide +kernel

private theorem sWl56 : chunk 56 auxWl = 37632 * rad^2 + 40960 * rad^3 + 48384 * rad^9 := by decide +kernel

theorem Wl : lSum 16 (wrow rad (rad^7)) = 96768 * rad^2 + 491520 * rad^3 + 124416 * rad^9 := by
  change tot 64 auxWl = _
  rw [chunks, sWl0, sWl8, sWl16, sWl24, sWl32, sWl40, sWl48, sWl56]
  ring

private def auxWr : ℕ → ℕ :=
  fun x => gate (special x) (over (trSum 16 (wrow rad (rad^7)) x))

private theorem sWr0 : chunk 0 auxWr = 80 * rad^2 + 48 * rad^9 := by decide +kernel

private theorem sWr8 : chunk 8 auxWr = 240 * rad^2 + 144 * rad^9 := by decide +kernel

private theorem sWr16 : chunk 16 auxWr = 80 * rad^2 + 48 * rad^9 := by decide +kernel

private theorem sWr24 : chunk 24 auxWr = 80 * rad^2 + 48 * rad^9 := by decide +kernel

private theorem sWr32 : chunk 32 auxWr = 80 * rad^2 + 48 * rad^9 := by decide +kernel

private theorem sWr40 : chunk 40 auxWr = 80 * rad^2 + 48 * rad^9 := by decide +kernel

private theorem sWr48 : chunk 48 auxWr = 240 * rad^2 + 144 * rad^9 := by decide +kernel

private theorem sWr56 : chunk 56 auxWr = 560 * rad^2 + 336 * rad^9 := by decide +kernel

theorem Wr : rSum 16 (wrow rad (rad^7)) = 1440 * rad^2 + 864 * rad^9 := by
  change tot 64 auxWr = _
  rw [chunks, sWr0, sWr8, sWr16, sWr24, sWr32, sWr40, sWr48, sWr56]
  ring

private def auxWe : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => trSum 16 (wrow rad (rad^7)) x y * plusSum 16 (wrow rad (rad^7)) (x ^^^ y))

private theorem sWe0 : chunk 0 auxWe = 280 * rad^2 + 1920 * rad^3 + 528 * rad^9 + 1152 * rad^10 + 216 * rad^16 := by decide +kernel

private theorem sWe8 : chunk 8 auxWe = 840 * rad^2 + 5760 * rad^3 + 1584 * rad^9 + 3456 * rad^10 + 648 * rad^16 := by decide +kernel

private theorem sWe16 : chunk 16 auxWe = 280 * rad^2 + 1920 * rad^3 + 528 * rad^9 + 1152 * rad^10 + 216 * rad^16 := by decide +kernel

private theorem sWe24 : chunk 24 auxWe = 280 * rad^2 + 1920 * rad^3 + 528 * rad^9 + 1152 * rad^10 + 216 * rad^16 := by decide +kernel

private theorem sWe32 : chunk 32 auxWe = 280 * rad^2 + 1920 * rad^3 + 528 * rad^9 + 1152 * rad^10 + 216 * rad^16 := by decide +kernel

private theorem sWe40 : chunk 40 auxWe = 280 * rad^2 + 1920 * rad^3 + 528 * rad^9 + 1152 * rad^10 + 216 * rad^16 := by decide +kernel

private theorem sWe48 : chunk 48 auxWe = 840 * rad^2 + 5760 * rad^3 + 1584 * rad^9 + 3456 * rad^10 + 648 * rad^16 := by decide +kernel

private theorem sWe56 : chunk 56 auxWe = 280 * rad^2 + 24960 * rad^3 + 528 * rad^9 + 14976 * rad^10 + 216 * rad^16 := by decide +kernel

theorem We : eSum 16 (wrow rad (rad^7)) = 3360 * rad^2 + 46080 * rad^3 + 6336 * rad^9 + 27648 * rad^10 + 2592 * rad^16 := by
  change tot 64 auxWe = _
  rw [chunks, sWe0, sWe8, sWe16, sWe24, sWe32, sWe40, sWe48, sWe56]
  ring

private def auxWc : ℕ → ℕ :=
  fun z => gate (pos z) (tot 16 fun t => cv 16 (wrow rad (rad^7)) z t * cv 16 (wrow rad (rad^7)) z t)

private theorem sWc0 : chunk 0 auxWc = 181 + 5568 * rad^2 + 51200 * rad^4 + 648 * rad^7 + 10368 * rad^9 + 1674 * rad^14 + 8640 * rad^16 + 1152 * rad^21 + 441 * rad^28 := by decide +kernel

private theorem sWc8 : chunk 8 auxWc = 12288 * rad^4 := by decide +kernel

private theorem sWc16 : chunk 16 auxWc = 12288 * rad^4 := by decide +kernel

private theorem sWc24 : chunk 24 auxWc = 4096 * rad^4 := by decide +kernel

private theorem sWc32 : chunk 32 auxWc = 12288 * rad^4 := by decide +kernel

private theorem sWc40 : chunk 40 auxWc = 4096 * rad^4 := by decide +kernel

private theorem sWc48 : chunk 48 auxWc = 4096 * rad^4 := by decide +kernel

private theorem sWc56 : chunk 56 auxWc = 4096 * rad^4 := by decide +kernel

theorem Wc : cSum 16 (wrow rad (rad^7)) = 181 + 5568 * rad^2 + 104448 * rad^4 + 648 * rad^7 + 10368 * rad^9 + 1674 * rad^14 + 8640 * rad^16 + 1152 * rad^21 + 441 * rad^28 := by
  change tot 64 auxWc = _
  rw [chunks, sWc0, sWc8, sWc16, sWc24, sWc32, sWc40, sWc48, sWc56]
  ring

private def auxWf : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => gate (special (x ^^^ y)) (over fun z => gate (special (x ^^^ z) && special (y ^^^ z)) (fCell 16 (nz (wrow 1 1)) (wrow rad (rad^7)) x y z)))

private theorem sWf0 : chunk 0 auxWf = 400 * rad^4 + 480 * rad^11 + 144 * rad^18 := by decide +kernel

private theorem sWf8 : chunk 8 auxWf = 1200 * rad^4 + 1440 * rad^11 + 432 * rad^18 := by decide +kernel

private theorem sWf16 : chunk 16 auxWf = 400 * rad^4 + 480 * rad^11 + 144 * rad^18 := by decide +kernel

private theorem sWf24 : chunk 24 auxWf = 400 * rad^4 + 480 * rad^11 + 144 * rad^18 := by decide +kernel

private theorem sWf32 : chunk 32 auxWf = 400 * rad^4 + 480 * rad^11 + 144 * rad^18 := by decide +kernel

private theorem sWf40 : chunk 40 auxWf = 400 * rad^4 + 480 * rad^11 + 144 * rad^18 := by decide +kernel

private theorem sWf48 : chunk 48 auxWf = 1200 * rad^4 + 1440 * rad^11 + 432 * rad^18 := by decide +kernel

private theorem sWf56 : chunk 56 auxWf = 2800 * rad^4 + 3360 * rad^11 + 1008 * rad^18 := by decide +kernel

theorem Wf : fSum 16 (nz (wrow 1 1)) (wrow rad (rad^7)) = 7200 * rad^4 + 8640 * rad^11 + 2592 * rad^18 := by
  change tot 64 auxWf = _
  rw [chunks, sWf0, sWf8, sWf16, sWf24, sWf32, sWf40, sWf48, sWf56]
  ring

end RamseyTensor
