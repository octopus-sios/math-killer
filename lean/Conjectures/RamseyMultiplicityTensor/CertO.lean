import Conjectures.RamseyMultiplicityTensor.Chunks

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem Op : pSum 16 (wrow 1 1) = 112 := by decide +kernel

theorem Oj : jSum 16 (wrow 1 1) = 1024 := by decide +kernel

theorem Oh : hSum 16 (wrow 1 1) = 4864 := by decide +kernel

private def auxOl : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => mass 16 (wrow 1 1) x * mass 16 (wrow 1 1) y * plusSum 16 (wrow 1 1) (x ^^^ y))

private theorem sOl0 : chunk 0 auxOl = 53248 := by decide +kernel

private theorem sOl8 : chunk 8 auxOl = 159744 := by decide +kernel

private theorem sOl16 : chunk 16 auxOl = 53248 := by decide +kernel

private theorem sOl24 : chunk 24 auxOl = 53248 := by decide +kernel

private theorem sOl32 : chunk 32 auxOl = 53248 := by decide +kernel

private theorem sOl40 : chunk 40 auxOl = 53248 := by decide +kernel

private theorem sOl48 : chunk 48 auxOl = 159744 := by decide +kernel

private theorem sOl56 : chunk 56 auxOl = 126976 := by decide +kernel

theorem Ol : lSum 16 (wrow 1 1) = 712704 := by
  change tot 64 auxOl = _
  rw [chunks, sOl0, sOl8, sOl16, sOl24, sOl32, sOl40, sOl48, sOl56]

private def auxOr : ℕ → ℕ :=
  fun x => gate (special x) (over (trSum 16 (wrow 1 1) x))

private theorem sOr0 : chunk 0 auxOr = 128 := by decide +kernel

private theorem sOr8 : chunk 8 auxOr = 384 := by decide +kernel

private theorem sOr16 : chunk 16 auxOr = 128 := by decide +kernel

private theorem sOr24 : chunk 24 auxOr = 128 := by decide +kernel

private theorem sOr32 : chunk 32 auxOr = 128 := by decide +kernel

private theorem sOr40 : chunk 40 auxOr = 128 := by decide +kernel

private theorem sOr48 : chunk 48 auxOr = 384 := by decide +kernel

private theorem sOr56 : chunk 56 auxOr = 896 := by decide +kernel

theorem Or : rSum 16 (wrow 1 1) = 2304 := by
  change tot 64 auxOr = _
  rw [chunks, sOr0, sOr8, sOr16, sOr24, sOr32, sOr40, sOr48, sOr56]

private def auxOe : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => trSum 16 (wrow 1 1) x y * plusSum 16 (wrow 1 1) (x ^^^ y))

private theorem sOe0 : chunk 0 auxOe = 4096 := by decide +kernel

private theorem sOe8 : chunk 8 auxOe = 12288 := by decide +kernel

private theorem sOe16 : chunk 16 auxOe = 4096 := by decide +kernel

private theorem sOe24 : chunk 24 auxOe = 4096 := by decide +kernel

private theorem sOe32 : chunk 32 auxOe = 4096 := by decide +kernel

private theorem sOe40 : chunk 40 auxOe = 4096 := by decide +kernel

private theorem sOe48 : chunk 48 auxOe = 12288 := by decide +kernel

private theorem sOe56 : chunk 56 auxOe = 40960 := by decide +kernel

theorem Oe : eSum 16 (wrow 1 1) = 86016 := by
  change tot 64 auxOe = _
  rw [chunks, sOe0, sOe8, sOe16, sOe24, sOe32, sOe40, sOe48, sOe56]

private def auxOc : ℕ → ℕ :=
  fun z => gate (pos z) (tot 16 fun t => cv 16 (wrow 1 1) z t * cv 16 (wrow 1 1) z t)

private theorem sOc0 : chunk 0 auxOc = 79872 := by decide +kernel

private theorem sOc8 : chunk 8 auxOc = 12288 := by decide +kernel

private theorem sOc16 : chunk 16 auxOc = 12288 := by decide +kernel

private theorem sOc24 : chunk 24 auxOc = 4096 := by decide +kernel

private theorem sOc32 : chunk 32 auxOc = 12288 := by decide +kernel

private theorem sOc40 : chunk 40 auxOc = 4096 := by decide +kernel

private theorem sOc48 : chunk 48 auxOc = 4096 := by decide +kernel

private theorem sOc56 : chunk 56 auxOc = 4096 := by decide +kernel

theorem Oc : cSum 16 (wrow 1 1) = 133120 := by
  change tot 64 auxOc = _
  rw [chunks, sOc0, sOc8, sOc16, sOc24, sOc32, sOc40, sOc48, sOc56]

private def auxOf : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => gate (special (x ^^^ y)) (over fun z => gate (special (x ^^^ z) && special (y ^^^ z)) (fCell 16 (nz (wrow 1 1)) (wrow 1 1) x y z)))

private theorem sOf0 : chunk 0 auxOf = 1024 := by decide +kernel

private theorem sOf8 : chunk 8 auxOf = 3072 := by decide +kernel

private theorem sOf16 : chunk 16 auxOf = 1024 := by decide +kernel

private theorem sOf24 : chunk 24 auxOf = 1024 := by decide +kernel

private theorem sOf32 : chunk 32 auxOf = 1024 := by decide +kernel

private theorem sOf40 : chunk 40 auxOf = 1024 := by decide +kernel

private theorem sOf48 : chunk 48 auxOf = 3072 := by decide +kernel

private theorem sOf56 : chunk 56 auxOf = 7168 := by decide +kernel

theorem Of : fSum 16 (nz (wrow 1 1)) (wrow 1 1) = 18432 := by
  change tot 64 auxOf = _
  rw [chunks, sOf0, sOf8, sOf16, sOf24, sOf32, sOf40, sOf48, sOf56]

end RamseyTensor
