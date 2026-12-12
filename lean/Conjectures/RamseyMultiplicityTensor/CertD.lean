import Conjectures.RamseyMultiplicityTensor.Chunks

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem Dp : pSum 32 (row true) = 11964 := by decide +kernel

theorem Dj : jSum 32 (row true) = 11826192 := by decide +kernel

theorem Dh : hSum 32 (row true) = 54972432 := by decide +kernel

private def auxDl : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => mass 32 (row true) x * mass 32 (row true) y * plusSum 32 (row true) (x ^^^ y))

private theorem sDl0 : chunk 0 auxDl = 64213110784 := by decide +kernel

private theorem sDl8 : chunk 8 auxDl = 192639332352 := by decide +kernel

private theorem sDl16 : chunk 16 auxDl = 64213110784 := by decide +kernel

private theorem sDl24 : chunk 24 auxDl = 64213110784 := by decide +kernel

private theorem sDl32 : chunk 32 auxDl = 64213110784 := by decide +kernel

private theorem sDl40 : chunk 40 auxDl = 64213110784 := by decide +kernel

private theorem sDl48 : chunk 48 auxDl = 192639332352 := by decide +kernel

private theorem sDl56 : chunk 56 auxDl = 156787683328 := by decide +kernel

theorem Dl : lSum 32 (row true) = 863131901952 := by
  change tot 64 auxDl = _
  rw [chunks, sDl0, sDl8, sDl16, sDl24, sDl32, sDl40, sDl48, sDl56]

private def auxDr : ℕ → ℕ :=
  fun x => gate (special x) (over (trSum 32 (row true) x))

private theorem sDr0 : chunk 0 auxDr = 139146624 := by decide +kernel

private theorem sDr8 : chunk 8 auxDr = 400359168 := by decide +kernel

private theorem sDr16 : chunk 16 auxDr = 139146624 := by decide +kernel

private theorem sDr24 : chunk 24 auxDr = 107865600 := by decide +kernel

private theorem sDr32 : chunk 32 auxDr = 107865600 := by decide +kernel

private theorem sDr40 : chunk 40 auxDr = 139146624 := by decide +kernel

private theorem sDr48 : chunk 48 auxDr = 400359168 := by decide +kernel

private theorem sDr56 : chunk 56 auxDr = 925664640 := by decide +kernel

theorem Dr : rSum 32 (row true) = 2359554048 := by
  change tot 64 auxDr = _
  rw [chunks, sDr0, sDr8, sDr16, sDr24, sDr32, sDr40, sDr48, sDr56]

private def auxDe : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => trSum 32 (row true) x y * plusSum 32 (row true) (x ^^^ y))

private theorem sDe0 : chunk 0 auxDe = 478386093312 := by decide +kernel

private theorem sDe8 : chunk 8 auxDe = 1376434819584 := by decide +kernel

private theorem sDe16 : chunk 16 auxDe = 478386093312 := by decide +kernel

private theorem sDe24 : chunk 24 auxDe = 370841932800 := by decide +kernel

private theorem sDe32 : chunk 32 auxDe = 370841932800 := by decide +kernel

private theorem sDe40 : chunk 40 auxDe = 478386093312 := by decide +kernel

private theorem sDe48 : chunk 48 auxDe = 1376434819584 := by decide +kernel

private theorem sDe56 : chunk 56 auxDe = 4480189758720 := by decide +kernel

theorem De : eSum 32 (row true) = 9409901543424 := by
  change tot 64 auxDe = _
  rw [chunks, sDe0, sDe8, sDe16, sDe24, sDe32, sDe40, sDe48, sDe56]

private def auxDc : ℕ → ℕ :=
  fun z => gate (pos z) (tot 32 fun t => cv 32 (row true) z t * cv 32 (row true) z t)

private theorem sDc0 : chunk 0 auxDc = 6131486262400 := by decide +kernel

private theorem sDc8 : chunk 8 auxDc = 775665844224 := by decide +kernel

private theorem sDc16 : chunk 16 auxDc = 775665844224 := by decide +kernel

private theorem sDc24 : chunk 24 auxDc = 258555281408 := by decide +kernel

private theorem sDc32 : chunk 32 auxDc = 775665844224 := by decide +kernel

private theorem sDc40 : chunk 40 auxDc = 263065501696 := by decide +kernel

private theorem sDc48 : chunk 48 auxDc = 258555281408 := by decide +kernel

private theorem sDc56 : chunk 56 auxDc = 258555281408 := by decide +kernel

theorem Dc : cSum 32 (row true) = 9497215140992 := by
  change tot 64 auxDc = _
  rw [chunks, sDc0, sDc8, sDc16, sDc24, sDc32, sDc40, sDc48, sDc56]

private def auxDf : ℕ → ℕ :=
  fun x => gate (special x) (over fun y => gate (special (x ^^^ y)) (over fun z => gate (special (x ^^^ z) && special (y ^^^ z)) (fCell 32 (nz (row true)) (row true) x y z)))

private theorem sDf0 : chunk 0 auxDf = 1210111435662336 := by decide +kernel

private theorem sDf8 : chunk 8 auxDf = 3120381840771072 := by decide +kernel

private theorem sDf16 : chunk 16 auxDf = 1210111435662336 := by decide +kernel

private theorem sDf24 : chunk 24 auxDf = 363593364480000 := by decide +kernel

private theorem sDf32 : chunk 32 auxDf = 363593364480000 := by decide +kernel

private theorem sDf40 : chunk 40 auxDf = 1210111435662336 := by decide +kernel

private theorem sDf48 : chunk 48 auxDf = 3120381840771072 := by decide +kernel

private theorem sDf56 : chunk 56 auxDf = 7114309512238080 := by decide +kernel

theorem Df : fSum 32 (nz (row true)) (row true) = 17712594229727232 := by
  change tot 64 auxDf = _
  rw [chunks, sDf0, sDf8, sDf16, sDf24, sDf32, sDf40, sDf48, sDf56]

end RamseyTensor
