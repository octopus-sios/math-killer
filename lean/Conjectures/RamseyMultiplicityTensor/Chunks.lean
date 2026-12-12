import Conjectures.RamseyMultiplicityTensor.Circuit

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def rad : ℕ := 2^40

/-- Split the conversion checks so that replay can reclaim memory between chunks. -/
def chunk (a : ℕ) (g : ℕ → ℕ) := tot 8 (fun x => g (a+x))

theorem chunks (g : ℕ → ℕ) : tot 64 g =
    chunk 0 g + chunk 8 g + chunk 16 g + chunk 24 g + chunk 32 g + chunk 40 g + chunk 48 g + chunk 56 g := by
  have t (n : ℕ) : tot (n+8) g = tot n g + chunk n g := by
    have h (k : ℕ) : tot (n+k) g = tot n g + tot k (fun x => g (n+x)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change tot (n+k) g + g (n+k) = tot n g + (tot k (fun x => g (n+x)) + g (n+k))
        rw [ih, Nat.add_assoc]
    exact h 8
  change tot (56+8) g = _
  rw [t, show 56 = 48+8 by rfl, t, show 48 = 40+8 by rfl, t,
    show 40 = 32+8 by rfl, t, show 32 = 24+8 by rfl, t,
    show 24 = 16+8 by rfl, t, show 16 = 8+8 by rfl, t]
  rfl

end RamseyTensor
