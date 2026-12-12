import Conjectures.FiveRegular.Parity
import Conjectures.FiveRegular.Cut

namespace FiveRegular.Cyclic

/-- Sharpness, with a specific two-voltage cyclic cover for every degree. -/
theorem sharpness (n : ℕ) (hn : 2 ≤ n) :
    (graph n).Regular 5 ∧ NoTriple (graph n) ∧ (graph n).Connected 4 ∧
    ¬(graph n).Connected 5 ∧ ¬(graph n).Colorable := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨regular n,noTriple n hn,connected n,four_cut n hn,not_colorable n⟩

end FiveRegular.Cyclic
