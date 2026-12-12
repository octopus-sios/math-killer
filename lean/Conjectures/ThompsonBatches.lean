import Mathlib.Data.Fintype.Basic
import Conjectures.ThompsonSlice
import Mathlib.Tactic.FinCases

namespace ThompsonCyclicMatrix.Slice
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- All 201376 decreasing tuples, with zero padding in the last block.
Split for bounded kernel working memory. -/
theorem batches (i : Fin 25) : bound (i.val * 8192) 8192 = mask 8192 := by
  fin_cases i <;> as_aux_lemma => decide +kernel

end ThompsonCyclicMatrix.Slice
