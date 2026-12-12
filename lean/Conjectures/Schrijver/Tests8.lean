import Conjectures.Schrijver.Cert

namespace SchrijverEulerianOrientations.Five
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem limits8 : ∀ i : Fin 8, ∀ s ∈ all (8-(i.val+1)), dataBound 8 (i.val+1) s := by
  intro i
  fin_cases i <;> decide +kernel

theorem rows8 : ∀ i j : Fin 8, j.val ≤ i.val → good 8 (i.val+1) (j.val+1) = true := by
  intro i j
  suffices ∀ i : Fin 8, j.val ≤ i.val → good 8 (i.val+1) (j.val+1) = true from this i
  apply levels 8 (fun r => j.val ≤ r → good 8 (r+1) (j.val+1) = true)
  all_goals fin_cases j <;> decide +kernel

end SchrijverEulerianOrientations.Five
