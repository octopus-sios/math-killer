import Conjectures.Schrijver.Cert

namespace SchrijverEulerianOrientations.Five
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem limits10 : ∀ i : Fin 10, ∀ s ∈ all (10-(i.val+1)), dataBound 10 (i.val+1) s := by
  intro i
  fin_cases i <;> decide +kernel

theorem rows10 : ∀ i j : Fin 10, j.val ≤ i.val → good 10 (i.val+1) (j.val+1) = true := by
  intro i j
  suffices ∀ i : Fin 10, j.val ≤ i.val → good 10 (i.val+1) (j.val+1) = true from this i
  apply levels 10 (fun r => j.val ≤ r → good 10 (r+1) (j.val+1) = true)
  all_goals fin_cases j <;> decide +kernel

end SchrijverEulerianOrientations.Five
