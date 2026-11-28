import Conjectures.Schrijver.Local

set_option maxRecDepth 16384

namespace SchrijverEulerianOrientations

set_option maxHeartbeats 0 in
theorem rows : ∀ i j : Fin 6, j ≤ i →
    ∀ u ∈ family (i.val+1), ∀ v ∈ family (j.val+1), Row (i.val+1) u (j.val+1) v := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The four-color local inequality for every pair in the pinning-closed families. -/
theorem local_inequality (i j : Fin 6) (hji : j ≤ i)
    (u : Weight) (hu : u ∈ family (i.val+1)) (v : Weight) (hv : v ∈ family (j.val+1)) :
    (∑ x : Color, (u.get x : ℝ) * P j.val (pin v x)^(i.val+1)) ≤
      P (i.val+1) u * P (j.val+1) v^(i.val+1) := by
  simpa using local_of_row (rows i j hji u hu v hv)

end SchrijverEulerianOrientations
