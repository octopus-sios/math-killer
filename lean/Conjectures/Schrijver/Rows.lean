import Conjectures.Schrijver.Local

set_option maxRecDepth 16384

namespace SchrijverEulerianOrientations

/-- Separate kernel reductions for halves of the largest source family. -/
private theorem split_sources (cond : Prop) (xs : List Weight) (p : Weight → Prop)
    (lo : cond → ∀ u ∈ xs.take 25, p u) (hi : cond → ∀ u ∈ xs.drop 25, p u) :
    cond → ∀ u ∈ xs, p u := by
  intro h u hu
  rw [← List.take_append_drop 25 xs, List.mem_append] at hu
  exact hu.elim (lo h u) (hi h u)

set_option maxHeartbeats 0 in
theorem rows : ∀ i j : Fin 6, j ≤ i →
    ∀ u ∈ family (i.val+1), ∀ v ∈ family (j.val+1), Row (i.val+1) u (j.val+1) v := by
  intro i j
  fin_cases i <;> fin_cases j <;> apply split_sources <;> decide +kernel

/-- The four-color local inequality for every pair in the pinning-closed families. -/
theorem local_inequality (i j : Fin 6) (hji : j ≤ i)
    (u : Weight) (hu : u ∈ family (i.val+1)) (v : Weight) (hv : v ∈ family (j.val+1)) :
    (∑ x : Color, (u.get x : ℝ) * P j.val (pin v x)^(i.val+1)) ≤
      P (i.val+1) u * P (j.val+1) v^(i.val+1) := by
  simpa using local_of_row (rows i j hji u hu v hv)

end SchrijverEulerianOrientations
