import Conjectures.GesselZhuang.Resonance

/-!
# Dominance by an interior series term
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

private theorem two_tails (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    {S : ℝ} (hs : HasSum (fun i => (-1:ℝ)^(i+1) * t i) S)
    (J : ℕ) (hl : ∀ i < J, t i ≤ 8/25 * t (i+1))
    (hr : ∀ i ≥ J, t (i+1) ≤ 8/25 * t i) :
    0 < (-1:ℝ)^(J+1) * S := by
  let f := fun i : ℕ => (-1:ℝ)^(i+1) * t i
  have ab (i : ℕ) : |f i| = t i := by simp [f, abs_mul, abs_pow, abs_of_pos (ht i)]
  have left (j : ℕ) (hj : j ≤ J) : |∑ i ∈ range j, f i| ≤ 8/17 * t j := by
    induction j with
    | zero => simp; exact (ht 0).le
    | succ j ih =>
      rw [sum_range_succ]
      apply (abs_add_le ..).trans
      rw [ab]
      linarith [ih (by omega), hl j hj]
  have right (d j : ℕ) (hj : J ≤ j) :
      |∑ i ∈ range d, f (j+1+i)| ≤ 8/17 * t j := by
    induction d generalizing j with
    | zero => simp; exact (ht j).le
    | succ d ih =>
      rw [sum_range_succ']
      apply (abs_add_le ..).trans
      rw [ab, Nat.add_zero]
      have he : (∑ i ∈ range d, f (j+1+(i+1))) =
          ∑ i ∈ range d, f (j+1+1+i) := by
        apply sum_congr rfl
        intro i _
        rw [show j+1+(i+1) = j+1+1+i by omega]
      rw [he]
      linarith [ih (j+1) (by omega), hr j hj]
  have hb : |S-f J| ≤ 16/17 * t J := by
    have hh : Tendsto (fun n => |(∑ i ∈ range n, f i) - f J|) atTop (𝓝 |S-f J|) :=
      (hs.tendsto_sum_nat.sub_const _).abs
    apply le_of_tendsto hh
    filter_upwards [eventually_ge_atTop (J+1)] with n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [sum_range_add, sum_range_succ, add_right_comm, add_sub_cancel_right]
    exact (abs_add_le ..).trans (by linarith [left J le_rfl, right d J le_rfl])
  have he : (-1:ℝ)^(J+1) * f J = t J := by
    unfold f
    rw [ ← mul_assoc, ← mul_pow]
    simp
  have ha : |(-1:ℝ)^(J+1)*(S-f J)| ≤ 16/17 * t J := by
    simpa [abs_mul, abs_pow] using hb
  rw [mul_sub, he] at ha
  linarith [(abs_le.mp ha).1, ht J]

theorem mode_sign {r p j : ℕ} (hr : 3 ≤ r) (hp : p < r) (hj : 2 ≤ j)
    {x : ℝ} (hx : 0 < x) (hM : 4*(j*r+p-1) ≤ r^2)
    (hs : x * sin (π/r) = ((j*r+p-1:ℕ):ℝ) * (π/r)) :
    0 < (-1:ℝ)^j * resonance r p x := by
  let M := j*r+p-1
  have hM' : 2*r ≤ M+1 := by
    have := Nat.mul_le_mul_right r hj
    unfold M
    omega
  have h8 : 8 ≤ r := by
    by_contra! h
    change 4*M ≤ r^2 at hM
    interval_cases r <;> norm_num at hM hM' <;> omega
  have hlow : (M:ℝ) ≤ x := by
    apply (mul_le_mul_iff_left₀ (show 0 < π/r by positivity)).mp
    rw [show (M:ℝ)*(π/r) = x*sin (π/r) from hs.symm]
    gcongr
    exact sin_le (by positivity)
  let d := fun i : ℕ => (i+1)*r+p-1
  have step (i : ℕ) : d (i+1) = d i + r := by
    unfold d
    rw [Nat.succ_mul (i+1), Nat.succ_mul]
    omega
  have mono : Monotone d := monotone_nat_of_le_succ (by intro i; rw [step]; omega)
  let J := j-1
  have he : J+1 = j := by unfold J; omega
  have he' : d J = j*r+p-1 := by unfold d; rw [he]
  have hh := two_tails (fun i => eTerm x (d i)) (fun _ => eTerm_pos hx _)
    (resonance_series (by omega : 0 < r) hp x) J
  rw [he] at hh
  apply hh
  · intro i hi
    rw [step]
    apply left_decay h8 hM hx hlow
    rw [← step, ← he']
    exact mono hi
  intro i hi
  rw [step]
  apply right_decay h8 hM hx (sample_close h8 hM hs)
  rw [← he']
  exact mono hi

end
end GesselZhuang.Joint
