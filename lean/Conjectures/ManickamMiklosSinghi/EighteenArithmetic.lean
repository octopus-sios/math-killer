import Conjectures.ManickamMiklosSinghi.EighteenCount
import Mathlib.Tactic.IntervalCases

/-! The nine small linear implications in the proof of g(18,8). -/

namespace ManickamMiklosSinghi.Eighteen
open Finset

structure Constraints (m : ℕ) (d p q : ℕ → ℝ) : Prop where
  deficit : ∀ j ≤ m, 0 ≤ d j ∧ d j ≤ 1
  bonus : ∀ j ≤ min m 7, 0 ≤ p j ∧ 0 ≤ q j
  links : m < 8 → ∀ j ≤ m, d j ≤ p j ∧ d j ≤ q j
  four : ∀ j ≤ min m 7, 4 ≤ j → 1 ≤ p j
  three : 4 ≤ m → m ≤ 5 → 1/8 ≤ p 3
  full : m = 8 → ∀ j ≤ m, 4 ≤ j → d j ≤ 0

set_option maxHeartbeats 1500000 in
theorem arithmetic (m : ℕ) (hm : m ≤ 8) (d p q : ℕ → ℝ) (h : Constraints m d p q) :
    mass m 8 d ≤ mass m 7 p + mass m 7 q := by
  interval_cases m <;>
    norm_num [mass,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  · linarith only [h.links (by decide) 0 (by decide), h.deficit 0 (by decide)]
  · linarith only [h.links (by decide) 0 (by decide), h.deficit 0 (by decide),
      h.links (by decide) 1 (by decide), h.deficit 1 (by decide)]
  · linarith only [h.links (by decide) 0 (by decide), h.deficit 0 (by decide),
      h.links (by decide) 1 (by decide), h.deficit 1 (by decide),
      h.links (by decide) 2 (by decide), h.deficit 2 (by decide)]
  · linarith only [h.links (by decide) 0 (by decide), h.deficit 0 (by decide),
      h.links (by decide) 1 (by decide), h.deficit 1 (by decide),
      h.links (by decide) 2 (by decide), h.deficit 2 (by decide),
      h.links (by decide) 3 (by decide), h.deficit 3 (by decide)]
  · linarith only [h.links (by decide) 0 (by decide), h.deficit 0 (by decide),
      h.links (by decide) 1 (by decide), h.deficit 1 (by decide),
      h.links (by decide) 2 (by decide), h.deficit 2 (by decide),
      h.links (by decide) 3 (by decide), h.deficit 3 (by decide),
      h.links (by decide) 4 (by decide), h.deficit 4 (by decide),
      h.three (by decide) (by decide)]
  · linarith only [h.links (by decide) 0 (by decide), h.deficit 0 (by decide),
      h.links (by decide) 1 (by decide), h.deficit 1 (by decide),
      h.links (by decide) 2 (by decide), h.deficit 2 (by decide),
      h.links (by decide) 3 (by decide), h.deficit 3 (by decide),
      h.links (by decide) 4 (by decide), h.deficit 4 (by decide),
      h.links (by decide) 5 (by decide), h.deficit 5 (by decide),
      h.three (by decide) (by decide)]
  · linarith only [h.links (by decide) 0 (by decide), h.deficit 0 (by decide),
      h.links (by decide) 1 (by decide), h.deficit 1 (by decide),
      h.links (by decide) 2 (by decide), h.deficit 2 (by decide),
      h.links (by decide) 3 (by decide), h.deficit 3 (by decide),
      h.links (by decide) 4 (by decide), h.deficit 4 (by decide),
      h.links (by decide) 5 (by decide), h.deficit 5 (by decide),
      h.links (by decide) 6 (by decide), h.deficit 6 (by decide),
      h.four 4 (by decide) (by decide)]
  · linarith only [h.links (by decide) 0 (by decide), h.deficit 0 (by decide),
      h.links (by decide) 1 (by decide), h.deficit 1 (by decide),
      h.links (by decide) 2 (by decide), h.deficit 2 (by decide),
      h.links (by decide) 3 (by decide), h.deficit 3 (by decide),
      h.links (by decide) 4 (by decide), h.deficit 4 (by decide),
      h.links (by decide) 5 (by decide), h.deficit 5 (by decide),
      h.links (by decide) 6 (by decide), h.deficit 6 (by decide),
      h.links (by decide) 7 (by decide), h.deficit 7 (by decide),
      h.four 4 (by decide) (by decide)]
  · linarith only [(h.deficit 0 (by decide)).2, (h.bonus 0 (by decide)).1,
      (h.deficit 1 (by decide)).2, (h.bonus 1 (by decide)).1,
      (h.deficit 2 (by decide)).2, (h.bonus 2 (by decide)).1,
      (h.deficit 3 (by decide)).2, (h.bonus 3 (by decide)).1,
      h.full rfl 4 (by decide) (by decide),
      h.full rfl 5 (by decide) (by decide),
      h.full rfl 6 (by decide) (by decide),
      h.full rfl 7 (by decide) (by decide),
      h.full rfl 8 (by decide) (by decide),
      h.four 4 (by decide) (by decide),
      h.four 5 (by decide) (by decide),
      h.four 6 (by decide) (by decide),
      h.four 7 (by decide) (by decide),
      (h.bonus 0 (by decide)).2,
      (h.bonus 1 (by decide)).2,
      (h.bonus 2 (by decide)).2,
      (h.bonus 3 (by decide)).2,
      (h.bonus 4 (by decide)).2,
      (h.bonus 5 (by decide)).2,
      (h.bonus 6 (by decide)).2,
      (h.bonus 7 (by decide)).2]

end ManickamMiklosSinghi.Eighteen
