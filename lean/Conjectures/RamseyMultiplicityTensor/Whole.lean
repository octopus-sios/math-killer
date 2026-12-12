import Conjectures.RamseyMultiplicityTensor.Statistics

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

variable {n : ℕ} {f : Y n → ℝ}

theorem rotate {G : Type} [Fintype G] (g : G → G → G → ℝ) :
    A (fun x => A fun y => A (g x y)) =
    A (fun z => A fun x => A fun y => g x y z) := by
  conv_lhs => arg 1; ext x; rw [swap]
  rw [swap]

/-- Translating one of the opposite tips by the shared edge changes the sign. -/
private theorem diamond (hf : Support f) :
    A (fun x => A fun y => A fun z =>
      f x * f y * f z * f (x+y) * f (x+z) * q (x+y+z)) = 0 := by
  suffices hh : ∀ x, A (fun y => A fun z =>
      f x * f y * f z * f (x+y) * f (x+z) * q (x+y+z)) = 0 by
    simp only [hh, Ac]
  intro x
  suffices he : -(A (fun y => A fun z => f x * f y * f z * f (x+y) * f (x+z) * q (x+y+z))) = A (fun y => A fun z => f x * f y * f z * f (x+y) * f (x+z) * q (x+y+z)) by linarith
  rw [← neg_one_mul]
  simp only [← Amul]
  conv_rhs => rw [← slide x]
  apply Acongr; intro y; apply Acongr; intro z
  rw [twiceL, ← six]
  by_cases a : f x = 0
  · rw [a]; ring
  by_cases b : f y = 0
  · rw [b]; ring
  by_cases c : f z = 0
  · rw [c]; ring
  by_cases d : f (x+y) = 0
  · rw [d]; ring
  by_cases e : f (x+z) = 0
  · rw [e]; ring
  rw [hf _ a, hf _ b, hf _ c, hf _ d, hf _ e]; ring

theorem y10  : K (q (n := n)) q q q q q = 1/8 := by
  have he : ∀ x y z : Y n,
      q x * q y * q z * q (x+y) * q (x+z) * q (y+z) =
      q (x+y+z) := by
    intro x y z; rw [← six]
  simp only [K, minus, he, H, R, L, E, B, conv]
  simp only [aq, Ac]

theorem y11 (f : Y n → ℝ) : K (m f) q q q q q = A f/8 := by
  have he : ∀ x y z : Y n,
      m f x * q y * q z * q (x+y) * q (x+z) * q (y+z) =
      f x * q (x+y+z) := by
    intro x y z; rw [← six]; unfold m; ring
  simp only [K, minus, he, H, R, L, E, B, conv]
  simp only [Amul, aq, Ac, Amul']; ring

theorem y12 (f : Y n → ℝ) : K (m f) (m f) q q q q = (A f)^2/8 := by
  have he : ∀ x y z : Y n,
      m f x * m f y * q z * q (x+y) * q (x+z) * q (y+z) =
      f x * f y * q (x+y+z) := by
    intro x y z; rw [← six]; unfold m; ring
  simp only [K, minus, he, H, R, L, E, B, conv]
  simp only [Amul, aq, Amul']; ring

theorem y13 (f : Y n → ℝ) : K (m f) q q q q (m f) = H f := by
  have he : ∀ x y z : Y n,
      m f x * q y * q z * q (x+y) * q (x+z) * m f (y+z) =
      f x * f (y+z) * q (x+y+z) := by
    intro x y z; rw [← six]; unfold m; ring
  simp only [K, minus, he, H, R, L, E, B, conv]
  apply Acongr; intro x
  conv_lhs =>
    arg 1; ext y; rw [← slide y]
  simp only [twiceL, add_assoc, Amul, Ac]

theorem y14 (f : Y n → ℝ) : K (m f) (m f) q (m f) q q = R f/8 := by
  have he : ∀ x y z : Y n,
      m f x * m f y * q z * m f (x+y) * q (x+z) * q (y+z) =
      f x * f y * f (x+y) * q (x+y+z) := by
    intro x y z; rw [← six]; unfold m; ring
  simp only [K, minus, he, H, R, L, E, B, conv]
  simp only [Amul, aq, Amul']; ring

theorem y15 (f : Y n → ℝ) : K (m f) (m f) (m f) q q q = L f := by
  have he : ∀ x y z : Y n,
      m f x * m f y * m f z * q (x+y) * q (x+z) * q (y+z) =
      f x * f y * f z * q (x+y+z) := by
    intro x y z; rw [← six]; unfold m; ring
  simp only [K, minus, he, H, R, L, E, B, conv]


theorem y16 (f : Y n → ℝ) : K (m f) (m f) q q (m f) q = A f * H f := by
  have he : ∀ x y z : Y n,
      m f x * m f y * q z * q (x+y) * m f (x+z) * q (y+z) =
      f x * f y * f (x+z) * q (x+y+z) := by
    intro x y z; rw [← six]; unfold m; ring
  simp only [K, minus, he, H, R, L, E, B, conv]
  rw [← Amul']
  simp only [← Amul]
  apply Acongr; intro x; apply Acongr; intro y
  conv_lhs => rw [← slide x]
  simp only [twiceL, show ∀ z, x+y+(x+z) = y+z by intro z; rw [add_comm x y, add_assoc, twiceL]]
  apply Acongr; intro z; ring

theorem y17 (f : Y n → ℝ) : K (m f) (m f) (m f) (m f) q q = E f := by
  have he : ∀ x y z : Y n,
      m f x * m f y * m f z * m f (x+y) * q (x+z) * q (y+z) =
      f x * f y * f (x+y) * f z * q (x+y+z) := by
    intro x y z; rw [← six]; unfold m; ring
  simp only [K, minus, he, H, R, L, E, B, conv]


theorem y18 (f : Y n → ℝ) : K (m f) (m f) q q (m f) (m f) = B f := by
  have he : ∀ x y z : Y n,
      m f x * m f y * q z * q (x+y) * m f (x+z) * m f (y+z) =
      f x * f y * f (x+z) * f (y+z) * q (x+y+z) := by
    intro x y z; rw [← six]; unfold m; ring
  simp only [K, minus, he, H, R, L, E, B, conv]
  conv_lhs =>
    arg 1; ext x; arg 1; ext y; rw [← slide (x+y)]
  simp only [twiceL, show ∀ x y z : Y n, y + (x+y+z) = x+z by
    intro x y z; rw [add_comm x y, add_assoc, twiceL],
    show ∀ x y z : Y n, x + (x+y+z) = y+z by intro x y z; rw [add_assoc, twiceL]]
  rw [rotate]
  apply Acongr; intro z; rw [pow_two, ← Amul', ← Amul]
  apply Acongr; intro x
  simp only [← Amul]
  apply Acongr; intro y; ring

theorem y19 (hf : Support f) : K (m f) (m f) (m f) (m f) (m f) q = 0 := by
  have he : ∀ x y z : Y n,
      m f x * m f y * m f z * m f (x+y) * m f (x+z) * q (y+z) =
      f x * f y * f z * f (x+y) * f (x+z) * q (x+y+z) := by
    intro x y z; rw [← six]; unfold m; ring
  simp only [K, minus, he, H, R, L, E, B, conv]
  apply diamond hf

theorem y20 (hf : Support f) : K (m f) (m f) (m f) (m f) (m f) (m f) = K f f f f f f := by
  have he : ∀ x y z : Y n,
      m f x * m f y * m f z * m f (x+y) * m f (x+z) * m f (y+z) =
      f x * f y * f z * f (x+y) * f (x+z) * f (y+z) * q (x+y+z) := by
    intro x y z; rw [← six]; unfold m; ring
  simp only [K, minus, he, H, R, L, E, B, conv]
  apply Acongr; intro x; apply Acongr; intro y; apply Acongr; intro z
  rw [← six]
  by_cases a : f x = 0
  · rw [a]; ring
  by_cases b : f y = 0
  · rw [b]; ring
  by_cases c : f z = 0
  · rw [c]; ring
  by_cases d : f (x+y) = 0
  · rw [d]; ring
  by_cases e : f (x+z) = 0
  · rw [e]; ring
  by_cases g : f (y+z) = 0
  · rw [g]; ring
  rw [hf _ a, hf _ b, hf _ c, hf _ d, hf _ e, hf _ g]; ring
end RamseyTensor
