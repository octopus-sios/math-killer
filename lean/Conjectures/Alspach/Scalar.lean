import Conjectures.Alspach.Links

/-! Drift bounds for tests that only see deletion of points. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach


def err (σ x target b η j : ℝ) : ℝ := σ * (x-target) - (b + 32 + j * η)

lemma drift {Ω : Type*} {P : Law Ω} {r b η j σ x target target' c : ℝ}
    {y : Ω → ℝ} (sg : |σ| = 1) (step : ∀ a ∈ P.dom, |y a - x| ≤ 6)
    (move : |target'-target| ≤ 10) (hc : 0 ≤ c)
    (mean : |P.avg (fun a => y a - x) + c*x| ≤ η/4)
    (ref : |target'-target + c*target| ≤ η/4)
    (hj : 0 ≤ j) (hr : 0 < r) (he : 4096*r ≤ η) (he' : η ≤ 1) :
    Safe P r b (err σ x target b η j)
      (fun a => err σ (y a) target' b η (j+1)) := by
  have ep : 0 ≤ η := by linarith
  have change (a : Ω) (ha : a ∈ P.dom) :
      |err σ (y a) target' b η (j+1) - err σ x target b η j| ≤ 32 := by
    unfold err
    rw [show σ * (y a - target') - (b + 32 + (j + 1) * η) -
      (σ * (x-target) - (b + 32 + j*η)) = σ * ((y a-x)-(target'-target))-η by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,sg,one_mul,abs_of_nonneg ep]
    have := (abs_sub (y a-x) (target'-target)).trans (add_le_add (step a ha) move)
    linarith
  by_cases small : σ * (x-target) ≤ 0
  · left
    intro a ha
    have := (abs_le.mp (change a ha)).2
    unfold err at *
    linarith [mul_nonneg hj ep]
  right
  refine ⟨change,?_⟩
  have eq (a : Ω) (_ha : a ∈ P.dom) :
      err σ (y a) target' b η (j+1) - err σ x target b η j =
      σ * ((y a-x) - (target'-target)) - η := by unfold err; ring
  rw [P.congr eq,P.sub,P.scale,P.sub,P.const,P.const]
  have low := mul_nonneg hc (le_of_not_ge small)
  have bd := (abs_sub (P.avg (fun a => y a - x) + c*x)
    (target'-target+c*target)).trans (add_le_add mean ref)
  have upper := (le_abs_self (σ * ((P.avg (fun a => y a - x)+c*x) -
    (target'-target+c*target))))
  rw [abs_mul,sg,one_mul] at upper
  linarith

variable {X Y Ω : Type*} {P : Law Ω} {D : Ω → Finset X} {A : Finset X}
    {F : Finset Y} {req : Y → Finset X} {k : ℕ}

lemma Test.control {α β σ target target' b η j r : ℝ}
    (test : Test F req A k) (haz : Hazards P D A α β) (ha : 0 ≤ α)
    (sg : |σ| = 1) (move : |target'-target| ≤ 10)
    (tiny : (#F : ℝ) * β ≤ η/4)
    (ref : |target'-target + k*α*target| ≤ η/4)
    (hj : 0 ≤ j) (hr : 0 < r) (he : 4096*r ≤ η) (he' : η ≤ 1) :
    Safe P r b (err σ #F target b η j)
      (fun a => err σ #(F.filter fun y => Disjoint (req y) (D a)) target' b η (j+1)) := by
  refine drift sg ?_ move (by positivity) ?_ ref hj hr he he'
  · intro a h
    rw [abs_sub_comm,← damage_eq]
    exact test.step haz a h
  · have eq (a : Ω) (ha : a ∈ P.dom) :
        (#(F.filter fun y => Disjoint (req y) (D a)) : ℝ) - #F =
        0 - damage F req (D a) := by rw [damage_eq]; ring
    rw [P.congr eq,P.sub,P.const,mul_comm _ (#F : ℝ),zero_sub,neg_add_eq_sub,abs_sub_comm]
    exact (test.mean haz).trans tiny

end Alspach
