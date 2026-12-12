import Conjectures.YiboGaoWeylConvexBalance.Volume
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace YiboGaoWeylConvexBalance.Gaps.Model

/-! Fundamental simplex centroid without a volume formula.
An affine involution exchanges the slack and the i-th barycentric
coordinate, so all of them have the same integral. -/

open MeasureTheory Finset
noncomputable section
open Classical

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}
    {e : ℤ} (m : Model M e)

lemma positive_d (i : B) : 0 < (m.d i : ℝ) :=
  by exact_mod_cast (show 0 < m.d i from m.pos i)

def swap (c : ℝ) (i : B) (x : B → ℝ) (j : B) : ℝ :=
  if j = i then (c - m.load x) / m.d i else x j

lemma load_swap (c : ℝ) (i : B) (x : B → ℝ) :
    m.load (m.swap c i x) = c - m.d i * x i := by
  have g : m.load (m.swap c i x) - m.load x =
      (c - m.load x) - m.d i * x i := by
    unfold load
    rw [← sum_sub_distrib,sum_eq_single i]
    · simp [swap,load,mul_div_cancel₀ _ (m.positive_d i).ne']
    · intro j _ h; simp [swap,h]
    · simp
  linarith

lemma twice (c : ℝ) (i : B) : Function.Involutive (m.swap c i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    rw [swap,ite_eq_left rfl,m.load_swap,sub_sub_cancel,mul_div_cancel_left₀ _ (m.positive_d i).ne']
  simp [swap,h]

lemma swap_in (c : ℝ) (i : B) {x : B → ℝ} (h : x ∈ m.base c) :
    m.swap c i x ∈ m.base c := by
  obtain ⟨p,l⟩ := h
  constructor
  · intro j
    unfold swap
    split
    · exact div_nonneg (sub_nonneg.mpr l) (m.positive_d i).le
    · exact p j
  · rw [m.load_swap]
    exact sub_le_self _ (mul_nonneg (m.positive_d i).le (p i))

lemma swap_volume (c : ℝ) (i : B) : Preserves (m.swap c i) := by
  let L : (B → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := m.swap 0 i
      map_add' := by
        intro x y
        funext j
        by_cases e : j = i
        · simp [swap,e,load,mul_add,sum_add_distrib]; ring
        simp [swap,e]
      map_smul' := by
        intro t x
        funext j
        by_cases e : j = i
        · have g : m.load (t • x) = t * m.load x := by
            simp only [load,Pi.smul_apply,smul_eq_mul,mul_sum]
            apply sum_congr rfl
            intros; ring
          simp [swap,e,g]; ring
        simp [swap,e] }
  refine involution L (fun j => if j = i then c / m.d i else 0) ?_ (m.twice c i)
  intro x
  funext j
  by_cases h : j = i
  · simp [L,swap,h]; ring
  simp [L,swap,h]

lemma same_integral (c : ℝ) (i : B) :
    (m.d i : ℝ) * (∫ x in m.base c, x i) = ∫ x in m.base c, (c - m.load x) := by
  have pre : m.swap c i ⁻¹' m.base c = m.base c := by
    ext x
    exact ⟨fun h => by simpa only [m.twice c i x] using m.swap_in c i (x := m.swap c i x) h,
      m.swap_in c i⟩
  have g := (m.swap_volume c i).integral (m.compact_base c).measurableSet
    (fun x => x i) (continuous_apply i)
  rw [pre] at g
  rw [g,← integral_const_mul]
  simp [swap,mul_div_cancel₀ _ (m.positive_d i).ne']

lemma base_center (c : ℝ) (i : B) :
    ((Fintype.card B : ℝ) + 1) * (m.d i : ℝ) * (∫ x in m.base c, x i) =
      volume.real (m.base c) * c := by
  let s := m.base c
  have h := m.compact_base c
  have l : (∫ x in s, m.load x) =
      (Fintype.card B : ℝ) * (∫ x in s, (c - m.load x)) := by
    calc
      _ = ∑ j, ∫ x in s, (m.d j : ℝ) * x j := by
        unfold load
        apply integral_finsetSum
        exact fun j _ => (continuous_const.mul (continuous_apply j)).continuousOn.integrableOn_compact h
      _ = _ := by
        simp only [s,integral_const_mul,m.same_integral,sum_const,card_univ,nsmul_eq_mul]
  have z : (∫ x in s, (c - m.load x)) = volume.real s * c - ∫ x in s, m.load x := by
    rw [integral_sub ((continuous_const (y := c)).continuousOn.integrableOn_compact h)
      (m.continuous_load.continuousOn.integrableOn_compact h),setIntegral_const,smul_eq_mul]
  rw [mul_assoc,m.same_integral]
  unfold s at *
  linarith

end

end YiboGaoWeylConvexBalance.Gaps.Model
