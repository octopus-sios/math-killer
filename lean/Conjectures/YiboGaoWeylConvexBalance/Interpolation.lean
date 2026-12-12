import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace YiboGaoWeylConvexBalance.Caps

/-! Real-volume form of the remaining Brunn–Minkowski assertion.
Allowing a zero-volume argument only uses a single homothety. -/

open MeasureTheory Set Real

variable {ι : Type} [Fintype ι]

def BM (ι : Type) [Fintype ι] : Prop :=
  ∀ {A B C : Set (ι → ℝ)}, IsCompact A → IsCompact B → IsCompact C →
    Convex ℝ A → Convex ℝ B → Convex ℝ C →
    0 < volume.real A → 0 < volume.real B →
    ∀ {u v a b : ℝ}, 0 ≤ u → 0 ≤ v →
    u^Fintype.card ι = volume.real A → v^Fintype.card ι = volume.real B →
    0 ≤ a → 0 ≤ b → a+b = 1 → (∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) →
      (a*u + b*v)^Fintype.card ι ≤ volume.real C

variable [Nonempty ι]

lemma shrink {A C : Set (ι → ℝ)} (k : volume C ≠ ⊤) (x : ι → ℝ)
    {t : ℝ} (pos : 0 ≤ t) (h : ∀ y ∈ A, (1-t) • x + t • y ∈ C) :
    t^Fintype.card ι * volume.real A ≤ volume.real C := by
  have sub : AffineMap.homothety x t '' A ⊆ C := by
    rintro _ ⟨y,hy,rfl⟩
    rw [AffineMap.homothety_eq_lineMap,AffineMap.lineMap_apply_module]
    exact h y hy
  have b := measureReal_mono (μ := volume) sub k
  simpa only [Measure.real,Measure.addHaar_image_homothety,abs_of_nonneg (pow_nonneg pos _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg pos _),Module.finrank_pi] using b

lemma interpolation (bm : BM ι)
    {A B C : Set (ι → ℝ)} (k : IsCompact A) (l : IsCompact B) (r : IsCompact C)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (ne : A.Nonempty) (nf : B.Nonempty) {a b u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1) (pu : 0 ≤ u) (pv : 0 ≤ v)
    (eu : u^Fintype.card ι = volume.real A) (ev : v^Fintype.card ι = volume.real B)
    (mix : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    (a*u+b*v)^Fintype.card ι ≤ volume.real C := by
  rcases pu.eq_or_lt with h|f
  · subst u
    obtain ⟨x,hx⟩ := ne
    rw [mul_zero,zero_add,mul_pow,ev]
    apply shrink r.measure_lt_top.ne x hb
    rw [show 1-b = a by linarith]
    exact mix x hx
  rcases pv.eq_or_lt with h|g
  · subst v
    obtain ⟨y,hy⟩ := nf
    rw [mul_zero,add_zero,mul_pow,eu]
    apply shrink r.measure_lt_top.ne y ha
    intro x hx
    rw [show 1-a = b by linarith,add_comm]
    exact mix x hx y hy
  exact bm k l r ca cb cc (by rw [← eu]; positivity) (by rw [← ev]; positivity)
    pu pv eu ev ha hb sum mix

end YiboGaoWeylConvexBalance.Caps
