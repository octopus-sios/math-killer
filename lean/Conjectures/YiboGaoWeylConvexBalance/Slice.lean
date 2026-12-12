import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace YiboGaoWeylConvexBalance.Caps

/-! One-dimensional volume comparison. The input describes a
continuous cumulative distribution F on [l,r], with l ≤ -1 and
r ≥ 1. Its mean is written in layer-cake form. The two cap
conditions are a secant inequality at zero for F^(1/n), and a
lower bound obtained by dilation toward the point at level 1.
No centroid inequality is assumed. -/

open Real Set intervalIntegral

structure Slice (n : ℕ) (p μ : ℝ) where
  l : ℝ
  r : ℝ
  left : l ≤ -1
  right : 1 ≤ r
  F : ℝ → ℝ
  cont : Continuous F
  root : ℝ → ℝ
  nn : ∀ t, l ≤ t → 0 ≤ root t
  pow : ∀ t, l ≤ t → F t = root t ^ n
  origin : F 0 = p
  full : ∀ t, r ≤ t → F t = 1
  le : ∀ t, F t ≤ 1
  mean : ∫ t in l..r, F t = r - μ
  secant : ∀ a b, l ≤ a → a < 0 → 0 < b →
    b * root a - a * root b ≤ (b-a) * root 0
  dilation : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → s < 1 →
    (1-F s) * ((1-t)/(1-s))^n ≤ 1-F t

variable {n : ℕ} {p μ : ℝ} (P : Slice n p μ)

namespace Slice

include P in
lemma at_zero : 0 ≤ p := by
  have l : P.l ≤ 0 := by linarith [P.left]
  rw [← P.origin,P.pow 0 l]
  exact pow_nonneg (P.nn _ l) _

/-- A supporting line with its zero at -D. The level -1 in the
support guarantees that D is at least one. -/
lemma support (hp : p < 1) :
    ∃ D : ℝ, 1 ≤ D ∧ -D ≤ P.l ∧
      ∀ t, P.l ≤ t → P.F t ≤ p * ((t+D)/D)^n := by
  have l : P.l < 0 := by linarith [P.left]
  have r : 0 < P.r := by linarith [P.right]
  let S := {k : ℝ | ∃ b : ℝ, 0 < b ∧ k = (P.root b - P.root 0) / b}
  have top (a : ℝ) (ha : P.l ≤ a) (an : a < 0) :
      (P.root 0 - P.root a) / (-a) ∈ upperBounds S := by
    rintro k ⟨b,hb,rfl⟩
    rw [div_le_div_iff₀ hb (neg_pos.mpr an)]
    linarith [P.secant a b ha an hb]
  let k := sSup S
  have mem (b : ℝ) (hb : 0 < b) : (P.root b - P.root 0) / b ∈ S := ⟨b,hb,rfl⟩
  have low (b : ℝ) (hb : 0 < b) : (P.root b - P.root 0) / b ≤ k :=
    le_csSup ⟨_,top _ le_rfl l⟩ (mem b hb)
  have kp : 0 < k := by
    have lt : P.root 0 < P.root P.r := by
      by_contra! h
      have g := pow_le_pow_left₀ (P.nn P.r (l.le.trans r.le)) h n
      rw [← P.pow _ (l.le.trans r.le),← P.pow _ l.le,P.origin,P.full _ le_rfl] at g
      exact hp.not_ge g
    exact (div_pos (sub_pos.mpr lt) r).trans_le (low _ r)
  have line (t : ℝ) (ht : P.l ≤ t) : P.root t ≤ P.root 0 + k*t := by
    rcases lt_trichotomy t 0 with h|h|h
    · have h' : k ≤ (P.root 0 - P.root t) / (-t) :=
        csSup_le ⟨_,mem _ r⟩ (top _ ht h)
      linarith [(le_div_iff₀ (neg_pos.mpr h)).mp h']
    · simp [h]
    · linarith [(div_le_iff₀ h).mp (low t h)]
  let D := P.root 0 / k
  have d : -P.l ≤ D := by
    apply (le_div_iff₀ kp).mpr
    linarith [P.nn _ le_rfl,line _ le_rfl]
  have d1 : 1 ≤ D := by linarith [P.left]
  refine ⟨D,d1,by linarith,fun t ht => ?_⟩
  have kd : k*D = P.root 0 := by unfold D; field_simp
  have eq : P.root 0 + k*t = P.root 0 * ((t+D)/D) := by
    have dn : 0 < D := by linarith
    rw [← kd]; field_simp; ring
  have z := pow_le_pow_left₀ (P.nn _ ht) (line t ht) n
  rw [eq,mul_pow,← P.pow _ ht,← P.pow _ l.le,P.origin] at z
  exact z

lemma piece (s : ℝ) (h : 0 ≤ s) :
    s - (∫ t in P.l..s, P.F t) + (∫ t in s..max s 1, (1-P.F t)) ≤ μ := by
  let R := max s P.r
  have m : (∫ t in P.l..R, P.F t) = R - μ := by
    have c : (∫ t in P.r..R, P.F t) = R - P.r := by
      calc
        _ = ∫ _ in P.r..R, (1 : ℝ) := by
          apply integral_congr
          rw [uIcc_of_le (le_max_right s P.r)]
          exact fun t ht => P.full t ht.1
        _ = _ := by simp
    rw [← integral_add_adjacent_intervals (P.cont.intervalIntegrable P.l P.r)
      (P.cont.intervalIntegrable P.r R),P.mean,c]
    ring
  have a : max s 1 ≤ R := max_le_max le_rfl P.right
  have z : 0 ≤ ∫ t in max s 1..R, (1-P.F t) :=
    integral_nonneg a (fun t _ => sub_nonneg.mpr (P.le t))
  have g : Continuous (fun t => 1 - P.F t) := continuous_const.sub P.cont
  have join := integral_add_adjacent_intervals (g.intervalIntegrable s (max s 1))
    (g.intervalIntegrable (max s 1) R) (μ := MeasureTheory.volume)
  have total := integral_add_adjacent_intervals (P.cont.intervalIntegrable P.l s)
    (P.cont.intervalIntegrable s R) (μ := MeasureTheory.volume)
  rw [m] at total
  rw [integral_sub (continuous_const.intervalIntegrable _ _) (P.cont.intervalIntegrable s R),
    integral_const,smul_eq_mul,mul_one] at join
  linarith

end Slice

end YiboGaoWeylConvexBalance.Caps
