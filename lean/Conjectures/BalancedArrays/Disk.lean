import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
Elementary replacement for the disk-counting argument. Dividing out
negative roots gives explicit control on the tail of the quotient by
back-substitution. No assumption on the other roots is needed.
-/
namespace BalancedArrays
noncomputable section
open Finset Polynomial

/-- Zero-based indexing by increasing modulus. 'Complete' means that
there is no remaining zero, including complex ones. -/
structure Initial (p : ℝ[X]) (s : ℕ) (u : ℕ → ℝ) : Prop where
  pos : ∀ i < s, 0 < u i
  inc : ∀ i j, i < j → j < s → u i < u j
  root : ∀ i < s, p.eval (-u i) = 0
  simple : ∀ i < s, p.derivative.eval (-u i) ≠ 0
  other : ∀ z : ℂ, p.eval₂ Complex.ofRealHom z = 0 →
    (∃ i < s, z = -(u i : ℂ)) ∨ (s < p.natDegree ∧ ∀ i < s, u i < ‖z‖)

namespace Disk
variable {p q : ℝ[X]} {s : ℕ} {u : ℕ → ℝ} {B : ℝ}

structure Tail (p : ℝ[X]) (s : ℕ) (B : ℝ) : Prop where
  pos : 0 < p.coeff s
  nn : ∀ i, s ≤ i → 0 ≤ p.coeff i
  step : ∀ i, s ≤ i → p.coeff (i+1) ≤ B * p.coeff i
  bnn : 0 ≤ B
  last : p.natDegree ≤ s → B = 0

def Bound (p q : ℝ[X]) (s k : ℕ) (U : ℝ) : Prop :=
  ∀ i, s ≤ i+k →
    p.coeff (i+k) - U * p.coeff (i+k+1) ≤ q.coeff i ∧ q.coeff i ≤ p.coeff (i+k)

theorem tail_lower (h : Tail p s B) (i : ℕ) (hi : s ≤ i)
    {U : ℝ} (hu : 0 ≤ U) (hc : U * B ≤ 3/8) :
    5/8 * p.coeff i ≤ p.coeff i - U * p.coeff (i+1) := by
  linarith [mul_le_mul_of_nonneg_left (h.step i hi) hu,
    mul_le_mul_of_nonneg_right hc (h.nn i hi)]

theorem divide (h : Tail p s B) {k : ℕ} {U t : ℝ} (hu : 0 ≤ U) (ht : 0 < t)
    (hc : (U+t)*B ≤ 3/8) {w : ℝ[X]} (he : Bound p ((X-C (-t))*w) s k U) :
    Bound p w s (k+1) (U+t) := by
  intro i hi
  let P := fun j : ℕ =>
    p.coeff (j+(k+1)) - (U+t) * p.coeff (j+(k+1)+1) ≤ w.coeff j ∧
      w.coeff j ≤ p.coeff (j+(k+1))
  let N := w.natDegree + p.natDegree + i + 1
  apply Nat.decreasingInduction' (P:=P) (n:=N) _ (by unfold N; omega)
  · unfold P
    rw [coeff_eq_zero_of_natDegree_lt (p:=w) (by unfold N; omega),
      coeff_eq_zero_of_natDegree_lt (p:=p) (by unfold N; omega),
      coeff_eq_zero_of_natDegree_lt (p:=p) (by unfold N; omega)]
    simp
  intro j _ hj ih
  have hj' : s ≤ j+(k+1) := by omega
  have H := he (j+1) (by omega)
  rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, neg_mul, sub_neg_eq_add,
    show j+1+k = j+(k+1) by omega] at H
  have hnn : 0 ≤ w.coeff (j+1) := by
    refine le_trans (mul_nonneg (by norm_num) (h.nn (j+1+(k+1)) (by omega)))
      ((tail_lower h _ (by omega) (by positivity) hc).trans ih.1)
  have he' := ih.2
  rw [show j+1+(k+1) = j+(k+1)+1 by omega] at he'
  constructor
  · linarith [mul_le_mul_of_nonneg_left he' ht.le]
  linarith [mul_nonneg ht.le hnn]

structure Removed (p q : ℝ[X]) (u : ℕ → ℝ) (s k : ℕ) : Prop where
  bound : Bound p q s k (∑ i ∈ range k, u i)
  rest : ∀ i, k ≤ i → i < s → q.eval (-u i) = 0
  late : ∀ i, k ≤ i → i < s → p.derivative.eval (-u i) = 0 → q.derivative.eval (-u i) = 0
  mult : ∀ i < k, p.derivative.eval (-u i) = 0 → q.eval (-u i) = 0
  zeros : ∀ z : ℂ, p.eval₂ Complex.ofRealHom z = 0 →
    (∃ i < k, z = -(u i : ℂ)) ∨ q.eval₂ Complex.ofRealHom z = 0

theorem extract (h : Tail p s B) (hu : ∀ i < s, 0 < u i)
    (hi : ∀ i j, i < j → j < s → u i < u j) (hr : ∀ i < s, p.eval (-u i) = 0)
    (hc : (∑ i ∈ range s, u i)*B ≤ 3/8) (k : ℕ) (hk : k ≤ s) :
    ∃ q, Removed p q u s k := by
  induction k with
  | zero =>
    refine ⟨p, ?_, fun i _ => hr i, fun _ _ _ hp => hp, fun i h => by omega, fun _ hz => Or.inr hz⟩
    simp [Bound]
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih (by omega)
    obtain ⟨w, hw⟩ := dvd_iff_isRoot.mpr (show q.IsRoot (-u k) from hq.rest k le_rfl hk)
    refine ⟨w,?_,?_,?_,?_,?_⟩
    · have hsmall : (∑ i ∈ range (k+1), u i)*B ≤ 3/8 := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ h.bnn) hc
        exact sum_le_sum_of_subset_of_nonneg (range_mono hk)
          (fun i h _ => (hu i (mem_range.mp h)).le)
      rw [sum_range_succ] at hsmall ⊢
      exact divide h (sum_nonneg fun i h => (hu i (by simp at h; omega)).le)
        (hu k hk) hsmall (hw ▸ hq.bound)
    · intro i hki his
      have hh := hq.rest i (by omega) his
      rw [hw, eval_mul, eval_sub, eval_X, eval_C] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by linarith [hi k i hki his])
    · intro i hki his hp
      have hh := hq.late i (by omega) his hp
      have hh' := hq.rest i (by omega) his
      rw [hw, eval_mul, eval_sub, eval_X, eval_C] at hh'
      have hn : -u i - -u k ≠ 0 := by linarith [hi k i hki his]
      have he := (mul_eq_zero.mp hh').resolve_left hn
      rw [hw, derivative_mul, eval_add, eval_mul, he, mul_zero, zero_add, eval_mul, eval_sub,
        eval_X, eval_C] at hh
      exact (mul_eq_zero.mp hh).resolve_left hn
    · intro i hik hp
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hik) with rfl|hil
      · have hh := hq.late i le_rfl hk hp
        simpa [hw, derivative_mul] using hh
      have hh := hq.mult i hil hp
      rw [hw, eval_mul, eval_sub, eval_X, eval_C] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by linarith [hi i k hil hk])
    · intro z hz
      rcases hq.zeros z hz with ⟨i,hi,he⟩|hh
      · exact Or.inl ⟨i,by omega,he⟩
      rw [hw, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, map_neg] at hh
      rcases mul_eq_zero.mp hh with he|he
      · exact Or.inl ⟨k,by omega, sub_eq_zero.mp he⟩
      exact Or.inr he

theorem disk_ne (h : Tail p s B) (hq : Bound p q s s (∑ i ∈ range s, u i))
    (hu : ∀ i < s, 0 < u i) (hc : (∑ i ∈ range s, u i)*B ≤ 3/8)
    (z : ℂ) (hz : ‖z‖ * B ≤ 3/8) : q.eval₂ Complex.ofRealHom z ≠ 0 := by
  let W := fun i => p.coeff (i+s) * ‖z‖^i
  have hw (i) : 0 ≤ W i := mul_nonneg (h.nn _ (by omega)) (by positivity)
  have he (i) : W (i+1) ≤ 3/8 * W i := by
    unfold W
    rw [pow_succ, show i+1+s = i+s+1 by omega]
    calc
      _ ≤ B * p.coeff (i+s) * (‖z‖^i * ‖z‖) :=
        mul_le_mul_of_nonneg_right (h.step _ (by omega)) (by positivity)
      _ = ‖z‖ * B * W i := by unfold W; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (hw i)
  have ht (N : ℕ) : ∑ i ∈ range N, W (i+1) ≤ 3/5 * p.coeff s := by
    have H := sum_le_sum (s:=range N) fun i _ => he i
    rw [← mul_sum] at H
    have hs := sum_range_succ W N
    rw [sum_range_succ'] at hs
    have he0 : W 0 = p.coeff s := by simp [W]
    linarith [hw N]
  have hu' := sum_nonneg (s:=range s) (f:=u) fun i hi => (hu i (mem_range.mp hi)).le
  have he' (i) : 5/8 * p.coeff (i+s) ≤ q.coeff i :=
    (tail_lower h _ (by omega) hu' hc).trans (hq i (by omega)).1
  have hnn (i) : 0 ≤ q.coeff i :=
    (mul_nonneg (by norm_num) (h.nn _ (by omega))).trans (he' i)
  intro hzero
  rw [eval₂_eq_sum_range, sum_range_succ', pow_zero, mul_one, add_eq_zero_iff_eq_neg] at hzero
  have H := congrArg norm hzero
  rw [norm_neg] at H
  have hn : q.coeff 0 ≤ ∑ i ∈ range q.natDegree, W (i+1) := by
    rw [← abs_of_nonneg (hnn 0), ← Real.norm_eq_abs, ← Complex.norm_real]
    refine le_trans (le_of_eq H.symm) ((norm_sum_le _ _).trans ?_)
    apply sum_le_sum
    intro i _
    simp only [norm_mul, norm_pow, show ∀ x : ℝ, Complex.ofRealHom x = (x:ℂ) from fun x => rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hnn _)]
    exact mul_le_mul_of_nonneg_right (hq _ (by omega)).2 (by positivity)
  have hh := he' 0
  rw [zero_add] at hh
  linarith [ht q.natDegree, h.pos]

theorem initial (h : Tail p s B) (hu : ∀ i < s, 0 < u i)
    (hi : ∀ i j, i < j → j < s → u i < u j) (hr : ∀ i < s, p.eval (-u i) = 0)
    (hc : (∑ i ∈ range s, u i)*B ≤ 3/8) : Initial p s u := by
  obtain ⟨q,hq⟩ := extract h hu hi hr hc s le_rfl
  have hn := disk_ne h hq.bound hu hc
  have hl (i) (his : i < s) : u i * B ≤ 3/8 :=
    (mul_le_mul_of_nonneg_right (single_le_sum (f:=u)
      (fun j hj => (hu j (mem_range.mp hj)).le) (mem_range.mpr his)) h.bnn).trans hc
  refine ⟨hu,hi,hr,?_,?_⟩
  · intro i his he
    have hh := hq.mult i his he
    apply hn (Complex.ofRealHom (-u i))
    · simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu i his)] using hl i his
    rw [eval₂_at_apply, hh, map_zero]
  intro z hz
  rcases hq.zeros z hz with hh|hh
  · exact Or.inl hh
  have hn' : 3/8 < ‖z‖ * B := lt_of_not_ge (fun he => hn z he hh)
  right
  constructor
  · by_contra! hle
    rw [h.last hle] at hn'
    norm_num at hn'
  intro i his
  by_contra! hle
  exact hn'.not_ge ((mul_le_mul_of_nonneg_right hle h.bnn).trans (hl i his))

end Disk
end
end BalancedArrays
