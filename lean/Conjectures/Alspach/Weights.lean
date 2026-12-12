import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A finite method of conditional expectations. Different tests may
use different error scales. A test needs a drift estimate only when
it is close to its barrier. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

structure Law (Ω : Type*) where
  dom : Finset Ω
  w : Ω → ℝ
  pos : ∀ x ∈ dom, 0 < w x
  total : ∑ x ∈ dom, w x = 1

namespace Law

variable {Ω : Type*} (P : Law Ω)

def avg (f : Ω → ℝ) : ℝ := ∑ x ∈ P.dom, P.w x * f x

@[simp] lemma const (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,P.total,one_mul]

lemma congr {f g : Ω → ℝ} (h : ∀ x ∈ P.dom, f x = g x) :
    P.avg f = P.avg g := sum_congr rfl fun x hx => congrArg (P.w x * ·) (h x hx)

lemma mono {f g : Ω → ℝ} (h : ∀ x ∈ P.dom, f x ≤ g x) :
    P.avg f ≤ P.avg g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (P.pos x hx).le

lemma below {f : Ω → ℝ} {a : ℝ} (h : ∀ x ∈ P.dom, f x ≤ a) : P.avg f ≤ a :=
  (P.mono h).trans_eq (P.const a)

lemma add (f g : Ω → ℝ) : P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp [avg,mul_add,sum_add_distrib]

lemma sub (f g : Ω → ℝ) : P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp [avg,mul_sub,sum_sub_distrib]

lemma scale (c : ℝ) (f : Ω → ℝ) : P.avg (fun x => c * f x) = c * P.avg f := by
  simp [avg,mul_sum,mul_left_comm]

lemma sums {A : Type*} (S : Finset A) (f : A → Ω → ℝ) :
    P.avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, P.avg (f i) := by
  simp only [avg,mul_sum]
  exact sum_comm

lemma select (f : Ω → ℝ) : ∃ x ∈ P.dom, f x ≤ P.avg f := by
  by_contra! h
  have ne : P.dom.Nonempty := by
    by_contra! hn
    have := P.total
    simp [hn] at this
  have : P.avg (fun _ => P.avg f) < P.avg f :=
    sum_lt_sum_of_nonempty ne fun x hx => mul_lt_mul_of_pos_left (h x hx) (P.pos x hx)
  simpa using this

end Law

def fee (r b : ℝ) := Real.exp (-(r*b))

def Safe {Ω : Type*} (P : Law Ω) (r b x : ℝ) (y : Ω → ℝ) : Prop :=
  (∀ a ∈ P.dom, y a ≤ -b) ∨
    (∀ a ∈ P.dom, |y a - x| ≤ 32) ∧ P.avg (fun a => y a - x) ≤ -2048*r

lemma Safe.avg {Ω : Type*} {P : Law Ω} {r b x : ℝ} {y : Ω → ℝ}
    (h : Safe P r b x y) (hr : 0 < r) (hs : 32*r ≤ 1) :
    P.avg (fun a => Real.exp (r*y a)) ≤ Real.exp (r*x) + fee r b := by
  rcases h with low|⟨step,drift⟩
  · apply P.below
    intro a ha
    apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    rw [fee,Real.exp_le_exp,← mul_neg]
    exact mul_le_mul_of_nonneg_left (low a ha) hr.le
  let d (a : Ω) := y a - x
  have up : ∀ a ∈ P.dom, Real.exp (r*y a) ≤
      Real.exp (r*x) * (1 + r*d a + 2048*r^2) := by
    intro a ha
    rw [show r*y a = r*x + r*d a by unfold d; ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have sm : |r*d a| ≤ 32*r := by
      rw [abs_mul,abs_of_pos hr,mul_comm]
      exact mul_le_mul_of_nonneg_right (step a ha) hr.le
    have est := Real.abs_exp_sub_one_sub_id_le (sm.trans hs)
    have sq := pow_le_pow_left₀ (abs_nonneg _) sm 2
    rw [sq_abs] at sq
    nlinarith [(le_abs_self _).trans est]
  apply (P.mono up).trans
  rw [P.scale,P.add,P.add,P.const,P.const,P.scale]
  apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  change P.avg d ≤ _ at drift
  nlinarith [mul_le_mul_of_nonneg_left drift hr.le]

/-- At each step choose an outcome controlling the sum of all the
barriers. A choice is required only from states satisfying the tests. -/
theorem follow {Ω S A : Type*} (T : Finset A) (N : ℕ) (init : S)
    (ok : ℕ → S → Prop) (x : ℕ → S → A → ℝ) (r b : A → ℝ)
    (hr : ∀ i ∈ T, 0 < r i ∧ 32*r i ≤ 1)
    (cost : (N+1 : ℝ) * ∑ i ∈ T, fee (r i) (b i) < 1)
    (start : ok 0 init) (low : ∀ i ∈ T, x 0 init i ≤ -b i)
    (step : ∀ j < N, ∀ s, ok j s → (∀ i ∈ T, x j s i ≤ 0) →
      ∃ (P : Law Ω) (g : Ω → S), (∀ a ∈ P.dom, ok (j+1) (g a)) ∧
        ∀ i ∈ T, Safe P (r i) (b i) (x j s i) (fun a => x (j+1) (g a) i)) :
    ∃ s, ok N s ∧ ∀ i ∈ T, x N s i ≤ 0 := by
  let F := ∑ i ∈ T, fee (r i) (b i)
  let Φ (j : ℕ) (s : S) := ∑ i ∈ T, Real.exp (r i*x j s i)
  have f0 : 0 ≤ F := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have valid (j : ℕ) (hj : j ≤ N) (s : S) (bound : Φ j s ≤ (j+1 : ℝ)*F) :
      ∀ i ∈ T, x j s i ≤ 0 := by
    intro i hi
    have l : Real.exp (r i*x j s i) ≤ Φ j s :=
      single_le_sum (f := fun i => Real.exp (r i*x j s i)) (fun _ _ => (Real.exp_pos _).le) hi
    have high : Real.exp (r i*x j s i) < 1 :=
      lt_of_le_of_lt (l.trans (bound.trans (mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr hj) _) f0))) cost
    have := Real.exp_lt_one_iff.mp high
    exact le_of_not_gt fun h' => this.not_ge (mul_pos (hr i hi).1 h').le
  have run (j : ℕ) (hj : j ≤ N) : ∃ s, ok j s ∧ Φ j s ≤ (j+1 : ℝ)*F := by
    induction j with
    | zero =>
      refine ⟨init,start,?_⟩
      simp only [Nat.cast_zero,zero_add,one_mul]
      refine sum_le_sum fun i hi => ?_
      rw [fee,Real.exp_le_exp,← mul_neg]
      exact mul_le_mul_of_nonneg_left (low i hi) (hr i hi).1.le
    | succ j ih =>
      obtain ⟨s,o,u⟩ := ih (by omega)
      obtain ⟨P,g,next,safe⟩ := step j hj s o (valid j (by omega) s u)
      obtain ⟨a,ha,sa⟩ := P.select fun a => Φ (j+1) (g a)
      refine ⟨_,next a ha,sa.trans ?_⟩
      unfold Φ
      rw [P.sums T (fun i a => Real.exp (r i * x (j+1) (g a) i))]
      refine le_trans (sum_le_sum fun i hi => (safe i hi).avg (hr i hi).1 (hr i hi).2) ?_
      rw [sum_add_distrib,Nat.cast_succ]
      change Φ j s + F ≤ _
      linarith
  obtain ⟨s,o,u⟩ := run N le_rfl
  exact ⟨s,o,valid N le_rfl s u⟩

end Alspach
