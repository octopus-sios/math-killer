import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bapat–Sunder: concentric circles at bounded additive loss

The two chart variables are scaled as in the transfer in PROOF.md.
We use odd circle sizes and a weighted coefficient argument in place
of projective integration. All norms in the conclusion are finite sums.
-/

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open Real (sqrt log exp)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

abbrev P := MvPolynomial (Fin 2) ℂ

def index (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

def term (a b : ℕ) (z : ℂ) : P := monomial (index a b) z

theorem term_mul (a b c e : ℕ) (z u : ℂ) :
    term a b z * term c e u = term (a+c) (b+e) (z*u) := by
  simp only [term, monomial_mul_monomial, index, Finsupp.single_add]
  congr 2
  abel

theorem term_zero (z : ℂ) : term 0 0 z = C z := by
  simp [term, index]

/-- An l¹ majorant certificate, also tracking the available degrees. -/
inductive Budget (w : ℕ → ℝ) (d : ℕ) : P → ℝ → Prop
| atom (a b : ℕ) (z : ℂ) (h : a+b ≤ d) :
    Budget w d (term a b z) (‖z‖ * w (a+b))
| add {p q : P} {x y : ℝ} (hp : Budget w d p x) (hq : Budget w d q y) :
    Budget w d (p+q) (x+y)
| mono {p : P} {x y : ℝ} (hp : Budget w d p x) (h : x ≤ y) :
    Budget w d p y

namespace Budget
variable {p q : P} {x y : ℝ} {w v : ℕ → ℝ} {d e : ℕ}

theorem nonneg (h : Budget w d p x) (hw : ∀ i, 0 ≤ w i) : 0 ≤ x := by
  induction h with
  | atom => exact mul_nonneg (norm_nonneg _) (hw _)
  | add _ _ h k => exact add_nonneg h k
  | mono _ h k => exact k.trans h

theorem widen (h : Budget w d p x) (he : d ≤ e) : Budget w e p x := by
  induction h with
  | atom a b z hab => exact atom _ _ _ (hab.trans he)
  | add _ _ h k => exact h.add k
  | mono _ h k => exact k.mono h

theorem neg (h : Budget w d p x) : Budget w d (-p) x := by
  induction h with
  | atom a b z hab =>
    simpa [term] using (atom (w := w) a b (-z) hab)
  | add _ _ h k => rw [neg_add]; exact h.add k
  | mono _ h k => exact k.mono h

theorem sub (h : Budget w d p x) (k : Budget w d q y) :
    Budget w d (p-q) (x+y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Budget w d p x) (k : Budget v e q y)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hm : ∀ i ≤ d, ∀ j ≤ e, w (i+j) ≤ w i * v j) :
    Budget w (d+e) (p*q) (x*y) := by
  induction h with
  | add _ _ h k => rw [add_mul, add_mul]; exact h.add k
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_right le (k.nonneg hv))
  | atom a b z hab =>
    induction k with
    | add _ _ h k => rw [mul_add, mul_add]; exact h.add k
    | mono _ le ih =>
      exact ih.mono (mul_le_mul_of_nonneg_left le (mul_nonneg (norm_nonneg _) (hw _)))
    | atom c f u hcf =>
      rw [term_mul]
      refine (atom _ _ _ (by omega)).mono ?_
      rw [show a+c+(b+f)=a+b+(c+f) by omega, norm_mul]
      convert mul_le_mul_of_nonneg_left (hm _ hab _ hcf) (mul_nonneg (norm_nonneg z)
        (norm_nonneg u)) using 1
      ring

end Budget

def geo (R : ℝ) (k : ℕ) := R^k
theorem geo_nn {R : ℝ} (h : 0 ≤ R) (k : ℕ) : 0 ≤ geo R k := pow_nonneg h k

theorem budget_const (R : ℝ) (d : ℕ) (z : ℂ) :
    Budget (geo R) d (C z) ‖z‖ := by
  simpa only [term_zero, geo, Nat.add_zero, pow_zero, mul_one] using
    (Budget.atom (w := geo R) 0 0 z (Nat.zero_le d))

/-- Majorant on a polynomial in an extra angular variable, with values in P.
The angular variable is evaluated on roots of unity, but priced at t ≥ 1. -/
inductive Tilt (R t : ℝ) (d : ℕ) : (ℂ → P) → ℝ → Prop
| atom (k : ℕ) {p : P} {x : ℝ} (h : Budget (geo R) d p x) :
    Tilt R t d (fun z => C (z^k) * p) (x * t^k)
| add {f g : ℂ → P} {x y : ℝ} (hf : Tilt R t d f x) (hg : Tilt R t d g y) :
    Tilt R t d (fun z => f z + g z) (x+y)
| mono {f : ℂ → P} {x y : ℝ} (hf : Tilt R t d f x) (h : x ≤ y) :
    Tilt R t d f y

namespace Tilt
variable {f g : ℂ → P} {R t x y : ℝ} {d e : ℕ}

theorem nonneg (h : Tilt R t d f x) (hR : 0 ≤ R) (ht : 0 ≤ t) : 0 ≤ x := by
  induction h with
  | atom k h => exact mul_nonneg (h.nonneg (geo_nn hR)) (pow_nonneg ht _)
  | add _ _ h k => exact add_nonneg h k
  | mono _ h k => exact k.trans h

theorem mul (h : Tilt R t d f x) (k : Tilt R t e g y)
    (hR : 0 ≤ R) (ht : 0 ≤ t) :
    Tilt R t (d+e) (fun z => f z * g z) (x*y) := by
  induction h with
  | add _ _ h k => simp only [add_mul]; exact h.add k
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_right le (k.nonneg hR ht))
  | atom i hi =>
    induction k with
    | add _ _ h k => simp only [mul_add]; exact h.add k
    | mono _ le ih =>
      exact ih.mono (mul_le_mul_of_nonneg_left le
        (mul_nonneg (hi.nonneg (geo_nn hR)) (pow_nonneg ht _)))
    | atom j hj =>
      have h := atom (t := t) (i+j) (hi.mul hj (geo_nn hR) (geo_nn hR)
        (by intros; simp [geo, pow_add]))
      simp only [pow_add, map_mul] at h
      convert h using 1
      · funext z; ring
      · ring

theorem one (R t : ℝ) (d : ℕ) : Tilt R t d (fun _ => 1) 1 := by
  simpa using (atom (t := t) 0 (budget_const R d 1))

theorem prod {α : Type} (s : Finset α) (F : α → ℂ → P) (hR : 0 ≤ R) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, Tilt R t 1 (F i) x) :
    Tilt R t s.card (fun z => ∏ i ∈ s, F i z) (x^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one R t 0
  | @insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, pow_succ]
    have k := (ih (fun j hj => h j (mem_insert_of_mem hj))).mul
      (h i (mem_insert_self ..)) hR ht
    simpa only [mul_comm] using k

theorem sum {α : Type} (s : Finset α) (F : α → ℂ → P)
    (h : ∀ i ∈ s, Tilt R t d (F i) x) :
    Tilt R t d (fun z => ∑ i ∈ s, F i z) (s.card * x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (atom (t := t) 0 (budget_const R d 0))
  | @insert i s hi ih =>
    simp only [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    rw [add_comm _ x]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

def avg (m : ℕ) (u : ℂ) (f : ℂ → P) : P :=
  C ((m : ℂ)⁻¹) * ∑ i ∈ range m, f (u^i)

theorem avg_eq {m : ℕ} (hm : 0 < m) {u : ℂ} (h : ∀ i : ℕ, f (u^i) = f 1) :
    avg m u f = f 1 := by
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [avg, h, sum_const, card_range, nsmul_eq_mul, ← map_natCast (C : ℂ →+* P),
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

theorem avg_add (m : ℕ) (u : ℂ) (f g : ℂ → P) :
    avg m u (fun z => f z + g z) = avg m u f + avg m u g := by
  simp [avg, sum_add_distrib, mul_add]

theorem filter_bound {m : ℕ} (hm : 0 < m) {u : ℂ} (hu : IsPrimitiveRoot u m)
    (hR : 0 ≤ R) (ht : 1 ≤ t) (h : Tilt R t d f x) :
    Budget (geo R) d (avg m u f - f 0) (x / t^m) := by
  have ht0 : 0 < t := by linarith
  induction h with
  | mono _ le ih => exact ih.mono (div_le_div_of_nonneg_right le (by positivity))
  | add _ _ h k =>
    rw [avg_add, add_sub_add_comm, add_div]
    exact h.add k
  | @atom k p x h =>
    have hx := h.nonneg (geo_nn hR)
    have z : Budget (geo R) d 0 (x*t^k / t^m) := by
      have z' : Budget (geo R) d 0 0 := by simpa using budget_const R d 0
      exact z'.mono (by positivity)
    by_cases hk : k = 0
    · rw [avg_eq hm (by simp [hk])]
      simpa [hk] using z
    simp only [zero_pow hk, map_zero, zero_mul, sub_zero]
    by_cases hu' : u^k = 1
    · rw [avg_eq hm (by
        intro i
        rw [← pow_mul, Nat.mul_comm i k, pow_mul, hu', one_pow, one_pow])]
      simp only [one_pow, map_one, one_mul]
      have hkm : m ≤ k := by
        by_contra! hlt
        exact hu.pow_ne_one_of_pos_of_lt (by omega) hlt hu'
      refine h.mono ((le_div_iff₀ (by positivity : 0 < t^m)).2 ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hkm) hx
    · have hsum : ∑ i ∈ range m, (u^i)^k = 0 := by
        simp_rw [show ∀ i : ℕ, (u^i)^k = (u^k)^i from fun i => by
          rw [← pow_mul, ← pow_mul, mul_comm]]
        apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hu')
        rw [geom_sum_mul]
        rw [← pow_mul, mul_comm, pow_mul, hu.pow_eq_one, one_pow, sub_self]
      rw [avg, ← sum_mul, ← map_sum, hsum, map_zero, zero_mul, mul_zero]
      exact z

end Tilt



section Circles
open Polynomial (nthRootsFinset mem_nthRootsFinset)

/-- The angular point is ξ = exp(-iθ), inverse radius B. The real case
uses A = 1/√n, G = B²/2 and v = 1. Complex: A = v = 0 and G = B². -/
def factor (A B : ℝ) (ξ : ℂ) : P :=
  1 + C ξ * term 0 1 B + C (ξ^2) * term 1 0 A

def mark (G v : ℝ) (ξ : ℂ) : P := C (G : ℂ) + C (ξ^2) * C ((v*G : ℝ) : ℂ)

def roots (m : ℕ) := nthRootsFinset m (1 : ℂ)
def blockH (m : ℕ) (A B : ℝ) (z : ℂ) : P :=
  ∏ ξ ∈ roots m, factor A B (z*ξ)

def blockT (m : ℕ) (A B G v : ℝ) (z : ℂ) : P :=
  ∑ ξ ∈ roots m, mark G v (z*ξ) *
    ∏ η ∈ (roots m).erase ξ, factor A B (z*η)

theorem roots_card {m : ℕ} (hm : 0 < m) : (roots m).card = m :=
  (Complex.isPrimitiveRoot_exp m hm.ne').card_nthRootsFinset

theorem mem_roots {m : ℕ} (hm : 0 < m) {z : ℂ} : z ∈ roots m ↔ z^m = 1 :=
  mem_nthRootsFinset hm 1

theorem rotate {m : ℕ} (hm : 0 < m) (A B G v : ℝ) {z : ℂ} (hz : z^m = 1) :
    blockH m A B z = blockH m A B 1 ∧ blockT m A B G v z = blockT m A B G v 1 := by
  have hn : z ≠ 0 := by
    intro he
    rw [he, zero_pow hm.ne'] at hz
    exact zero_ne_one hz
  have hi : ∀ a ∈ roots m, z*a ∈ roots m := by
    intro a ha
    rw [mem_roots hm, mul_pow, hz, (mem_roots hm).mp ha, one_mul]
  have hj : ∀ a ∈ roots m, z⁻¹*a ∈ roots m := by
    intro a ha
    rw [mem_roots hm, mul_pow, inv_pow, hz, (mem_roots hm).mp ha, inv_one, one_mul]
  constructor
  · exact prod_bij' (fun a _ => z*a) (fun a _ => z⁻¹*a) hi hj
      (by intros; simp [hn]) (by intros; simp [hn]) (by intros; simp)
  refine sum_bij' (fun a _ => z*a) (fun a _ => z⁻¹*a) hi hj
    (by intros; simp [hn]) (by intros; simp [hn]) ?_
  intro a ha
  simp only [one_mul]
  congr 1
  refine prod_bij' (fun b _ => z*b) (fun b _ => z⁻¹*b) ?_ ?_ (by intros; simp [hn])
    (by intros; simp [hn]) (by intros; rfl)
  · intro b hb
    obtain ⟨hb1, hb2⟩ := mem_erase.mp hb
    exact mem_erase.mpr ⟨fun h => hb1 (mul_left_cancel₀ hn h), hi _ hb2⟩
  · intro b hb
    obtain ⟨hb1, hb2⟩ := mem_erase.mp hb
    refine mem_erase.mpr ⟨?_, hj _ hb2⟩
    intro h
    apply hb1
    rw [← h, mul_inv_cancel_left₀ hn]

theorem block_zero {m : ℕ} (hm : 0 < m) (A B G v : ℝ) :
    blockH m A B 0 = 1 ∧ blockT m A B G v 0 = C ((m*G : ℝ) : ℂ) := by
  simp [blockH, blockT, mark, factor, roots_card hm, nsmul_eq_mul]

theorem tilt_factor {A B R t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    Tilt R t 1 (fun z => factor A B (z*ξ)) (1 + B*R*t + A*R*t^2) := by
  have h := ((Tilt.one R t 1).add
    (Tilt.atom 1 (Budget.atom (w := geo R) (d := 1) 0 1 (ξ * B) (by decide)))).add
    (Tilt.atom 2 (Budget.atom (w := geo R) (d := 1) 1 0 (ξ^2 * A) (by decide)))
  simpa only [factor, term, pow_one, pow_zero, Nat.add_zero, Nat.zero_add, geo, norm_mul, norm_pow, hξ, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hB, abs_of_nonneg hA, one_pow, one_mul, mul_pow, map_mul,
    C_mul_monomial, mul_assoc] using h

theorem tilt_mark {v G R t : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (hG : 0 ≤ G)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    Tilt R t 1 (fun z => mark G v (z*ξ)) (G*(1+t^2)) := by
  have h := (Tilt.atom (t := t) 0 (budget_const R 1 (G : ℂ))).add
    (Tilt.atom 2 (budget_const R 1 (ξ^2 * ((v*G : ℝ) : ℂ))))
  simp only [pow_zero, one_mul, map_one, mul_one, norm_mul, norm_pow, hξ, one_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hG, abs_of_nonneg hv, abs_of_nonneg (mul_nonneg hv hG),
    map_mul, ← mul_assoc] at h
  simp only [mark, mul_pow, map_mul, ← mul_assoc]
  refine h.mono ?_
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hv') hG) (sq_nonneg t)]

/-- A ring of m factors costs only its tilted price divided by t^m,
except for the angular constant term. -/
theorem ring_estimate {m : ℕ} (hm : 0 < m) {A B G v R t : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hR : 0 ≤ R) (ht : 1 ≤ t) :
    let F := 1 + B*R*t + A*R*t^2
    Budget (geo R) m (blockH m A B 1 - 1) (F^m / t^m) ∧
    Budget (geo R) m (blockT m A B G v 1 - C ((m*G : ℝ) : ℂ))
      (m * (G*(1+t^2) * F^(m-1)) / t^m) := by
  let F := 1 + B*R*t + A*R*t^2
  have ht0 : 0 ≤ t := by linarith
  have hp (s : Finset ℂ) (hs : s ⊆ roots m) :
      Tilt R t s.card (fun z => ∏ ξ ∈ s, factor A B (z*ξ)) (F^s.card) := by
    apply Tilt.prod s (fun ξ z => factor A B (z*ξ)) hR ht0
    intro ξ hξ
    exact tilt_factor hA hB (Complex.norm_eq_one_of_pow_eq_one
      ((mem_roots hm).mp (hs hξ)) hm.ne')
  have hp' : Tilt R t m (blockH m A B) (F^m) := by
    have b := hp (roots m) (Subset.refl _)
    rw [roots_card hm] at b
    exact b
  have hq : Tilt R t m (blockT m A B G v) (m * (G*(1+t^2) * F^(m-1))) := by
    have h := Tilt.sum (d := m) (R := R) (t := t) (x := G*(1+t^2) * F^(m-1))
      (roots m) (fun ξ z => mark G v (z*ξ) *
        ∏ η ∈ (roots m).erase ξ, factor A B (z*η))
    rw [roots_card hm] at h
    apply h
    intro ξ hξ
    have k := hp _ (erase_subset ξ (roots m))
    rw [card_erase_of_mem hξ, roots_card hm] at k
    have l := (tilt_mark hv hv' hG
      (Complex.norm_eq_one_of_pow_eq_one ((mem_roots hm).mp hξ) hm.ne')).mul k hR ht0
    rwa [show 1+(m-1)=m by omega] at l
  have hu := Complex.isPrimitiveRoot_exp m hm.ne'
  have rot (i : ℕ) := rotate hm A B G v (z := (Complex.exp
    (2 * Real.pi * Complex.I / m))^i) (by
      rw [← pow_mul, Nat.mul_comm i m, pow_mul, hu.pow_eq_one, one_pow])
  have h := hp'.filter_bound hm hu hR ht
  have k := hq.filter_bound hm hu hR ht
  rw [Tilt.avg_eq hm (fun i => (rot i).1), (block_zero hm A B G v).1] at h
  rw [Tilt.avg_eq hm (fun i => (rot i).2), (block_zero hm A B G v).2] at k
  exact ⟨h, k⟩

end Circles

/-- Square root of an upper bound on the transfer weight, using
a! b! ≤ (a+b)! to combine the two transverse coordinates. -/
def wt (n k : ℕ) := sqrt ((n:ℝ)^k * k.factorial * (n-k).factorial / n.factorial)

theorem wt_nn (n k : ℕ) : 0 ≤ wt n k := Real.sqrt_nonneg _

@[simp] theorem wt_zero (n : ℕ) : wt n 0 = 1 := by
  have ha : (n.factorial:ℝ) ≠ 0 := by positivity
  simp [wt, ha]

theorem wt_sq (n k : ℕ) : wt n k ^ 2 =
    (n:ℝ)^k * k.factorial * (n-k).factorial / n.factorial :=
  Real.sq_sqrt (by positivity)

theorem wt_rec {n k : ℕ} (h : k < n) :
    wt n (k+1)^2 * ((n:ℝ)-k) = wt n k^2 * n * (k+1:ℝ) := by
  have he : (n-k).factorial = (n-k) * (n-(k+1)).factorial := by
    conv => lhs; rw [show n-k = n-(k+1)+1 by omega, Nat.factorial_succ]
    rw [show n-(k+1)+1 = n-k by omega]
  rw [wt_sq, wt_sq, Nat.factorial_succ, he, pow_succ]
  push_cast [Nat.cast_sub h.le]
  ring

def rad (N j : ℝ) := j * N / (N-j)

theorem wt_step {n k j : ℕ} (hj : (j:ℝ) < sqrt n) (hk : k+1 ≤ j^2) :
    wt n (k+1) ≤ wt n k * rad (sqrt n) j := by
  have hN := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hk' : (k:ℝ)+1 ≤ (j:ℝ)^2 := by exact_mod_cast hk
  have hn : (k:ℝ) < n := by nlinarith
  have hk'' : k < n := by exact_mod_cast hn
  have hd : 0 < sqrt n - j := sub_pos.mpr hj
  have hr : 0 ≤ rad (sqrt n) j := by unfold rad; positivity
  have hw := wt_nn n k
  apply le_of_sq_le_sq _ (mul_nonneg hw hr)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hn)
  rw [wt_rec hk'', mul_pow]
  calc
    _ ≤ wt n k^2 * n * (j:ℝ)^2 := by gcongr
    _ = wt n k^2 * rad (sqrt n) j ^ 2 * (sqrt n - j)^2 := by
      unfold rad
      conv => rhs; rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hd.ne', mul_pow, hN]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ j by positivity) hd.le]

theorem wt_growth {n j : ℕ} (hj : (j:ℝ) < sqrt n) (k l : ℕ) (hkl : k+l ≤ j^2) :
    wt n (k+l) ≤ wt n k * geo (rad (sqrt n) j) l := by
  have hd := sub_pos.mpr hj
  have hr : 0 ≤ rad (sqrt n) j := by unfold rad; positivity
  unfold geo
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← mul_assoc]
    exact (wt_step hj hkl).trans (mul_le_mul_of_nonneg_right (ih (by omega)) hr)

/-! The two losses in the inverse radius, one at each end of the range,
are summable against the harmonic measure. -/

def slack (N j : ℝ) := 1 / sqrt j + sqrt j / sqrt N

def invRadius (N j : ℝ) := (1 - 6 * slack N j) / rad N j

structure Good (N j : ℝ) : Prop where
  lo : 400 ≤ j
  hi : 400*j ≤ N

namespace Good
variable {N j : ℝ} (h : Good N j)
include h

theorem jp : 0 < j := by linarith [h.lo]
theorem lt : j < N := by linarith [h.lo,h.hi]
theorem np : 0 < N := h.jp.trans h.lt
theorem rp : 0 < rad N j := by
  have := h.jp
  have := h.np
  have := sub_pos.mpr h.lt
  unfold rad
  positivity

theorem jr : j ≤ rad N j := by
  rw [rad, le_div_iff₀ (sub_pos.mpr h.lt)]
  nlinarith [sq_nonneg j]
theorem sp : 0 < slack N j := by
  have := h.jp
  have := h.np
  unfold slack
  positivity

theorem small : slack N j ≤ 1/10 := by
  have := h.jp
  have := h.np
  have h₁ : 20 ≤ sqrt j := (Real.le_sqrt (by norm_num) h.jp.le).mpr (by linarith [h.lo])
  have h₂ : 20 * sqrt j ≤ sqrt N := by
    apply (Real.le_sqrt (by positivity) h.np.le).mpr
    rw [mul_pow, Real.sq_sqrt h.jp.le]
    linarith [h.hi]
  have h₃ : 1/sqrt j ≤ 1/20 := one_div_le_one_div_of_le (by norm_num) h₁
  have h₄ : sqrt j / sqrt N ≤ 1/20 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold slack
  linarith

theorem pinv : 0 < invRadius N j :=
  div_pos (by linarith [h.small]) h.rp

theorem inv_le : invRadius N j ≤ 1/j := by
  have := h.sp
  exact (div_le_div_of_nonneg_right (show 1 - 6 * slack N j ≤ 1 by linarith)
    h.rp.le).trans (one_div_le_one_div_of_le h.jp h.jr)

theorem slack_sq : j/N ≤ slack N j ^ 2 := by
  have := h.jp
  have := h.np
  have hle : sqrt j / sqrt N ≤ slack N j := by
    unfold slack
    exact le_add_of_nonneg_left (by positivity)
  have hc := pow_le_pow_left₀ (by positivity) hle 2
  rwa [div_pow, Real.sq_sqrt h.jp.le, Real.sq_sqrt h.np.le] at hc

theorem rad_le : rad N j / N ≤ 2 * slack N j ^ 2 := by
  have := h.np
  have := sub_pos.mpr h.lt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.slack_sq (by norm_num))
  unfold rad
  field_simp
  nlinarith [h.hi, h.lo]

theorem price : 1 ≤ 1 / slack N j :=
  (one_le_div h.sp).mpr (by linarith [h.small])

theorem price_sq : (1 / slack N j) ^ 2 ≤ j := by
  have := h.jp
  have := h.np
  have hs : 1 ≤ sqrt j * slack N j := by
    have hm : 1 / sqrt j ≤ slack N j := le_add_of_nonneg_right (by positivity)
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hm
  have hp := (div_le_iff₀ h.sp).mpr hs
  simpa only [Real.sq_sqrt h.jp.le] using pow_le_pow_left₀ (one_div_nonneg.mpr h.sp.le) hp 2

theorem tilt_le {A : ℝ} (hA : A ≤ 1/N) :
    let t := 1 / slack N j
    let R := rad N j
    (1 + invRadius N j * R * t + A * R * t^2) / t ≤ 1 - slack N j := by
  have hs := h.sp
  have hr := h.rp
  have ha : A * rad N j ≤ 2 * slack N j ^ 2 := by
    calc
      _ ≤ 1/N * rad N j := mul_le_mul_of_nonneg_right hA hr.le
      _ = rad N j / N := by ring
      _ ≤ _ := h.rad_le
  dsimp only [invRadius]
  rw [div_mul_cancel₀ _ hr.ne']
  field_simp
  nlinarith

theorem damp {m : ℕ} (hm : j ≤ m) :
    (1 - slack N j)^m ≤ 24 / j^2 := by
  have hj := h.jp
  have hs := h.sp
  have hn := h.np
  have hle : sqrt j ≤ m * slack N j := by
    calc
      _ = j * (1/sqrt j) := by
        field_simp
        nlinarith [Real.sq_sqrt hj.le]
      _ ≤ _ := mul_le_mul hm (le_add_of_nonneg_right (by positivity)) (by positivity)
        (by positivity)
  calc
    _ ≤ exp (-(slack N j)) ^ m := by
      apply pow_le_pow_left₀ (by linarith [h.small])
      linarith [Real.add_one_le_exp (-(slack N j))]
    _ ≤ exp (-(sqrt j)) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      linarith
    _ ≤ _ := by
      have hb := Real.pow_div_factorial_le_exp (sqrt j) (by positivity) 4
      rw [show (4:ℕ).factorial = 24 by decide, show (4:ℕ)=2*2 by decide,
        pow_mul, Real.sq_sqrt hj.le] at hb
      norm_num at hb
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith

theorem loss : 1 - 7 * slack N j ≤ j * invRadius N j := by
  have hn := h.np
  have hj := h.jp
  have hd := sub_pos.mpr h.lt
  have h₁ : j / N ≤ slack N j := h.slack_sq.trans (by nlinarith [h.small, h.sp])
  have h₂ : j * invRadius N j = (1-6*slack N j)*(1-j/N) := by
    unfold invRadius rad
    field_simp
  rw [h₂]
  nlinarith [mul_nonneg h.sp.le (div_nonneg hj.le hn.le)]

end Good

structure Packet where
  H : P
  T : P
  L : ℝ

def Packet.err (p : Packet) : P := p.T - C (p.L : ℂ) * p.H

def Packet.join (p q : Packet) : Packet :=
  ⟨p.H * q.H, p.T * q.H + p.H * q.T, p.L + q.L⟩

theorem Packet.err_join (p q : Packet) :
    (p.join q).err = p.err * q.H + p.H * q.err := by
  simp only [Packet.err, Packet.join, Complex.ofReal_add, map_add]
  ring

def circle (m : ℕ) (N j v γ : ℝ) : Packet :=
  let A := v/N
  let B := invRadius N j
  let G := γ * B^2
  ⟨blockH m A B 1, blockT m A B G v 1, m*G⟩

structure Mode (v γ : ℝ) : Prop where
  v0 : 0 ≤ v
  v1 : v ≤ 1
  gpos : 0 < γ
  g1 : γ ≤ 1

theorem gain_bounds {m : ℕ} {N j v γ : ℝ}
    (h : Good N j) (hM : Mode v γ) (hm : (m:ℝ) ≤ 2*j) :
    0 ≤ (circle m N j v γ).L ∧ (circle m N j v γ).L ≤ 2/j := by
  have hj := h.jp
  have := hM.gpos.le
  dsimp only [circle]
  constructor
  · positivity
  calc
    _ ≤ 2*j * (1*(1/j)^2) := by
      have := h.pinv
      gcongr
      · exact hM.g1
      · exact h.inv_le
    _ = _ := by field_simp

theorem circle_budget {m : ℕ} {N j v γ : ℝ}
    (h : Good N j) (hM : Mode v γ) (hm : j ≤ m) (hm' : (m:ℝ) ≤ 2*j) :
    let p := circle m N j v γ
    Budget (geo (rad N j)) m p.H (1 + 24/j^2) ∧
    Budget (geo (rad N j)) m p.err (144/j^2) := by
  let R := rad N j
  let t := 1 / slack N j
  let A := v/N
  let B := invRadius N j
  let G := γ * B^2
  let F := 1 + B*R*t + A*R*t^2
  let p := circle m N j v γ
  have hN := h.np
  have hj := h.jp
  have hv := hM.v0
  have hg := hM.gpos.le
  have hA : 0 ≤ A := div_nonneg hv hN.le
  have hB : 0 < B := h.pinv
  have hR : 0 < R := h.rp
  have hG : 0 ≤ G := mul_nonneg hg (sq_nonneg _)
  have ht : 1 ≤ t := h.price
  have ht0 : 0 < t := by linarith
  have hF : 1 ≤ F := by
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hF0 : 0 < F := by linarith
  have hm0 : 0 < m := by exact_mod_cast hj.trans_le hm
  obtain ⟨u,w⟩ := ring_estimate hm0 hA hB.le hG hv hM.v1 hR.le ht
  have hu : F^m / t^m ≤ 24/j^2 := by
    rw [← div_pow]
    exact (pow_le_pow_left₀ (by positivity)
      (h.tilt_le (div_le_div_of_nonneg_right hM.v1 hN.le)) m).trans (h.damp hm)
  obtain ⟨hl,hl'⟩ := gain_bounds h hM hm'
  have hl1 : p.L ≤ 1 := hl'.trans ((div_le_iff₀ hj).2 (by linarith [h.lo]))
  have hfac : m*G * (1+t^2) ≤ 4 := by
    calc
      _ ≤ 2/j * (1+j) := mul_le_mul hl' (add_le_add_right h.price_sq _) (by positivity)
        (by positivity)
      _ ≤ 4 := by
        field_simp
        linarith [h.lo]
  have hw : (m * (G*(1+t^2)*F^(m-1))) / t^m ≤ 96/j^2 := by
    calc
      _ = (m*G * (1+t^2)) * (F^(m-1) / t^m) := by ring
      _ ≤ 4 * (24/j^2) := by
        apply mul_le_mul hfac _ (by positivity) (by norm_num)
        exact (div_le_div_of_nonneg_right (pow_le_pow_right₀ hF (Nat.sub_le m 1))
          (by positivity)).trans hu
      _ = _ := by ring
  have b : Budget (geo R) m (p.H-1) (24/j^2) := u.mono hu
  have c : Budget (geo R) m (p.T - C (p.L : ℂ)) (96/j^2) := w.mono hw
  have e : Budget (geo R) 0 (C (p.L : ℂ)) 1 := by
    apply (budget_const R 0 _).mono
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
    exact hl1
  have f := e.mul b (geo_nn hR.le) (geo_nn hR.le) (by intros; simp [geo, pow_add])
  rw [zero_add, one_mul] at f
  change Budget (geo R) m p.H _ ∧ Budget (geo R) m p.err _
  constructor
  · have o : Budget (geo R) m 1 1 := by simpa using budget_const R m 1
    simpa using o.add b
  · have he : p.err = (p.T - C (p.L : ℂ)) - C (p.L : ℂ) * (p.H-1) := by
      unfold Packet.err
      ring
    rw [he]
    refine (c.sub f).mono ?_
    field_simp
    norm_num

theorem circle_const (m : ℕ) (N j v γ : ℝ) :
    constantCoeff (circle m N j v γ).H = 1 := by
  have hx (a b : ℕ) (z : ℂ) (hab : index a b ≠ 0) : constantCoeff (term a b z) = 0 := by
    simp [constantCoeff_eq, term, coeff_monomial, hab]
  have h₁ (z : ℂ) := hx 0 1 z (by simp [index])
  have h₂ (z : ℂ) := hx 1 0 z (by simp [index])
  simp [circle, blockH, factor, h₁, h₂]


def penalty (N j : ℝ) := 2 - 2 / sqrt j + 2 * sqrt j / sqrt N

def target (N j γ : ℝ) := 2 * γ * (log (j+1) - log 400) - 30 * penalty N j

theorem penalty_step {N i : ℝ} (hi : 0 < i) (hN : 0 < N) :
    slack N (i+1) / (i+1) ≤ penalty N (i+1) - penalty N i := by
  let a := sqrt (i+1)
  let b := sqrt i
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have has : a^2 = i+1 := Real.sq_sqrt (by positivity)
  have hbs : b^2 = i := Real.sq_sqrt hi.le
  have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have h : 1 ≤ 2*(a-b)*a := by nlinarith [sq_nonneg (a-b)]
  have h₁ : 1/a/(i+1) ≤ 2/b-2/a := by
    rw [← has]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h ha.le]
  have h₂ : (a/sqrt N)/(i+1) ≤ (2*a/sqrt N)-(2*b/sqrt N) := by
    rw [← has]
    field_simp
    nlinarith
  unfold slack penalty
  unfold a b at h₁ h₂
  rw [add_div]
  linarith

theorem gain_step {m : ℕ} {N j v γ : ℝ}
    (h : Good N j) (hM : Mode v γ) (hm : (m:ℝ) = 2*j-1) :
    2*γ/j - 30*slack N j/j ≤ (circle m N j v γ).L := by
  let B := invRadius N j
  have hj := h.jp
  have hg := hM.gpos.le
  have hs := h.sp
  have h₁ : 1 - 14 * slack N j ≤ (j*B)^2 := by
    have := h.loss
    change 1 - 7*slack N j ≤ j*B at this
    nlinarith [sq_nonneg (j*B-1)]
  have h₂ : (j*B)^2 ≤ 1 := by
    have hB : 0 < B := h.pinv
    have hle : j * B ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hj).mp h.inv_le
    exact (pow_le_pow_left₀ (by positivity) hle 2).trans (by norm_num)
  have h₃ : 1 ≤ j*slack N j := by
    have hx : 1/slack N j ≤ j := by nlinarith [h.price_sq, h.price]
    exact (div_le_iff₀ hs).mp hx
  change _ ≤ (m : ℝ) * (γ*B^2)
  rw [hm, ← sub_div, div_le_iff₀ hj]
  apply le_of_mul_le_mul_right _ hj
  have h₄ : 1 - 14*slack N j ≤ (j*B)^2 := h₁
  have hp := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*j*γ by positivity)
  have hq := mul_le_mul_of_nonneg_left h₂ hg
  have hr := mul_le_mul_of_nonneg_left hM.g1
    (show 0 ≤ j*slack N j by positivity)
  linarith [hM.g1]

theorem target_step {m : ℕ} {N i v γ : ℝ} (hi : 0 < i)
    (h : Good N (i+1)) (hM : Mode v γ) (hm : (m:ℝ) = 2*(i+1)-1) :
    target N (i+1) γ ≤ target N i γ + (circle m N (i+1) v γ).L := by
  have hlog : log (i+1+1) - log (i+1) ≤ 1/(i+1) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  have h' := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ 2*γ by linarith [hM.gpos.le])
  rw [← mul_div_assoc, mul_one] at h'
  unfold target
  have h'' := penalty_step hi h.np
  have hl := gain_step h hM hm
  rw [mul_div_assoc 30] at hl
  linarith

def reserve (i : ℝ) := 1 - 1/i
def mass (i : ℝ) := exp (24 * reserve i)

theorem mass_step {i : ℝ} (hi : 1 ≤ i) :
    mass i * (1 + 24/(i+1)^2) ≤ mass (i+1) ∧
    mass i * (144 * reserve i) * (1 + 24/(i+1)^2) +
      mass i * (144/(i+1)^2) ≤ mass (i+1) * (144 * reserve (i+1)) := by
  have hip : 0 < i := by linarith
  have hm : 0 < mass i := Real.exp_pos _
  have hs : 1/(i+1)^2 ≤ reserve (i+1) - reserve i := by
    unfold reserve
    field_simp
    linarith
  have h : mass i * (1 + 24/(i+1)^2) ≤ mass (i+1) := by
    calc
      _ ≤ mass i * exp (24*(reserve (i+1)-reserve i)) := by
        apply mul_le_mul_of_nonneg_left _ hm.le
        apply le_trans _ (Real.add_one_le_exp _)
        rw [show 24/(i+1)^2 = 24 * (1/(i+1)^2) by ring]
        linarith
      _ = _ := by
        rw [mass, mass, ← Real.exp_add]
        congr 1
        ring
  have hle : mass i ≤ mass (i+1) :=
    (le_mul_of_one_le_right hm.le (le_add_of_nonneg_right (by positivity))).trans h
  have h0 : 0 ≤ reserve i := sub_nonneg.mpr (div_le_self (by norm_num) hi)
  refine ⟨h, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ 144 * reserve i by positivity)
  have h₂ := mul_le_mul hle hs (by positivity) (hm.le.trans hle)
  rw [show 144/(i+1)^2 = 144 * (1/(i+1)^2) by ring]
  linarith

def tower (N v γ : ℝ) : ℕ → Packet
  | 0 => ⟨1,0,0⟩
  | i+1 =>
    if i < 399 then ⟨1,0,0⟩
    else (tower N v γ i).join (circle (2*i+1) N (i+1) v γ)


structure Controlled (n : ℕ) (γ : ℝ) (i : ℕ) (p : Packet) : Prop where
  low : target (sqrt n) i γ ≤ p.L
  pos : 0 ≤ p.L
  one : constantCoeff p.H = 1
  cost : Budget (wt n) (i^2) p.H (mass i)
  error : Budget (wt n) (i^2) p.err (mass i * (144 * reserve i))

theorem tower_control {n i : ℕ} {v γ : ℝ} (hM : Mode v γ)
    (hi : 399 ≤ i) (hN : 400*(i:ℝ) ≤ sqrt n) :
    Controlled n γ i (tower (sqrt n) v γ i) := by
  induction i, hi using Nat.le_induction with
  | base =>
    have he : tower (sqrt n) v γ 399 = ⟨1,0,0⟩ := by
      rw [tower, ite_eq_left (by decide)]
    rw [he]
    have hr : 0 ≤ reserve 399 := by norm_num [reserve]
    have hm : 1 ≤ mass 399 := Real.one_le_exp_iff.mpr (by positivity)
    have hp : 0 ≤ penalty (sqrt n) 399 := by
      have hsq : 1 ≤ sqrt 399 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
      unfold penalty
      exact add_nonneg (sub_nonneg.mpr (div_le_self (by norm_num) hsq)) (by positivity)
    constructor
    · norm_num [target]
      linarith
    · exact le_rfl
    · simp
    · have h : Budget (wt n) (399^2) 1 1 := by
        simpa [term_zero] using Budget.atom (w := wt n) 0 0 1 (Nat.zero_le 159201)
      norm_num only [Nat.cast_ofNat]
      exact h.mono hm
    · have h : Budget (wt n) (399^2) 0 0 := by
        simpa [term_zero] using Budget.atom (w := wt n) 0 0 0 (Nat.zero_le 159201)
      simp only [Packet.err, Complex.ofReal_zero, map_zero, zero_mul, sub_zero, Nat.cast_ofNat]
      exact h.mono (mul_nonneg (by linarith) (by positivity))
  | succ i hi ih =>
    rw [Nat.cast_succ] at hN
    have hi' : (399:ℝ) ≤ i := by exact_mod_cast hi
    have h := ih (by linarith)
    rw [tower, ite_eq_right (by omega)]
    let p := tower (sqrt n) v γ i
    let q := circle (2*i+1) (sqrt n) (i+1) v γ
    have hg : Good (sqrt n) (i+1) := ⟨by linarith, hN⟩
    have hm : ((2*i+1:ℕ):ℝ) = 2*((i:ℝ)+1)-1 := by push_cast; ring
    have hm₁ : (i:ℝ)+1 ≤ ((2*i+1:ℕ):ℝ) := by linarith
    have hm₂ : ((2*i+1:ℕ):ℝ) ≤ 2*((i:ℝ)+1) := by linarith
    have hq := circle_budget hg hM hm₁ hm₂
    have hh := mass_step (show (1:ℝ) ≤ i by linarith)
    have hw : ∀ a ≤ i^2, ∀ b ≤ 2*i+1, wt n (a+b) ≤
        wt n a * geo (rad (sqrt n) (i+1)) b := by
      intro a ha b hb
      rw [← Nat.cast_succ]
      apply wt_growth
      · rw [Nat.cast_succ]; exact hg.lt
      · nlinarith
    have he : i^2 + (2*i+1) = (i+1)^2 := by ring
    constructor
    · rw [Nat.cast_succ]
      exact (target_step (by linarith) hg hM hm).trans (add_le_add_left h.low _)
    · exact add_nonneg h.pos (gain_bounds hg hM hm₂).1
    · rw [Packet.join, map_mul, h.one, circle_const, mul_one]
    · have hb := h.cost.mul hq.1 (wt_nn n) (geo_nn hg.rp.le) hw
      rw [he] at hb
      rw [Nat.cast_succ]
      exact hb.mono hh.1
    · have hb := (h.error.mul hq.1 (wt_nn n) (geo_nn hg.rp.le) hw).add
        (h.cost.mul hq.2 (wt_nn n) (geo_nn hg.rp.le) hw)
      rw [he] at hb
      rw [Nat.cast_succ, Packet.err_join]
      exact hb.mono hh.2


/-- The projective Fock norm squared, given directly by monomial weights.
All products we use have degree at most n. -/
def box (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter (fun ab => ab.1 + ab.2 ≤ n)

def weight (n : ℕ) (ab : ℕ × ℕ) : ℝ :=
  sqrt ((n:ℝ)^(ab.1+ab.2) * ab.1.factorial * ab.2.factorial *
    (n-(ab.1+ab.2)).factorial / n.factorial)

def entry (n : ℕ) (p : P) (ab : ℕ × ℕ) : ℝ :=
  ‖p.coeff (index ab.1 ab.2)‖ * weight n ab

def energy (n : ℕ) (p : P) := ∑ ab ∈ box n, entry n p ab ^ 2

theorem entry_nn (n : ℕ) (p : P) (ab : ℕ × ℕ) : 0 ≤ entry n p ab :=
  mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem index_inj (a b c d : ℕ) (h : index a b = index c d) : a = c ∧ b = d := by
  constructor
  · simpa [index, Finsupp.single_apply] using DFunLike.congr_fun h (0 : Fin 2)
  · simpa [index, Finsupp.single_apply] using DFunLike.congr_fun h (1 : Fin 2)

theorem weight_le (n a b : ℕ) : weight n (a,b) ≤ wt n (a+b) := by
  have hc : 0 < (a+b).choose a := Nat.choose_pos (by omega)
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at he
  have h : (a.factorial:ℝ) * b.factorial ≤ (a+b).factorial := by
    exact_mod_cast (show a.factorial * b.factorial ≤ (a+b).factorial by
      exact (le_mul_of_one_le_left (Nat.zero_le _) hc).trans_eq
        (by rwa [← mul_assoc]))
  unfold weight wt
  dsimp only
  rw [mul_assoc ((n:ℝ)^(a+b)) (a.factorial:ℝ)]
  gcongr

theorem budget_sum {n d : ℕ} {p : P} {x : ℝ} (h : Budget (wt n) d p x)
    (s : Finset (ℕ × ℕ)) : (∑ ab ∈ s, entry n p ab) ≤ x := by
  induction h with
  | mono _ le ih => exact ih.trans le
  | add h k ih ik =>
    refine (sum_le_sum ?_).trans ((sum_add_distrib ..).le.trans (add_le_add ih ik))
    intro ab _
    simp only [entry, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)
  | atom a b z hab =>
    have hzero (x : ℕ × ℕ) (hx : x ≠ (a,b)) : entry n (term a b z) x = 0 := by
      have hne : index a b ≠ index x.1 x.2 := by
        intro he
        obtain ⟨h₁,h₂⟩ := index_inj _ _ _ _ he
        exact hx (Prod.ext h₁.symm h₂.symm)
      simp [entry, term, coeff_monomial, hne]
    by_cases hm : (a,b) ∈ s
    · rw [sum_eq_single (a,b) (fun x _ hx => hzero x hx) (by exact fun h => (h hm).elim)]
      simp only [entry, term, coeff_monomial, ite_true]
      exact mul_le_mul_of_nonneg_left (weight_le n a b) (norm_nonneg _)
    · rw [sum_eq_zero (fun x hx => hzero x (by rintro rfl; contradiction))]
      exact mul_nonneg (norm_nonneg _) (wt_nn n _)

theorem energy_ge_one {p : P} (n : ℕ) (h : constantCoeff p = 1) : 1 ≤ energy n p := by
  have hm : (0,0) ∈ box n := by simp [box]
  have h0 : entry n p (0,0) = 1 := by
    have ha : (n.factorial:ℝ) ≠ 0 := by positivity
    rw [constantCoeff_eq] at h
    simp [entry,index,h,weight,ha]
  have hs := single_le_sum (f := fun ab => entry n p ab ^ 2)
    (fun _ _ => sq_nonneg _) hm
  rw [h0, one_pow] at hs
  exact hs

theorem pointwise (n : ℕ) (p : Packet) (ab : ℕ × ℕ) (hL : 0 ≤ p.L) :
    p.L * entry n p.H ab ≤ entry n p.T ab + entry n p.err ab := by
  unfold entry
  rw [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Packet.err, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
  have h := norm_add_le (p.T.coeff (index ab.1 ab.2))
    (-(p.T.coeff (index ab.1 ab.2) - (p.L:ℂ) * p.H.coeff (index ab.1 ab.2)))
  rw [← sub_eq_add_neg, sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hL, norm_neg] at h
  exact h

theorem energy_bound {n : ℕ} {p : Packet} {x : ℝ}
    (hL : 0 ≤ p.L) (h : constantCoeff p.H = 1)
    (he : (∑ ab ∈ box n, entry n p.err ab) ≤ x) :
    (p.L - 2*x) * p.L * energy n p.H ≤ energy n p.T := by
  let D := energy n p.H
  have hd : 1 ≤ D := energy_ge_one n h
  have hd0 : 0 ≤ D := by linarith
  have hs : ∀ ab ∈ box n, p.L^2 * entry n p.H ab ^ 2 ≤
      entry n p.T ab ^ 2 + 2*p.L*D * entry n p.err ab := by
    intro ab hab
    have hh : entry n p.H ab ^ 2 ≤ D :=
      single_le_sum (f := fun a => entry n p.H a ^ 2) (fun _ _ => sq_nonneg _) hab
    have hb : entry n p.H ab ≤ D := by nlinarith
    have hf := mul_le_mul_of_nonneg_left (pointwise n p ab hL)
      (mul_nonneg hL (entry_nn n p.H ab))
    have hg := mul_le_mul_of_nonneg_right hb (mul_nonneg hL (entry_nn n p.err ab))
    linarith [sq_nonneg (entry n p.T ab - p.L * entry n p.H ab)]
  have hs' := sum_le_sum hs
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hs'
  change p.L^2 * D ≤ energy n p.T + 2*p.L*D * _ at hs'
  have hu := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*p.L*D by positivity)
  change _ * _ * D ≤ _
  linarith


def cutoff (n : ℕ) := ⌊sqrt n / 400⌋₊

def frame (n : ℕ) (v γ : ℝ) : Packet := tower (sqrt n) v γ (cutoff n)

theorem cutoff_bounds {n : ℕ} (hn : 160000^2 ≤ n) :
    400 ≤ cutoff n ∧ 400 * (cutoff n : ℝ) ≤ sqrt n ∧ 2 * (cutoff n)^2 < n := by
  have hn' : (160000:ℝ)^2 ≤ n := by exact_mod_cast hn
  have hs : (160000:ℝ) ≤ sqrt n :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr hn'
  have hu : (cutoff n:ℝ) ≤ sqrt n / 400 := Nat.floor_le (by positivity)
  have hl : 400 ≤ cutoff n := Nat.le_floor (by norm_num; linarith)
  refine ⟨hl, by linarith, ?_⟩
  have hl' : (400:ℝ) ≤ cutoff n := by exact_mod_cast hl
  have hx : (2:ℝ) * (cutoff n : ℝ)^2 < n := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity),
      pow_le_pow_left₀ (by positivity) hu 2]
  exact_mod_cast hx

theorem target_log {n : ℕ} {v γ : ℝ} (hn : 160000^2 ≤ n) (hM : Mode v γ) :
    γ*log n - (4*log 400 + 120) ≤ target (sqrt n) (cutoff n) γ := by
  obtain ⟨hl, hu, _⟩ := cutoff_bounds hn
  have hl' : (400:ℝ) ≤ cutoff n := by exact_mod_cast hl
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : sqrt n / 400 < cutoff n + (1:ℝ) := Nat.lt_floor_add_one _
  have hx := Real.log_le_log (by positivity) hk.le
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hn'.le] at hx
  have hlog := mul_le_mul_of_nonneg_left hx hM.gpos.le
  have hlog' := mul_le_mul_of_nonneg_right hM.g1
    (show 0 ≤ log 400 by exact Real.log_nonneg (by norm_num))
  have hs : sqrt (cutoff n) ≤ sqrt (sqrt n) := Real.sqrt_le_sqrt (by linarith)
  have hp : penalty (sqrt n) (cutoff n) ≤ 4 := by
    have hu' : 2 * sqrt (cutoff n) / sqrt (sqrt n) ≤ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold penalty
    linarith [show 0 ≤ 2 / sqrt (cutoff n) by positivity]
  unfold target
  linarith

/-- Uniform weighted l¹ cancellation, at logarithmic gain. -/
theorem chart_control {n : ℕ} {v γ : ℝ} (hn : 160000^2 ≤ n) (hM : Mode v γ) :
    let p := frame n v γ
    γ * log n - (4 * log 400 + 120) ≤ p.L ∧ 0 < p.L ∧
    constantCoeff p.H = 1 ∧
    (∑ ab ∈ box n, entry n p.err ab) ≤ exp 24 * 144 := by
  obtain ⟨hl,hu,_⟩ := cutoff_bounds hn
  have h := tower_control hM (show 399 ≤ cutoff n by omega) hu
  refine ⟨(target_log hn hM).trans h.low, ?_, h.one, ?_⟩
  · have hpos : 0 < γ := hM.gpos
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show cutoff n ≠ 0 by omega)
    rw [hi, Nat.cast_succ] at hu
    rw [hi] at hl
    have h₀ : (399:ℝ) ≤ i := by exact_mod_cast (show 399 ≤ i by omega)
    have hg : Good (sqrt n) (i+1) := ⟨by linarith, hu⟩
    have h' := tower_control (n := n) (i := i) hM (by omega) (by linarith)
    have hb := hg.pinv
    unfold frame
    rw [hi,tower,ite_eq_right (by omega)]
    exact add_pos_of_nonneg_of_pos h'.pos (by dsimp only [circle]; positivity)
  · have hr : 0 ≤ reserve (cutoff n) := sub_nonneg.mpr (div_le_self (by norm_num)
      (by exact_mod_cast (show 1 ≤ cutoff n by omega)))
    have hr' : reserve (cutoff n) ≤ 1 := sub_le_self _ (by positivity)
    apply (budget_sum h.error _).trans
    have hm : mass (cutoff n) ≤ exp 24 :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hm (by linarith) (by positivity) (by positivity)

def remainder := 4 * log 400 + 120 + 2 * (exp 24 * 144)

theorem chart_bound {n : ℕ} {v γ : ℝ} (hn : 160000^2 ≤ n) (hM : Mode v γ) :
    let p := frame n v γ
    γ * log n - remainder ≤ energy n p.T / (p.L * energy n p.H) := by
  let p := frame n v γ
  obtain ⟨hl,hpos,h1,he⟩ := chart_control hn hM
  have hd : 0 < p.L * energy n p.H :=
    mul_pos hpos (lt_of_lt_of_le zero_lt_one (energy_ge_one _ h1))
  apply (le_div_iff₀ hd).mpr
  have hb := energy_bound (p := p) hpos.le h1 he
  rw [mul_assoc (p.L - _) p.L] at hb
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hd.le) hb
  unfold remainder p
  linarith

/-- Real equatorial lift and complex chart, respectively. -/
theorem two_charts {n : ℕ} (hn : 160000^2 ≤ n) :
    let r := frame n 1 (1/2)
    let c := frame n 0 1
    (1/2) * log n - remainder ≤ energy n r.T / (r.L * energy n r.H) ∧
    log n - remainder ≤ energy n c.T / (c.L * energy n c.H) := by
  constructor
  · exact chart_bound hn (show Mode 1 (1/2) from ⟨by norm_num, by norm_num,
      by norm_num, by norm_num⟩)
  · simpa only [one_mul] using chart_bound hn
      (show Mode 0 1 from ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)

end BapatSunder
