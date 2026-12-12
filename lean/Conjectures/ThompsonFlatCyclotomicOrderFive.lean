import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
A residue certificate for non-flat quinary cyclotomic polynomials.
The main theorem `quinary` only involves natural-number products and
remainders in its sufficient condition. No size separation is required. The last section proves unbounded
height with the first two primes fixed at 3 and 5.
-/

noncomputable section

open Polynomial Finset

namespace Quinary

/-- Lists of exponents for the nonempty even and the odd subsets
respectively: each exponent is the product of primes *outside* its subset. -/
structure Factors where
  ev : List ℕ
  od : List ℕ

def Factors.step (f : Factors) (m t : ℕ) : Factors :=
  ⟨f.ev.map (· * t) ++ f.od, m :: (f.ev ++ f.od.map (· * t))⟩

def two (p q : ℕ) : Factors := ⟨[1], [p, q]⟩

def four (p q r s : ℕ) : Factors :=
  ((two p q).step (p*q) r).step (p*q*r) s

private def binomials (l : List ℕ) : ℂ[X] :=
  (l.map fun k => (X : ℂ[X]) ^ k - 1).prod

private lemma expand_binomials (l : List ℕ) (t : ℕ) :
    expand ℂ t (binomials l) = binomials (l.map (· * t)) := by
  induction l with
  | nil => simp [binomials]
  | cons k l ih =>
    simp only [binomials, List.map_cons, List.prod_cons, map_mul, map_sub,
      map_pow, map_one, expand_X, ← pow_mul, mul_comm t k] at ih ⊢
    rw [ih]

private def Formula (m : ℕ) (f : Factors) : Prop :=
  cyclotomic m ℂ * binomials f.od = (X ^ m - 1) * binomials f.ev

private lemma extend {m t : ℕ} {f : Factors} (hm : Formula m f)
    (ht : t.Prime) (hd : ¬t ∣ m) : Formula (m*t) (f.step m t) := by
  have he := congrArg (expand ℂ t) (show cyclotomic m ℂ * binomials f.od =
    (X ^ m - 1) * binomials f.ev from hm)
  simp only [map_mul, map_sub, map_pow, map_one, expand_X, ← pow_mul,
    mul_comm t m, cyclotomic_expand_eq_cyclotomic_mul ht hd] at he
  unfold Formula
  simp only [Factors.step]
  have hb (l k : List ℕ) : binomials (l ++ k) = binomials l * binomials k := by
    simp [binomials]
  have hc (l : List ℕ) : binomials (m :: l) = (X ^ m - 1) * binomials l := by
    simp [binomials]
  rw [hc, hb, hb, ← expand_binomials, ← expand_binomials]
  unfold Formula at hm
  rw [← mul_assoc (X ^ (m*t) - 1 : ℂ[X]), ← he, ← mul_assoc (X ^ m - 1 : ℂ[X]), ← hm]
  ac_rfl

private lemma formula_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) : Formula (p*q) (two p q) := by
  have h1 : Formula 1 ⟨[], []⟩ := by simp [Formula, binomials]
  have h2 := extend h1 hp (by simpa using hp.ne_one)
  simp only [one_mul] at h2
  have h3 := extend h2 hq (by rw [Nat.prime_dvd_prime_iff_eq hq hp]; omega)
  simpa [Factors.step, two] using h3

private lemma formula_four {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    Formula (p*q*r*s) (four p q r s) := by
  unfold four
  refine extend ?_ hs ?_
  · apply extend (formula_two hp hq hpq) hr
    rw [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr hp, Nat.prime_dvd_prime_iff_eq hr hq]
    omega
  · simp only [hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs hp, Nat.prime_dvd_prime_iff_eq hs hq,
      Nat.prime_dvd_prime_iff_eq hs hr]
    omega

/-- Cancel the vanishing factor before evaluating at a root of unity. -/
private lemma transfer {m t : ℕ} {f : Factors} (hm : 0 < m) (hf : Formula m f)
    (ht : t.Prime) (hd : ¬t ∣ m) (z : ℂ) (hz : z^m = 1) :
    (cyclotomic (m*t) ℂ).eval z * (binomials f.od).eval (z^t) * (binomials f.ev).eval z =
      t * (binomials f.ev).eval (z^t) * (binomials f.od).eval z := by
  unfold Formula at hf
  have he := congrArg (expand ℂ t) hf
  simp only [map_mul, map_sub, map_pow, map_one, expand_X,
    cyclotomic_expand_eq_cyclotomic_mul ht hd] at he
  let G := ∑ i ∈ range t, ((X : ℂ[X]) ^ m)^i
  have hg : (X^t)^m - 1 = (X^m - 1) * G := by
    rw [show (X^t : ℂ[X])^m = (X^m)^t by rw [← pow_mul, mul_comm, pow_mul],
      mul_geom_sum]
  have hpoly : cyclotomic (m*t) ℂ * expand ℂ t (binomials f.od) * binomials f.ev =
      G * expand ℂ t (binomials f.ev) * binomials f.od := by
    apply mul_left_cancel₀ (show (X ^ m - 1 : ℂ[X]) ≠ 0 by
      intro hx
      have hh := congrArg (eval (0 : ℂ)) hx
      simp [zero_pow hm.ne'] at hh)
    rw [hg] at he
    calc
      _ = cyclotomic (m*t) ℂ * expand ℂ t (binomials f.od) *
          ((X^m - 1) * binomials f.ev) := by ac_rfl
      _ = cyclotomic (m*t) ℂ * cyclotomic m ℂ * expand ℂ t (binomials f.od) *
          binomials f.od := by rw [← hf]; ac_rfl
      _ = _ := by rw [he]; ac_rfl
  have heg : eval z G = t := by
    simp [G, eval_finsetSum, hz]
  simpa only [eval_mul, expand_eval, heg] using congrArg (eval z) hpoly

private lemma coeff_bound {n H : ℕ} (hn : 1 < n) {z : ℂ} (hz : ‖z‖ = 1)
    (hH : ∀ i, ((cyclotomic n ℤ).coeff i).natAbs ≤ H) :
    ‖(cyclotomic n ℂ).eval z‖ ≤ (n : ℝ) * H := by
  rw [eval_eq_sum_range' (p := cyclotomic n ℂ) (n := n) (by rw [natDegree_cyclotomic]; exact Nat.totient_lt _ hn)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, (H : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_pow, hz, one_pow, mul_one, ← map_cyclotomic_int, coeff_map]
      change ‖(((cyclotomic n ℤ).coeff i : ℤ) : ℂ)‖ ≤ _
      rw [Complex.norm_intCast]
      exact_mod_cast (show |(cyclotomic n ℤ).coeff i| ≤ (H : ℤ) by
        rw [← Int.natCast_natAbs]; exact_mod_cast hH i)
    _ = _ := by simp

/-- Least absolute residue; it takes values in [0, m/2]. -/
def dist (m n : ℕ) := min (n % m) (m - n % m)

private def w (m : ℕ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / m : ℝ) : ℂ))

private lemma w_norm (m : ℕ) : ‖w m‖ = 1 := by
  unfold w
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma w_pow (m k : ℕ) :
    w m ^ k = Complex.exp (Complex.I * ((2 * Real.pi * k / m : ℝ) : ℂ)) := by
  unfold w
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma w_order {m : ℕ} (hm : 0 < m) : w m ^ m = 1 := by
  rw [w_pow, mul_div_cancel_right₀ _ (by positivity), mul_comm]
  push_cast
  exact Complex.exp_two_pi_mul_I

private lemma w_reduce {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ‖w m ^ k - 1‖ = ‖w m ^ dist m k - 1‖ := by
  have he : w m ^ k = w m ^ (k % m) := by
    conv_lhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, w_order hm]
    simp
  rw [he]
  unfold dist
  rcases min_choice (k % m) (m - k % m) with h | h <;> rw [h]
  have hmk := Nat.mod_lt k hm
  have hpow : w m ^ (k % m) * w m ^ (m - k % m) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hmk.le, w_order hm]
  calc
    _ = ‖w m ^ (k % m) * (w m ^ (m - k % m) - 1)‖ := by
      rw [mul_sub, hpow, mul_one, norm_sub_rev]
    _ = _ := by rw [norm_mul, norm_pow, w_norm, one_pow, one_mul]

private lemma w_bounds {m : ℕ} (hm : 0 < m) (k : ℕ) :
    4 * (dist m k : ℝ) ≤ (m : ℝ) * ‖w m ^ k - 1‖ ∧
    (m : ℝ) * ‖w m ^ k - 1‖ ≤ 8 * (dist m k : ℝ) := by
  have hd : 2 * dist m k ≤ m := by
    have := Nat.mod_lt k hm
    unfold dist
    omega
  have hd' : 2 * (dist m k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hd
  let x := Real.pi * dist m k / m
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm' (by norm_num)]
    nlinarith [Real.pi_pos]
  have hx'' : x * (m : ℝ) = Real.pi * dist m k := div_mul_cancel₀ _ hm'.ne'
  rw [w_reduce hm, w_pow, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * dist m k / m / 2 = x by unfold x; ring,
    Real.norm_eq_abs, abs_of_nonneg (by
      have := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
      positivity)]
  constructor
  · have hl := Real.mul_le_sin hx hx'
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hl
    apply le_of_mul_le_mul_left _ Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_right hl hm'.le]
  · have hu := mul_le_mul_of_nonneg_right (Real.sin_le hx) hm'.le
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg (α := ℝ) (dist m k))]

/-- Product of least absolute residues at a list of exponents. -/
def mass (m b : ℕ) (l : List ℕ) := (l.map fun k => dist m (b*k)).prod

private lemma product_bounds {m : ℕ} (hm : 0 < m) (b : ℕ) (l : List ℕ) :
    (4 : ℝ)^l.length * mass m b l ≤
      (m : ℝ)^l.length * ‖eval (w m ^ b) (binomials l)‖ ∧
    (m : ℝ)^l.length * ‖eval (w m ^ b) (binomials l)‖ ≤
      (8 : ℝ)^l.length * mass m b l := by
  induction l with
  | nil => simp [mass, binomials]
  | cons k l ih =>
    have hk := w_bounds hm (b*k)
    rw [show binomials (k :: l) = (X ^ k - 1) * binomials l by simp [binomials],
      show mass m b (k :: l) = dist m (b*k) * mass m b l by simp [mass],
      eval_mul, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, norm_mul,
      List.length_cons, Nat.cast_mul]
    simp only [pow_succ]
    constructor
    · convert mul_le_mul hk.1 ih.1 (by positivity) (by positivity) using 1 <;> ring
    · convert mul_le_mul hk.2 ih.2 (by positivity) (by positivity) using 1 <;> ring

/-- Sufficient condition in integers, depending on the last prime only modulo m. -/
def Test (m t H b : ℕ) (f : Factors) : Prop :=
  2 ^ (f.ev.length + f.od.length) * m * H * mass m (b*t) f.od * mass m b f.ev <
    mass m (b*t) f.ev * mass m b f.od

private lemma certificate {m t H b : ℕ} {f : Factors}
    (hm : 0 < m) (hf : Formula m f) (ht : t.Prime) (hd : ¬t ∣ m)
    (test : Test m t H b f) :
    ∃ i, H < ((cyclotomic (m*t) ℤ).coeff i).natAbs := by
  by_contra! hH
  have hn : 1 < m*t := lt_of_lt_of_le ht.one_lt (Nat.le_mul_of_pos_left _ hm)
  have hc := coeff_bound hn (z := w m ^ b) (by rw [norm_pow, w_norm, one_pow]) hH
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht.pos
  have he := congrArg (fun z : ℂ => ‖z‖) (transfer hm hf ht hd (w m ^ b)
    (by rw [← pow_mul, mul_comm, pow_mul, w_order hm, one_pow]))
  simp only [norm_mul, Complex.norm_natCast, ← pow_mul] at he
  let L := f.ev.length + f.od.length
  have hl := mul_le_mul (product_bounds hm (b*t) f.ev).1 (product_bounds hm b f.od).1
    (by positivity) (by positivity)
  have hu := mul_le_mul (product_bounds hm (b*t) f.od).2 (product_bounds hm b f.ev).2
    (by positivity) (by positivity)
  unfold Test at test
  have htst : (2 : ℝ)^L * m * H * mass m (b*t) f.od * mass m b f.ev <
      (mass m (b*t) f.ev : ℝ) * mass m b f.od := by
    exact_mod_cast test
  have bad := mul_lt_mul_of_pos_left htst (show 0 < (4 : ℝ)^L * t by positivity)
  apply (not_le_of_gt bad)
  calc
    _ ≤ (m : ℝ)^L * (t * ‖eval (w m ^ (b*t)) (binomials f.ev)‖ *
        ‖eval (w m ^ b) (binomials f.od)‖) := by
      unfold L
      simp only [pow_add]
      convert mul_le_mul_of_nonneg_left hl ht'.le using 1 <;> ring
    _ = (m : ℝ)^L * (‖eval (w m ^ b) (cyclotomic (m*t) ℂ)‖ *
        ‖eval (w m ^ (b*t)) (binomials f.od)‖ * ‖eval (w m ^ b) (binomials f.ev)‖) := by
      rw [← he]
    _ ≤ (m : ℝ) * t * H * ((8 : ℝ)^L * mass m (b*t) f.od * mass m b f.ev) := by
      rw [Nat.cast_mul] at hc
      unfold L
      rw [pow_add, pow_add]
      convert mul_le_mul hc hu (by positivity) (by positivity) using 1 <;> ring
    _ = _ := by rw [show (8 : ℝ) = 4*2 by norm_num, mul_pow]; ring

/-- The two-prime test for a ternary cyclotomic polynomial. -/
theorem ternary {p q r H b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (_hodd : 2 < p) (hpq : p < q) (hqr : q < r)
    (test : Test (p*q) r H b (two p q)) :
    ∃ i, H < ((cyclotomic (p*q*r) ℤ).coeff i).natAbs := by
  apply certificate (Nat.mul_pos hp.pos hq.pos) (formula_two hp hq hpq) hr _ test
  rw [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr hp, Nat.prime_dvd_prime_iff_eq hr hq]
  omega

/-- An arithmetic non-flatness region for Elder's Conjecture 8.
Use H = 1 to get a coefficient of absolute value at least two. -/
theorem quinary {p q r s t H b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (_hodd : 2 < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (test : Test (p*q*r*s) t H b (four p q r s)) :
    ∃ i, H < ((cyclotomic (p*q*r*s*t) ℤ).coeff i).natAbs := by
  apply certificate (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hs.pos)
    (formula_four hp hq hr hs hpq hqr hrs) ht _ test
  simp only [ht.dvd_mul, Nat.prime_dvd_prime_iff_eq ht hp, Nat.prime_dvd_prime_iff_eq ht hq,
    Nat.prime_dvd_prime_iff_eq ht hr, Nat.prime_dvd_prime_iff_eq ht hs]
  omega

private lemma mass_modEq {m a b : ℕ} (h : Nat.ModEq m a b) (l : List ℕ) :
    mass m a l = mass m b l := by
  have he (k : ℕ) : dist m (a*k) = dist m (b*k) := by
    have hh : a*k % m = b*k % m := h.mul_right k
    unfold dist
    rw [hh]
  unfold mass
  simp only [he]

/-- The test at any representative suffices for every prime in that class. -/
theorem quinary_of_modEq {p q r s t a H b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hodd : 2 < p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (he : Nat.ModEq (p*q*r*s) t a)
    (test : Test (p*q*r*s) a H b (four p q r s)) :
    ∃ i, H < ((cyclotomic (p*q*r*s*t) ℤ).coeff i).natAbs := by
  refine quinary (b := b) hp hq hr hs ht hodd hpq hqr hrs hst ?_
  unfold Test
  simp only [mass_modEq (he.mul_left b)]
  exact test

/-- Every passing unit class gives arbitrarily large prime extensions. -/
theorem progression {p q r s a H b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hodd : 2 < p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : Nat.Coprime a (p*q*r*s))
    (test : Test (p*q*r*s) a H b (four p q r s)) (N : ℕ) :
    ∃ t > N, t.Prime ∧ s < t ∧ Nat.ModEq (p*q*r*s) t a ∧
      ∃ i, H < ((cyclotomic (p*q*r*s*t) ℤ).coeff i).natAbs := by
  have hm := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hs.pos
  obtain ⟨t, hlt, ht, he⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N s) hm.ne' ha
  have hst := lt_of_le_of_lt (le_max_right _ _) hlt
  refine ⟨t, lt_of_le_of_lt (le_max_left _ _) hlt, ht, hst, he,
    quinary_of_modEq hp hq hr hs ht hodd hpq hqr hrs hst he test⟩

private lemma example_test :
    Test (131*139*191*257) 636512754 1 65 (four 131 139 191 257) := by
  unfold Test
  decide

/-- All sufficiently large primes in the displayed progression work. -/
theorem example_class {t : ℕ} (ht : t.Prime) (hst : 257 < t)
    (he : Nat.ModEq 893825183 t 636512754) :
    ∃ i, 1 < ((cyclotomic (131*139*191*257*t) ℤ).coeff i).natAbs := by
  exact quinary_of_modEq (p := 131) (q := 139) (r := 191) (s := 257)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
    (by decide) (by decide) (by decide) (by decide) hst he example_test

/-- A concrete infinite family, not in the nested ±1 classes. -/
theorem example_family (N : ℕ) :
    ∃ t > N, t.Prime ∧ 257 < t ∧ Nat.ModEq 893825183 t 636512754 ∧
      ∃ i, 1 < ((cyclotomic (131*139*191*257*t) ℤ).coeff i).natAbs := by
  exact progression (p := 131) (q := 139) (r := 191) (s := 257)
    (a := 636512754) (H := 1) (b := 65)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide) example_test N

/-! A family with the two smallest primes fixed and height growing at least
linearly in the third. We use unscaled distances temporarily. -/

private def oddProd (r s x : ℕ) :=
  dist 3 x * dist 5 x * dist r x * dist s x *
  dist (15*r) x * dist (15*s) x * dist (3*r*s) x * dist (5*r*s) x

private def evenProd (r s x : ℕ) :=
  dist 15 x * dist (3*r) x * dist (5*r) x * dist (3*s) x * dist (5*s) x *
  dist (r*s) x * dist (15*r*s) x

private lemma scale {m : ℕ} (d k x : ℕ) (h : d*k = m) :
    dist m (x*k) = dist d x * k := by
  subst m
  unfold dist
  rw [Nat.mul_mod_mul_right, ← Nat.sub_mul]
  rcases le_total (x % d) (d - x % d) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right k h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right k h)]

private lemma odd_scale (r s x : ℕ) :
    mass (3*5*r*s) x (four 3 5 r s).od = oddProd r s x * (15*r*s)^4 := by
  simp only [mass, four, Factors.step, two, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.prod_cons, List.prod_nil]
  rw [scale (m := 3*5*r*s) s (3*5*r) x (by ring), scale (m := 3*5*r*s) (15*s) (1*r) x (by ring),
    scale (m := 3*5*r*s) (5*r*s) 3 x (by ring), scale (m := 3*5*r*s) (3*r*s) 5 x (by ring),
    scale (m := 3*5*r*s) r (3*5*s) x (by ring), scale (m := 3*5*r*s) (15*r) (1*s) x (by ring),
    scale (m := 3*5*r*s) 5 (3*r*s) x (by ring), scale (m := 3*5*r*s) 3 (5*r*s) x (by ring)]
  unfold oddProd
  ring

private lemma even_scale (r s x : ℕ) :
    mass (3*5*r*s) x (four 3 5 r s).ev = evenProd r s x * (15*r*s)^3 := by
  simp only [mass, four, Factors.step, two, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.prod_cons, List.prod_nil]
  rw [scale (m := 3*5*r*s) 15 (1*r*s) x (by ring), scale (m := 3*5*r*s) (5*r) (3*s) x (by ring),
    scale (m := 3*5*r*s) (3*r) (5*s) x (by ring), scale (m := 3*5*r*s) (r*s) (3*5) x (by ring),
    scale (m := 3*5*r*s) (15*r*s) 1 x (by ring), scale (m := 3*5*r*s) (5*s) (3*r) x (by ring),
    scale (m := 3*5*r*s) (3*s) (5*r) x (by ring)]
  unfold evenProd
  ring

private lemma dist_le (d x : ℕ) : dist d x ≤ d := by unfold dist; omega

private lemma dist_at (d x z k : ℕ) (hx : x = z+d*k) (hz : z < d) :
    dist d x = min z (d-z) := by
  unfold dist
  rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]

private lemma coprime_of_dist {d x : ℕ} (hd : d.Prime) (h : 0 < dist d x) :
    Nat.Coprime x d := by
  apply Nat.Coprime.symm
  rw [hd.coprime_iff_not_dvd]
  intro hx
  simp [dist, Nat.mod_eq_zero_of_dvd hx] at h

private lemma certify_large {r s a b u H : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hu : Nat.ModEq (15*r*s) (b*u) a) (hH : 10^20 * H < r)
    (hao : oddProd r s a ≤ 20250*r^3*s^3) (hae : r^4*s^4 ≤ 256 * evenProd r s a)
    (hbo : r^4*s^4 ≤ 256 * oddProd r s b) (hbe : evenProd r s b ≤ 50625*r^3*s^4) :
    Test (3*5*r*s) u H b (four 3 5 r s) := by
  unfold Test
  rw [mass_modEq hu, mass_modEq hu, odd_scale, odd_scale, even_scale, even_scale]
  change 2^15 * (15*r*s) * H * _ * _ < _
  apply lt_of_mul_lt_mul_left _ (show (0:ℕ) ≤ 256*256 by decide)
  calc
    _ ≤ 256*256 * (2^15 * (15*r*s) * H * (20250*r^3*s^3 * (15*r*s)^4) *
        (50625*r^3*s^4 * (15*r*s)^3)) := by gcongr
    _ = (256*256*2^15*15*20250*50625 * H) * (r^7*s^8*(15*r*s)^7) := by ring
    _ < r * (r^7*s^8*(15*r*s)^7) := by
      exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (Nat.mul_le_mul_right H
        (show 256*256*2^15*15*20250*50625 ≤ 10^20 by decide)) hH) (by positivity)
    _ = r^4*s^4 * (r^4*s^4) * (15*r*s)^7 := by ring
    _ ≤ 256 * evenProd r s a * (256 * oddProd r s b) * (15*r*s)^7 := by gcongr
    _ = _ := by ring

/-- For a = ((r-1)/2)s + 3 the singleton distances at 3,5,r,s are 1,1,2,3. -/
private lemma first_residues {r s k l : ℕ} (hr : r = 30*k+29)
    (hs : s = 15*r*(2*l+1)+2) (pr : r.Prime) (ps : s.Prime) (hrs : r < s) :
    ∃ a : ℕ, Nat.Coprime a (15*r*s) ∧ oddProd r s a ≤ 20250*r^3*s^3 ∧
      r^4*s^4 ≤ 256 * evenProd r s a := by
  let a := (15*k+14)*s+3
  have ha : a = (r+2) + 15*r*((2*l+1)*(15*k+14)) := by
    unfold a; rw [hs, hr]; ring
  have ha' : 2*a + s = r*s + 6 := by unfold a; rw [hr]; ring
  have h3 : dist 3 a = 1 := by rw [ha, mul_assoc 15]; unfold dist; omega
  have h5 : dist 5 a = 1 := by rw [ha, mul_assoc 15]; unfold dist; omega
  have h15 : dist 15 a = 1 := by rw [ha, mul_assoc 15]; unfold dist; omega
  have hr' : dist r a = 2 := by
    rw [dist_at r a 2 (1+15*((2*l+1)*(15*k+14))) (by rw [ha]; ring) (by omega)]
    omega
  have hs' : dist s a = 3 := by
    rw [dist_at s a 3 (15*k+14) (by unfold a; ring) (by omega)]
    omega
  refine ⟨a, ?_, ?_, ?_⟩
  · have hc : Nat.Coprime a 15 := Nat.coprime_mul_iff_right.mpr
      (show Nat.Coprime a 3 ∧ Nat.Coprime a 5 from
        ⟨coprime_of_dist (by decide) (by omega), coprime_of_dist (by decide) (by omega)⟩)
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨hc, coprime_of_dist pr (by omega)⟩, coprime_of_dist ps (by omega)⟩
  · unfold oddProd
    rw [h3, h5, hr', hs']
    calc
      _ ≤ 1*1*2*3*(15*r)*(15*s)*(3*r*s)*(5*r*s) := by
        gcongr <;> apply dist_le
      _ = _ := by ring
  · have h3r : r ≤ dist (3*r) a := by
      rw [dist_at (3*r) a (r+2) (5*((2*l+1)*(15*k+14))) (by rw [ha]; ring) (by omega)]
      omega
    have h5r : r ≤ dist (5*r) a := by
      rw [dist_at (5*r) a (r+2) (3*((2*l+1)*(15*k+14))) (by rw [ha]; ring) (by omega)]
      omega
    have h3s : s ≤ 4 * dist (3*s) a := by
      rw [dist_at (3*s) a (2*s+3) (5*k+4) (by unfold a; ring) (by omega)]
      omega
    have h5s : s ≤ 4 * dist (5*s) a := by
      rw [dist_at (5*s) a (4*s+3) (3*k+2) (by unfold a; ring) (by omega)]
      omega
    have hh : 29*s ≤ r*s := Nat.mul_le_mul_right _ (by omega)
    have h6 : r*s ≤ 4 * dist (r*s) a := by
      rw [dist_at (r*s) a a 0 (by simp) (by omega)]
      omega
    have h7 : r*s ≤ 4 * dist (15*r*s) a := by
      rw [mul_assoc, dist_at (15*(r*s)) a a 0 (by simp) (by omega)]
      omega
    calc
      _ = 1*r*r*s*s*(r*s)*(r*s) := by ring
      _ ≤ 1*dist (3*r) a*dist (5*r) a*(4*dist (3*s) a)*(4*dist (5*s) a)*
          (4*dist (r*s) a)*(4*dist (15*r*s) a) := by gcongr
      _ = _ := by unfold evenProd; rw [h15]; ring

/-- For b = rs + (s+1)/2 the factor at rs saves a factor of order r. -/
private lemma second_residues {r s k l : ℕ} (hr : r = 30*k+29)
    (hs : s = 15*r*(2*l+1)+2) (pr : r.Prime) (ps : s.Prime) (_hrs : r < s) :
    ∃ b : ℕ, Nat.Coprime b (15*r*s) ∧ r^4*s^4 ≤ 256 * oddProd r s b ∧
      evenProd r s b ≤ 50625*r^3*s^4 := by
  let w := 15*r*l+7*r+15*k+16
  let b := r*s+w
  have hw : 2*w = s+1 := by unfold w; rw [hs, hr]; ring
  have hb : b = (15*k+16) + r*(s+15*l+7) := by unfold b w; ring
  have hb' : b = 7 + 15*(r^2*(2*l+1)+r*l+19*k+18) := by unfold b w; rw [hs, hr]; ring
  have h3 : dist 3 b = 1 := by rw [hb']; unfold dist; omega
  have h5 : dist 5 b = 2 := by rw [hb']; unfold dist; omega
  have hr' : r ≤ 4 * dist r b := by rw [dist_at r b _ _ hb (by omega)]; omega
  have hs' : s ≤ 4 * dist s b := by
    rw [dist_at s b w r (by unfold b; ring) (by omega)]
    omega
  have hh : 29*s ≤ r*s := Nat.mul_le_mul_right _ (by omega)
  refine ⟨b, ?_, ?_, ?_⟩
  · have hc : Nat.Coprime b 15 := Nat.coprime_mul_iff_right.mpr
      (show Nat.Coprime b 3 ∧ Nat.Coprime b 5 from
        ⟨coprime_of_dist (by decide) (by omega), coprime_of_dist (by decide) (by omega)⟩)
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨hc, coprime_of_dist pr (by omega)⟩, coprime_of_dist ps (by omega)⟩
  · have h15r : r ≤ 4 * dist (15*r) b := by
      rw [dist_at (15*r) b (9*r+15*k+16) (r*(2*l+1)+l)
        (by unfold b w; rw [hs]; ring) (by omega)]
      omega
    have h15s : s ≤ 4 * dist (15*s) b := by
      rw [dist_at (15*s) b (14*s+w) (2*k+1) (by unfold b; rw [hr]; ring) (by omega)]
      omega
    have hb0 : b = r*s+w := rfl
    have h3rs : r*s ≤ dist (3*r*s) b := by
      rw [mul_assoc, dist_at (3*(r*s)) b b 0 (by simp) (by omega)]
      omega
    have h5rs : r*s ≤ dist (5*r*s) b := by
      rw [mul_assoc, dist_at (5*(r*s)) b b 0 (by simp) (by omega)]
      omega
    calc
      _ = 1*1*r*s*r*s*(r*s)*(r*s) := by ring
      _ ≤ 1*2*(4*dist r b)*(4*dist s b)*(4*dist (15*r) b)*(4*dist (15*s) b)*
          dist (3*r*s) b*dist (5*r*s) b := by gcongr; decide
      _ = _ := by unfold oddProd; rw [h3, h5]; ring
  · have h6 : dist (r*s) b ≤ s := by
      rw [dist_at (r*s) b w 1 (by unfold b; ring) (by omega)]
      omega
    unfold evenProd
    calc
      _ ≤ 15*(3*r)*(5*r)*(3*s)*(5*s)*s*(15*r*s) := by gcongr <;> apply dist_le
      _ = _ := by ring

/-- Solve b*u = a modulo m, retaining coprimality for Dirichlet. -/
private lemma unit_class {a b m : ℕ} (ha : Nat.Coprime a m) (hb : Nat.Coprime b m) :
    ∃ u : ℕ, Nat.Coprime u m ∧ Nat.ModEq m (b*u) a := by
  obtain ⟨c, hc, hc'⟩ := Nat.chineseRemainder hb 0 1
  obtain ⟨v, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hc
  have hv : Nat.Coprime v m :=
    Nat.coprime_of_mul_modEq_one b (by rw [mul_comm]; exact hc')
  refine ⟨v*a, Nat.coprime_mul_iff_left.mpr ⟨hv, ha⟩, ?_⟩
  rw [← mul_assoc]
  simpa using hc'.mul_right a

/-- Keeping the first two primes fixed at 3 and 5, for every sufficiently
large prime r = -1 mod 15 there are arbitrarily large prime pairs s,t
giving a height at least linear in r. -/
theorem linear_family {r H : ℕ} (pr : r.Prime) (hr : Nat.ModEq 30 r 29)
    (hH : 10^20 * H < r) (N : ℕ) :
    ∃ s > N, s.Prime ∧ r < s ∧ Nat.ModEq (15*r) s 2 ∧
      ∀ M : ℕ, ∃ t > M, t.Prime ∧ s < t ∧
        ∃ i, H < ((cyclotomic (3*5*r*s*t) ℤ).coeff i).natAbs := by
  have hr0 : r % 30 = 29 := hr
  have hr' : r = 30*(r/30)+29 := by omega
  have hc : Nat.Coprime 2 (15*r) :=
    Nat.coprime_mul_iff_right.mpr ⟨by decide, Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)⟩
  obtain ⟨s, hs0, ps, he⟩ := Nat.forall_exists_prime_gt_and_modEq (max N r)
    (show 15*r ≠ 0 by omega) hc
  have hrs : r < s := lt_of_le_of_lt (le_max_right _ _) hs0
  have hs2 : s % (15*r) = 2 := Eq.trans (show s % (15*r) = 2 % (15*r) from he)
    (Nat.mod_eq_of_lt (by omega : 2 < 15*r))
  have hs := Nat.mod_add_div s (15*r)
  rw [hs2] at hs
  have hm : (s / (15*r)) % 2 = 1 := by
    have hodd : ¬ 2 ∣ s := by rw [Nat.prime_dvd_prime_iff_eq Nat.prime_two ps]; omega
    by_contra hn
    have hd : 2 ∣ s / (15*r) := Nat.dvd_of_mod_eq_zero (by omega)
    rw [← hs] at hodd
    exact hodd (dvd_add (dvd_refl 2) (dvd_mul_of_dvd_right hd _))
  have hs' : s = 15*r*(2*(s/(15*r)/2)+1)+2 := by
    have hq : 2*(s/(15*r)/2)+1 = s/(15*r) := by omega
    rw [hq, add_comm]
    exact hs.symm
  obtain ⟨a, ha, hao, hae⟩ := first_residues hr' hs' pr ps hrs
  obtain ⟨b, hb, hbo, hbe⟩ := second_residues hr' hs' pr ps hrs
  obtain ⟨u, hu, heq⟩ := unit_class ha hb
  refine ⟨s, lt_of_le_of_lt (le_max_left _ _) hs0, ps, hrs, he, fun M => ?_⟩
  obtain ⟨t, hM, pt, hst, _, hi⟩ := progression (p := 3) (q := 5) (r := r)
    (s := s) (by decide) (by decide) pr ps (by decide) (by decide) (by omega) hrs hu
      (certify_large pr.pos ps.pos heq hH hao hae hbo hbe) M
  exact ⟨t, hM, pt, hst, hi⟩

/-- Unbounded quinary heights with first two primes 3 and 5. -/
theorem unbounded (H : ℕ) :
    ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ 5 < r ∧ r < s ∧ s < t ∧
      ∃ i, H < ((cyclotomic (3*5*r*s*t) ℤ).coeff i).natAbs := by
  obtain ⟨r, hr, pr, he⟩ := Nat.forall_exists_prime_gt_and_modEq (max 5 (10^20 * H))
    (show 30 ≠ 0 by decide) (show Nat.Coprime 29 30 by decide)
  obtain ⟨s, _, ps, hrs, _, h⟩ := linear_family pr he
    (lt_of_le_of_lt (le_max_right _ _) hr) 0
  obtain ⟨t, _, pt, hst, hi⟩ := h 0
  exact ⟨r, s, t, pr, ps, pt, lt_of_le_of_lt (le_max_left _ _) hr, hrs, hst, hi⟩

end Quinary
