import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bell–Skandera: real-rooted integer polynomials as face polynomials

See results/bell-skandera-real-rooted-f-vector/PROOF.md. All coefficients
in `c` are normalized by the binomial coefficients of the degree. We work
after stripping factors 1+t. The final theorem is `bell_skandera`.
`additive_rounding` proves Shing–Xie Theorem 3.1 with the rank-two improvement.
`trace_bound` proves the arithmetic trace estimate using an auxiliary polynomial.

`rank_bridge` proves the all-degree numerical reduction, including all
finite cases. `realizes_of_K` builds the complex by colex segments, and
`product_newton` proves the Newton input by adding one factor at a time.
-/

open Finset
namespace BellSkandera

noncomputable section


private lemma point {x : ℝ} (hx : 0 ≤ x) :
    5^5 * (1-x)^2 * x^4 ≤ ((1+x)^2)^5 := by
  let u := (1-x)^2
  have hu : 0 ≤ u := sq_nonneg _
  have e : ((1+x)^2)^5 = 5^5 * (1-x)^2 * x^4 +
      (u-x)^2 * (u^3 + 22*u^2*x + 203*u*x^2 + 1024*x^3) := by
    dsimp [u]
    ring
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

/-- Use the nonzero integer values at -1 and at the leading term.
The fifth power trick is weighted AM-GM with weights 1/5 and 4/5. -/
theorem two_point {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (ht : 1 ≤ ∏ i, x i) (hm : 1 ≤ (∏ i, (1-x i))^2) :
    (5 : ℝ)^d ≤ (∏ i, (1+x i))^2 := by
  have h : (∏ i, (5:ℝ)^5 * (1-x i)^2 * x i^4) ≤
      ∏ i, ((1+x i)^2)^5 :=
    prod_le_prod₀ (fun i _ => by have := hx i; positivity) (fun i _ => point (hx i))
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow, prod_pow, prod_pow, prod_pow] at h
  have a : ((5:ℝ)^d)^5 ≤ ((∏ i, (1+x i))^2)^5 := by
    rw [← pow_mul (5:ℝ), Nat.mul_comm d, pow_mul]
    refine le_trans ?_ h
    have H : 1 ≤ (∏ i, x i)^4 := one_le_pow₀ ht
    calc
      _ = ((5:ℝ)^5)^d * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  by_contra! hlt
  exact (not_lt.mpr a) (by gcongr)

/-- Tangent at the p-th ratio of a positive log-concave sequence. -/
theorem support {d p : ℕ} (hp : p < d)
    (c : ℕ → ℝ) (hc : ∀ i, i ≤ d → 0 < c i)
    (hN : ∀ i j, i ≤ j → j < d → c (j+1) / c j ≤ c (i+1) / c i)
    {r : ℝ} (hr : r = c (p+1) / c p) (j : ℕ) (hj : j ≤ d) :
    c j * r^p ≤ c p * r^j := by
  have hrp : 0 < r := hr.symm ▸ div_pos (hc (p+1) hp) (hc p hp.le)
  by_cases h : j ≤ p
  · have aux : ∀ k, j ≤ k → k ≤ p → c j * r^k ≤ c k * r^j := by
      intro k hjk
      induction k, hjk using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k _ ih =>
        intro hkp
        have hstep : r * c k ≤ c (k+1) := by
          apply (le_div_iff₀ (hc k (by omega))).mp
          rw [hr]
          exact hN _ _ (by omega) hp
        rw [pow_succ, ← mul_assoc]
        calc
          _ ≤ c k * r^j * r := mul_le_mul_of_nonneg_right (ih (by omega)) hrp.le
          _ = (r * c k) * r^j := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hstep (by positivity)
    exact aux p h le_rfl
  · have aux : ∀ k, p ≤ k → k ≤ d → c k * r^p ≤ c p * r^k := by
      intro k hpk
      induction k, hpk using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k hpk ih =>
        intro hkd
        have hstep : c (k+1) ≤ r * c k := by
          apply (div_le_iff₀ (hc k (by omega))).mp
          rw [hr]
          exact hN _ _ hpk hkd
        calc
          _ ≤ r * c k * r^p := mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = c k * r^p * r := by ring
          _ ≤ c p * r^k * r := mul_le_mul_of_nonneg_right (ih (by omega)) hrp.le
          _ = _ := by rw [pow_succ, mul_assoc]
    exact aux j (by omega) hj

/-- Inequality (2) in squared, denominator-free form. -/
theorem tangent {d p : ℕ} (hp : p < d)
    (c : ℕ → ℝ) (hc : ∀ i, i ≤ d → 0 < c i)
    (hN : ∀ i j, i ≤ j → j < d → c (j+1) / c j ≤ c (i+1) / c i)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (ht : 1 ≤ ∏ i, x i) (hm : 1 ≤ (∏ i, (1-x i))^2)
    (hQ : (∏ i, (1+x i)) = ∑ i ∈ range (d+1), c i * d.choose i)
    {r : ℝ} (hr : r = c (p+1) / c p) :
    (5:ℝ)^d * (r^p)^2 ≤ (c p * (r+1)^d)^2 := by
  have hrp : 0 < r := hr.symm ▸ div_pos (hc (p+1) hp) (hc p hp.le)
  have he : (∏ i, (1+x i)) * r^p ≤ c p * (r+1)^d := by
    rw [hQ, add_pow, sum_mul, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := support hp c hc hN hr i (Nat.le_of_lt_succ (mem_range.mp hi))
    simp only [one_pow, mul_one]
    convert mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℝ) (d.choose i)) using 1 <;> ring
  have hpos : 0 ≤ ∏ i, (1+x i) := prod_nonneg fun i _ => by have := hx i; positivity
  calc
    _ ≤ (∏ i, (1+x i))^2 * (r^p)^2 :=
      mul_le_mul_of_nonneg_right (two_point x hx ht hm) (sq_nonneg _)
    _ = ((∏ i, (1+x i)) * r^p)^2 := by rw [mul_pow]
    _ ≤ _ := by gcongr


/-- Continuous threshold from the additive colex estimate, written as
a ratio of generalized binomial coefficients (equation (4)). -/
def T (l δ r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => T l δ r n * ((l*r+n+1+δ)/(l+n+1))

/-- Use a slightly smaller rational in place of √5 throughout. -/
def H (p l : ℕ) (r : ℝ) : ℝ := r^p * ((559/250)/(r+1))^(p+l)

lemma T_nonneg {l δ r : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ δ) (hr : 0 ≤ r) (p : ℕ) :
    0 ≤ T l δ r p := by
  induction p with
  | zero => simp [T]
  | succ p ih => rw [T]; positivity

lemma T_mono {l δ ε r s : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ δ) (hde : δ ≤ ε)
    (hr : 0 ≤ r) (hrs : r ≤ s) (p : ℕ) : T l δ r p ≤ T l ε s p := by
  induction p with
  | zero => simp [T]
  | succ p ih =>
    simp only [T]
    apply mul_le_mul ih _ (by positivity) ((T_nonneg hl hd hr _).trans ih)
    gcongr

lemma H_nonneg (p l : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ H p l r := by
  unfold H
  positivity

lemma H_succ (p l : ℕ) (r : ℝ) :
    H (p+1) l r = H p l r * (r * (559/250/(r+1))) := by
  simp only [H, show p+1+l = p+l+1 by omega, pow_succ]
  ring

/- A shortcut for the interval arguments in Sections 3–5: a Laurent
polynomial with nonnegative coefficients is already convex in r, since
every *integer* power is convex on r > 0. Maintain convexity after every
integer shift to avoid explicit coefficient arrays. -/
private def Laurent (f : ℝ → ℝ) : Prop :=
  ∀ n : ℤ, ConvexOn ℝ (Set.Ioi 0) fun r => f r * r^n

private lemma unitLaurent : Laurent (fun _ => 1) := by
  intro n
  simpa only [one_mul] using (convexOn_zpow (𝕜 := ℝ) n)

private lemma Laurent.step {f : ℝ → ℝ} (hf : Laurent f) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Laurent (fun r => f r * (a*r+b)) := by
  intro n
  have hc := ((hf (n+1)).smul ha).add ((hf n).smul hb)
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv huv
  have e : ∀ z ∈ Set.Ioi (0 : ℝ),
      a * (f z * z^(n+1)) + b * (f z * z^n) = f z * (a*z+b) * z^n := by
    intro z hz
    rw [zpow_add₀ (ne_of_gt hz), zpow_one]
    ring
  have h := hc.2 hx hy hu hv huv
  simp only [Pi.add_apply, smul_eq_mul] at h ⊢
  have hz : u*x + v*y ∈ Set.Ioi (0 : ℝ) := (convex_Ioi (0:ℝ)) hx hy hu hv huv
  rw [e _ hz, e _ hx, e _ hy] at h
  exact h

private lemma T_laurent {l δ : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ δ) (p : ℕ) :
    Laurent (fun r => T l δ r p) := by
  induction p with
  | zero => simpa [T] using unitLaurent
  | succ p ih =>
    have e : (fun r => T l δ r (p+1)) =
        fun r => T l δ r p * (l/(l+p+1)*r + (p+1+δ)/(l+p+1)) := by
      funext r
      rw [T]
      ring
    rw [e]
    exact ih.step (by positivity) (by positivity)

private lemma Laurent.power {f : ℝ → ℝ} (hf : Laurent f) (n : ℕ) :
    Laurent (fun r => f r * (r+1)^n) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    simpa only [pow_succ, ← mul_assoc, one_mul] using ih.step (a:=1) (b:=1) (by norm_num)
      (by norm_num)

/-- Compare with an affine function times a monomial on an interval. -/
private lemma Laurent.interval {f : ℝ → ℝ} (hf : Laurent f) {a b x u v : ℝ} (n : ℕ)
    (ha : 0 < a) (hl : a ≤ x) (hh : x ≤ b)
    (h₁ : f a ≤ (u*a+v)*a^n) (h₂ : f b ≤ (u*b+v)*b^n) :
    f x ≤ (u*x+v)*x^n := by
  have hx := ha.trans_le hl
  have hb := hx.trans_le hh
  have hs : x ∈ segment ℝ a b := by rw [segment_eq_Icc (hl.trans hh)]; exact ⟨hl,hh⟩
  obtain ⟨s,t,hs,ht,hst,he⟩ := hs
  rw [smul_eq_mul, smul_eq_mul] at he
  have h := (hf (-(n:ℤ))).2 (show a ∈ Set.Ioi (0:ℝ) from ha)
    (show b ∈ Set.Ioi (0:ℝ) from hb) hs ht hst
  simp only [smul_eq_mul, he, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at h
  rw [← div_le_iff₀ (show 0 < x^n by positivity)]
  calc
    _ ≤ _ := h
    _ ≤ s*(u*a+v) + t*(u*b+v) :=
      add_le_add (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr h₁) hs)
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr h₂) ht)
    _ = _ := by linear_combination u*he + v*hst

private lemma vs_H_iff (p l : ℕ) {r f : ℝ} (hr : 0 < r) :
    f ≤ H p l r ↔ f*(r+1)^(p+l) ≤ (0*r+(559/250)^(p+l))*r^p := by
  rw [H, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), zero_mul, zero_add,
    mul_comm (r^p)]

private lemma mid {p l : ℕ} {a b r : ℝ} (ha : 0 < a) (hl : a ≤ r) (hh : r ≤ b)
    (h₁ : T l 1 a p ≤ H p l a) (h₂ : T l 1 b p ≤ H p l b) :
    T l 1 r p ≤ H p l r := by
  rw [vs_H_iff p l (ha.trans_le hl)]
  exact ((T_laurent (Nat.cast_nonneg l) zero_le_one p).power (p+l)).interval p ha hl hh
    ((vs_H_iff _ _ ha).mp h₁) ((vs_H_iff _ _ (ha.trans_le (hl.trans hh))).mp h₂)

private lemma vs_trace {p : ℕ} {a b r l δ : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ δ)
    (ha : 0 < a) (h₁ : a ≤ r) (h₂ : r ≤ b)
    (h₃ : T l δ a p ≤ 3/2*a^(p-1)) (h₄ : T l δ b p ≤ 3/2*b^(p-1)) :
    T l δ r p ≤ 3/2*r^(p-1) := by
  simpa only [zero_mul, zero_add] using
    (T_laurent hl hd p).interval (u:=0) (v:=3/2) (p-1) ha h₁ h₂
      (by simpa using h₃) (by simpa using h₄)


/- Section 4, lower endpoints. For 21/25 the rational relaxation
moves the worst index from 21 to 22. -/
private lemma forward {l n p : ℕ} {r : ℝ} (hr : 0 < r)
    (hs : 1 ≤ r * (559/250/(r+1)))
    (hk : ((l:ℝ)*r+n+1+1)/(l+n+1) ≤ r * (559/250/(r+1)))
    (hn : T l 1 r n ≤ H n l r) (hp : n ≤ p) : T l 1 r p ≤ H p l r := by
  induction p, hp using Nat.le_induction with
  | base => exact hn
  | succ p hp ih =>
    rw [T, H_succ]
    apply mul_le_mul ih _ (by positivity) (H_nonneg _ _ hr.le)
    rw [div_le_iff₀ (by positivity)] at hk ⊢
    have hnp : (n:ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hnp) (sub_nonneg.mpr hs)]

private lemma low_three (p : ℕ) : T 3 1 (21/25) p ≤ H p 3 (21/25) := by
  have h : T (↑(3:ℕ)) 1 (21/25) 22 ≤ H 22 3 (21/25) := by norm_num [T,H]
  by_cases hp : 22 ≤ p
  · exact forward (by norm_num) (by norm_num) (by norm_num) h hp
  have aux : ∀ n : ℕ, n ≤ 22 → T 3 1 (21/25) n ≤ H n 3 (21/25) := by
    intro n hn
    induction hn using Nat.decreasingInduction with
    | self => exact h
    | of_succ n hn ih =>
      rw [T, H_succ] at ih
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < 21/25 * (559/250/(21/25+1)) by norm_num)
      refine le_trans ?_ ih
      apply mul_le_mul_of_nonneg_left _ (T_nonneg (by norm_num) (by norm_num) (by norm_num) n)
      rw [le_div_iff₀ (by positivity)]
      have hn' : (n:ℝ) ≤ 21 := by exact_mod_cast (show n ≤ 21 by omega)
      linarith
  exact aux p (by omega)

private lemma low_many {l : ℕ} (hl : 3 ≤ l) (p : ℕ) :
    T l 1 (21/25) p ≤ H p l (21/25) := by
  have hl' : (3:ℝ) ≤ l := by exact_mod_cast hl
  have ht : T l 1 (21/25) p ≤ T 3 1 (21/25) p := by
    induction p with
    | zero => simp [T]
    | succ p ih =>
      simp only [T]
      apply mul_le_mul ih _ (by positivity) (T_nonneg (by norm_num) (by norm_num) (by norm_num) _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl') (Nat.cast_nonneg (α:=ℝ) p)]
  refine ht.trans ((low_three p).trans ?_)
  unfold H
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hl p)) (by positivity)

private lemma low_one {p : ℕ} (hp : 22 ≤ p) : T (↑(1:ℕ)) 1 1 p ≤ H p 1 1 := by
  exact forward (r:=1) (l:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num [T,H]) hp

private lemma low_two {p : ℕ} (hp : 22 ≤ p) : T 2 1 (19/20) p ≤ H p 2 (19/20) := by
  exact forward (r:=19/20) (l:=2) (by norm_num) (by norm_num) (by norm_num) (by norm_num [T,H]) hp

private lemma deficit_two {p : ℕ} (hp : 22 ≤ p) {r : ℝ}
    (hl : 5/6 ≤ r) (hh : r ≤ 19/20) : 3/10 ≤ (1-r)*H p 2 r := by
  have hr : 0 < r := by linarith
  have hs : 1 ≤ r * (559/250/(r+1)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have hm : H 22 2 r ≤ H p 2 r := by
    induction p, hp using Nat.le_induction with
    | base => exact le_rfl
    | succ p _ ih =>
      rw [H_succ p]
      exact ih.trans (le_mul_of_one_le_right (H_nonneg _ _ hr.le) hs)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1-r))
  have h := (unitLaurent.power 24).interval (u:=-(10/3)*(559/250)^24) (v:=(10/3)*(559/250)^24)
    22 (by norm_num) hl hh (by norm_num) (by norm_num)
  rw [H, div_pow, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  change (3:ℝ)/10 * (r+1)^24 ≤ _
  linear_combination 3/10 * h


private lemma extend_ratio {p n : ℕ} {l r : ℝ} (hl : 0 ≤ l) (hr : 6/5 ≤ r)
    (hn : 4 ≤ n) (hp : n ≤ p) {c : ℝ} (hc : 0 ≤ c)
    (h : T l 1 r n ≤ c*r^n) : T l 1 r p ≤ c*r^p := by
  have hr' : 0 < r := by linarith
  induction p, hp using Nat.le_induction with
  | base => exact h
  | succ p hp ih =>
    rw [T, pow_succ, ← mul_assoc c]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hp' : (4:ℝ) ≤ p := by exact_mod_cast hn.trans hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hp')]

private lemma endpoint {p l : ℕ} (hl : 1 ≤ l) (hd : 13 ≤ p+l) :
    T l 1 (6/5) p ≤ 6/5*(6/5)^p := by
  by_cases h : l ≤ 8
  · have hh : T l 1 (6/5) (13-l) ≤ 6/5*(6/5)^(13-l) := by
      interval_cases l <;> norm_num [T]
    exact extend_ratio (Nat.cast_nonneg _) le_rfl (by omega) (by omega) (by norm_num) hh
  have hl' : (9:ℝ) ≤ l := by exact_mod_cast (show 9 ≤ l by omega)
  have aux : ∀ i : ℕ, i ≤ 4 → T l 1 (6/5) i ≤ T 9 1 (6/5) i := by
    intro i
    induction i with
    | zero => simp [T]
    | succ i ih =>
      intro hi
      simp only [T]
      apply mul_le_mul (ih (by omega)) _ (by positivity)
        (T_nonneg (by norm_num) (by norm_num) (by norm_num) _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hi' : (i:ℝ) ≤ 3 := by exact_mod_cast (show i ≤ 3 by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hi')]
  rcases le_total p 4 with hp|hp
  · exact (aux p hp).trans (by interval_cases p <;> norm_num [T])
  exact extend_ratio (Nat.cast_nonneg _) le_rfl le_rfl hp (by norm_num)
    ((aux 4 le_rfl).trans (by norm_num [T]))

private lemma upper_H {p l : ℕ} (hl : 1 ≤ l) (hd : 13 ≤ p+l) :
    T l 1 (6/5) p ≤ H p l (6/5) := by
  refine (endpoint hl hd).trans ?_
  rw [H, mul_comm ((6:ℝ)/5)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hd)

private lemma upper_trace {p l : ℕ} (hp : 1 ≤ p) (hl : 1 ≤ l) (hd : 13 ≤ p+l) :
    T l 1 (6/5) p ≤ 3/2*(6/5)^(p-1) := by
  refine (endpoint hl hd).trans ?_
  rw [← Nat.sub_add_cancel hp, pow_succ, Nat.add_sub_cancel]
  nlinarith [show 0 ≤ (6/5:ℝ)^(p-1) by positivity]

private lemma large_four {l r : ℝ} (hl : 1 ≤ l) (hr : 3/2 ≤ r) :
    T l 1 r 4 ≤ r^4 := by
  have hl0 : 0 < l := by linarith
  have hr0 : 0 < r := by linarith
  have h : T l 1 (3/2) 4 ≤ (3/2)^4 := by
    norm_num [T]
    field_simp
    obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hl
    ring_nf
    gcongr <;> nlinarith [pow_nonneg hx 3, pow_nonneg hx 4]
  have aux : ∀ p : ℕ, T l 1 r p * (3/2)^p ≤ T l 1 (3/2) p * r^p := by
    intro p
    induction p with
    | zero => simp [T]
    | succ p ih =>
      simp only [T]
      rw [pow_succ,pow_succ,mul_mul_mul_comm, mul_mul_mul_comm (T l 1 (3/2) p)]
      apply mul_le_mul ih _ (by positivity)
        (mul_nonneg (T_nonneg hl0.le zero_le_one (by norm_num) _) (by positivity))
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg (α:=ℝ) p)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (3/2)^4 by norm_num)
  exact (aux 4).trans (by rw [mul_comm (r^4)]; gcongr)

/-- Large ratios require no degree restriction. -/
theorem large {p : ℕ} {l r : ℝ} (hl : 1 ≤ l)
    (hr : 2 ≤ r ∨ (4 ≤ p ∧ 3/2 ≤ r)) : T l 1 r p ≤ r^p := by
  rcases hr with hr|⟨hp,hr⟩
  · have hl0 : 0 < l := by linarith
    have hr0 : 0 < r := by linarith
    induction p with
    | zero => simp [T]
    | succ p ih =>
      rw [T, pow_succ]
      apply mul_le_mul ih _ (by positivity) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg (α:=ℝ) p)]
  · simpa only [one_mul] using extend_ratio (by linarith : 0 ≤ l)
      (by linarith : 6/5 ≤ r) le_rfl hp (c:=1) zero_le_one
      (by simpa using large_four hl hr)


/-- The extra quarter at rank two is the rank-two rounding estimate. -/
def loss (p : ℕ) : ℝ := if p = 2 then 3/4 else 1

private lemma loss_nonneg (p : ℕ) : 0 ≤ loss p := by unfold loss; split <;> norm_num

private lemma loss_le (p : ℕ) : loss p ≤ 1 := by unfold loss; split <;> norm_num

def pivot (d : ℝ) : ℝ := (3*d-4)/(2*(d-1))

private lemma near_pivot {p l : ℕ} (hp : 2 ≤ p) (h : p ≤ 3) (hd : 13 ≤ p+l) :
    T l (loss p) (pivot (p+l)) p ≤ 3/2 * pivot (p+l)^(p-1) := by
  interval_cases p
  · have hl : (11:ℝ) ≤ l := by exact_mod_cast (show 11 ≤ l by omega)
    obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hl
    rw [← he]
    norm_num [loss,T,pivot]
    have hden : 0 < (2:ℝ)+(11+x)-1 := by linarith
    field_simp
    linarith only [hx, pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
  · have hl : (10:ℝ) ≤ l := by exact_mod_cast (show 10 ≤ l by omega)
    obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hl
    rw [← he]
    norm_num [loss,T,pivot]
    have hden : 0 < (3:ℝ)+(10+x)-1 := by linarith
    field_simp
    linarith only [hx, pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
      pow_nonneg hx 6]

private lemma pivot_bounds {d : ℝ} (hd : 13 ≤ d) :
    6/5 ≤ pivot d ∧ pivot d ≤ 2 ∧ ((d-1)/d)*pivot d + 2/d = 3/2 := by
  have hd' : 0 < d := by linarith
  have hd'' : 0 < d-1 := by linarith
  unfold pivot
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
    (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  ring

/-- Section 3: the trace and variance estimates control the entire upper interval. -/
theorem high {p l : ℕ} {r b : ℝ} (hp : 2 ≤ p) (hl : 1 ≤ l) (hd : 13 ≤ p+l)
    (hr : 6/5 ≤ r) (hb : r^p ≤ b) (ht : 3/2*r^(p-1) ≤ b)
    (hv : ((p+(l:ℝ)-1)/(p+l)*r + 2/(p+l))*r^(p-1) ≤ b) :
    T l (loss p) r p ≤ b := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hs : T l (loss p) r p ≤ T l 1 r p :=
    T_mono (Nat.cast_nonneg _) (loss_nonneg _) (loss_le _) (by linarith) le_rfl _
  by_cases h : 2 ≤ r
  · exact hs.trans ((large hl' (.inl h)).trans hb)
  by_cases h4 : 4 ≤ p
  · rcases le_total (3/2:ℝ) r with h'|h'
    · exact hs.trans ((large hl' (.inr ⟨h4,h'⟩)).trans hb)
    refine hs.trans ((vs_trace (Nat.cast_nonneg _) zero_le_one (by norm_num) hr h'
      (upper_trace (by omega) hl hd) ?_).trans ht)
    refine (large hl' (.inr ⟨h4,le_rfl⟩)).trans ?_
    exact le_of_eq (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)])
  have hd' : (13:ℝ) ≤ p+l := by exact_mod_cast hd
  obtain ⟨h₁,h₂,h₃⟩ := pivot_bounds hd'
  have h₄ := near_pivot hp (by omega) hd
  rcases le_total r (pivot (p+l)) with h'|h'
  · refine (vs_trace (Nat.cast_nonneg _) (loss_nonneg _) (by norm_num) hr h' ?_ h₄).trans ht
    exact (T_mono (Nat.cast_nonneg _) (loss_nonneg _) (loss_le _) (by norm_num)
      le_rfl _).trans (upper_trace (by omega) hl hd)
  refine le_trans ?_ hv
  apply (T_laurent (Nat.cast_nonneg l) (loss_nonneg p) p).interval
    (p-1) (by linarith : 0 < pivot (p+l)) h' (le_of_not_ge h)
  · rw [h₃]; exact h₄
  · refine (T_mono (Nat.cast_nonneg _) (loss_nonneg _) (loss_le _) (by norm_num)
      le_rfl _).trans ((large hl' (.inl le_rfl)).trans ?_)
    have hd0 : 0 < (p:ℝ)+l := by linarith
    have e : ((p+(l:ℝ)-1)/(p+l)*2 + 2/(p+l)) = 2 := by field_simp; ring
    rw [e, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]


/-- Bounds needed at one rank. Both the coefficient and the ratio are
binomial-normalized; `p+l` is the degree. -/
structure Bounds (p l : ℕ) (r b : ℝ) : Prop where
  hr : 0 < r
  hb : 1 ≤ b
  first : r^p ≤ b
  trace : 3/2*r^(p-1) ≤ b
  back : 3/2 ≤ b*r^(l-1)
  middle : H p l r ≤ b
  variance : ((p+(l:ℝ)-1)/(p+l)*r + 2/(p+l))*r^(p-1) ≤ b

/-- Precisely the pairs not covered by the analytic argument. -/
def Small (p l : ℕ) : Prop := p ≤ 21 ∧ l ≤ max 2 (12-p)

/-- Section 4 together with Section 3: reduce to just four colex estimates.
The second branch suffices by disjoint sets, the last two by (5).
Only the first branch needs continuous rounding. -/
theorem analytic {p l : ℕ} {r b : ℝ} (hp : 2 ≤ p) (hl : 1 ≤ l)
    (hs : ¬Small p l) (h : Bounds p l r b) :
    T l (loss p) r p ≤ b ∨
    (l = 1 ∧ r ≤ 1) ∨
    (l = 2 ∧ 3/10 ≤ (1-r)*b) ∨
    (3 ≤ l ∧ l ≤ 6 ∧ 1/3 ≤ (1-r)*b) := by
  unfold Small at hs
  have hd : 13 ≤ p+l := by omega
  rcases le_total (6/5:ℝ) r with hr|hr
  · exact .inl (high hp hl hd hr h.first h.trace h.variance)
  have suff : T l 1 r p ≤ H p l r → T l (loss p) r p ≤ b := fun ht =>
    (T_mono (Nat.cast_nonneg _) (loss_nonneg _) (loss_le _) h.hr.le le_rfl _).trans
      (ht.trans h.middle)
  have hu := upper_H hl hd
  have hb : 0 < b := zero_lt_one.trans_le h.hb
  have hr' := h.hr
  have hk := h.back
  by_cases h₁ : l = 1
  · subst l
    rcases le_total r 1 with hz|hz
    · exact .inr (.inl ⟨rfl,hz⟩)
    left
    apply suff
    exact mid zero_lt_one hz hr (low_one (by omega)) hu
  by_cases h₂ : l = 2
  · subst l
    rcases le_total (19/20:ℝ) r with hz|hz
    · left; apply suff
      exact mid (by norm_num) hz hr (low_two (by omega)) hu
    refine .inr (.inr (.inl ⟨rfl,?_⟩))
    rcases le_total (5/6:ℝ) r with hw|hw
    · exact (deficit_two (by omega : 22 ≤ p) hw hz).trans
        (mul_le_mul_of_nonneg_left h.middle (by linarith))
    norm_num at hk
    nlinarith [mul_le_mul_of_nonneg_left hw hb.le]
  have h₃ : 3 ≤ l := by omega
  rcases le_total (21/25:ℝ) r with hz|hz
  · exact .inl (suff (mid (by norm_num) hz hr (low_many h₃ _) hu))
  by_cases h₇ : 7 ≤ l
  · left
    have hl' : (7:ℝ) ≤ l := by exact_mod_cast h₇
    have ht : ∀ i, T l 1 r i ≤ 1 := by
      intro i
      induction i with
      | zero => simp [T]
      | succ i ih =>
        rw [T]
        refine (mul_le_of_le_one_right (T_nonneg (Nat.cast_nonneg _) zero_le_one hr'.le i) ?_).trans ih
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) l)]
    exact (T_mono (Nat.cast_nonneg _) (loss_nonneg _) (loss_le _) hr'.le le_rfl _).trans
      ((ht _).trans h.hb)
  refine .inr (.inr (.inr ⟨h₃, by omega, ?_⟩))
  have h₂ : r^(l-1) ≤ (21/25)^2 :=
    (pow_le_pow_of_le_one hr'.le (by linarith) (by omega : 2 ≤ l-1)).trans
      (by gcongr)
  have h₄ := hk.trans (mul_le_mul_of_nonneg_left h₂ hb.le)
  nlinarith [mul_le_mul_of_nonneg_left hz hb.le]


/-- Analytic data for a degree d product ∏(1 + xᵢ t), after removing
1+t factors. The moment fields only use the first two coefficients.
Newton and the two trace inequalities are inputs, not axioms. -/
structure Data (d : ℕ) (c : ℕ → ℝ) (x : Fin d → ℝ) : Prop where
  positive : ∀ i, i ≤ d → 0 < c i
  start : c 0 = 1
  top : 1 ≤ c d
  roots : ∀ i, 0 ≤ x i
  leading : 1 ≤ ∏ i, x i
  sign : 1 ≤ (∏ i, (1-x i))^2
  total : (∏ i, (1+x i)) = ∑ i ∈ range (d+1), c i * d.choose i
  one : (∑ i, x i) = d * c 1
  two : d * ((d:ℝ)-1) * c 2 = (d*c 1)^2 - ∑ i, x i^2
  newton : ∀ i j, i ≤ j → j < d → c (j+1) / c j ≤ c (i+1) / c i
  trace : 3/2 ≤ c 1
  reverse : 3 ≤ d → 3/2 ≤ c (d-1)


/-- Variance bound (3), directly from the first two moments and the
nonzero integer value at -1. -/
lemma Data.variance_bound {d p : ℕ} {c : ℕ → ℝ} {x : Fin d → ℝ}
    (h : Data d c x) (hp : 1 ≤ p) (hd : p < d) {r : ℝ} (he : r = c (p+1)/c p) :
    (((d:ℝ)-1)/d)*r + 2/d ≤ c 1 := by
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hc := h.positive 1 (by omega)
  have hprod := h.sign
  rw [← prod_pow] at hprod
  have hz : ∀ i ∈ (univ : Finset (Fin d)), (1-x i)^2 ≠ 0 := by
    intro i hi heq
    have H := prod_eq_zero hi (f:=fun i => (1-x i)^2) heq
    linarith
  have hs := Real.log_nonneg hprod
  rw [Real.log_prod hz] at hs
  have hsum : 0 ≤ ∑ i, ((1-x i)^2-1) := hs.trans (sum_le_sum
    fun i hi => Real.log_le_sub_one_of_pos (lt_of_le_of_ne (sq_nonneg _) (hz i hi).symm))
  simp only [show ∀ z : ℝ, (1-z)^2-1 = z^2-2*z by intro z; ring, sum_sub_distrib,
    ← mul_sum, h.one] at hsum
  have hh : r*c 1 ≤ c 2 := (le_div_iff₀ hc).mp (he.le.trans (h.newton 1 p hp hd))
  have hd0 : 0 < (d:ℝ) := by linarith
  apply le_of_mul_le_mul_right _ (mul_pos hd0 hc)
  rw [div_mul_eq_mul_div, ← add_div, ← mul_assoc, div_mul_cancel₀ _ hd0.ne']
  apply le_of_mul_le_mul_left _ hd0
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ (d:ℝ)*(d-1) by
    exact mul_nonneg hd0.le (by linarith))
  nlinarith only [hm, hsum, h.two]

theorem Data.balance {p l : ℕ} {c : ℕ → ℝ} {x : Fin (p+l) → ℝ}
    (h : Data (p+l) c x) (hp : 2 ≤ p) (hl : 1 ≤ l) {r : ℝ} (he : r = c (p+1)/c p) :
    Bounds p l r (c p) := by
  have hd : p < p+l := by omega
  have hb := h.positive p hd.le
  have hr : 0 < r := he.symm ▸ div_pos (h.positive _ hd) hb
  have hs := support hd c h.positive h.newton he
  have h₀ := hs 0 (Nat.zero_le _)
  rw [h.start, one_mul, pow_zero, mul_one] at h₀
  have h₁ : c 1 * r^(p-1) ≤ c p := by
    apply le_of_mul_le_mul_right _ hr
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    simpa using hs 1 (by omega)
  refine ⟨hr, ?_, h₀, (mul_le_mul_of_nonneg_right h.trace (by positivity)).trans h₁,
    ?_, ?_, ?_⟩
  · rcases le_total 1 r with hr'|hr'
    · exact (one_le_pow₀ hr').trans h₀
    have hn := hs (p+l) le_rfl
    rw [pow_add, mul_left_comm] at hn
    have hh := le_of_mul_le_mul_right
      (show c (p+l)*r^p ≤ c p*r^l*r^p by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hn) (by positivity)
    exact h.top.trans (hh.trans (mul_le_of_le_one_right hb.le
      (pow_le_one₀ hr.le hr')))
  · refine (h.reverse (by omega)).trans ?_
    apply le_of_mul_le_mul_right _ (show 0 < r^p by positivity)
    rw [mul_assoc, ← pow_add, show l-1+p = p+l-1 by omega]
    exact hs _ (by omega)
  · have hm := tangent hd c h.positive h.newton x h.roots h.leading h.sign h.total he
    rw [H,div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hk : (r^p * (559/250)^(p+l))^2 ≤ (c p*(r+1)^(p+l))^2 := by
      rw [mul_pow, mul_comm, ← pow_mul, Nat.mul_comm (p+l) 2, pow_mul]
      exact le_trans (by gcongr; norm_num) hm
    exact le_of_sq_le_sq hk (by positivity)
  · apply le_trans _ h₁
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hv := h.variance_bound (by omega : 1 ≤ p) hd he
    push_cast at hv
    exact hv


/- Exact checker for Section 5. We test *blocks*, using the raising
count at the left endpoint and the coefficient at the right. -/

/-- Multiplicative recurrence for kernel reduction. -/
def bin (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => bin n k * (n-k) / (k+1)

/-- Greedy colex raising; cap the largest digit at the first parameter.
A zero remainder yields zero, including any trailing zero digits. -/
def capped : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | n+1, p+1, m =>
    if m = 0 then 0 else
    if bin (n+1) (p+1) ≤ m then bin (n+1) (p+2) + capped n p (m-bin (n+1) (p+1))
    else capped n (p+1) m

def K (p m : ℕ) : ℕ := capped (p+m) p m

/-- Certificate with t = u/v and b = m/a. -/
def row (p l a m u v : ℕ) : Bool :=
  decide (m*v^p < a*u^p) ||
  decide (2*m*v^(p-1) < 3*a*u^(p-1)) ||
  (decide (m*5^p < a*6^p) &&
   decide (m*v^p*(250*(u+v))^(p+l) < a*u^p*(559*v)^(p+l)))

def block (p l n i j : ℕ) : Bool :=
  row p l (bin (p+l) p) j ((p+1)*(capped n p i+1)) (l*j)

/-- Recursive bisection; fuel bounds the depth, not the number of blocks. -/
def scan (p l n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, i, j => block p l n i j
  | f+1, i, j =>
    block p l n i j ||
    (scan p l n f i ((i+j)/2) && scan p l n f ((i+j)/2+1) j)

def cap (p l : ℕ) : ℕ := p+1+(if p ≤ 3 then 2*l else (3*l+1)/2)

def test (p l : ℕ) : Bool :=
  scan p l (cap p l) 17 (bin (p+l) p) (bin (cap p l) p - 1)

def allL (p : ℕ) : ℕ → Bool
  | 0 => true
  | l+1 => test p (l+1) && allL p l

def allP : ℕ → Bool
  | 0 => true
  | p+1 => allL (p+2) (max 2 (12-(p+2))) && allP p


set_option maxHeartbeats 4000000 in
theorem checked : allP 20 = true := by decide +kernel


lemma bin_eq (n p : ℕ) : bin n p = n.choose p := by
  induction p with
  | zero => simp [bin]
  | succ p ih =>
    rw [bin, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

lemma capped_upper (n p m : ℕ) : capped n p m ≤ (n+1).choose (p+1) := by
  induction n generalizing p m with
  | zero => simp [capped]
  | succ n ih =>
    cases p with
    | zero => simp [capped]
    | succ p =>
      rw [capped, Nat.choose_succ_succ (n+1), bin_eq, bin_eq]
      split
      · omega
      split
      · exact le_trans (Nat.add_le_add_left (ih p _) _) (le_of_eq (Nat.add_comm _ _))
      · exact le_trans (ih _ _) (Nat.le_add_left _ _)

lemma capped_mono (n p : ℕ) : Monotone (capped n p) := by
  induction n generalizing p with
  | zero => intro i j _; simp [capped]
  | succ n ih =>
    intro i j hij
    cases p with
    | zero => simp [capped]
    | succ p =>
      simp only [capped, bin_eq]
      split
      · exact Nat.zero_le _
      split
      · rw [ite_eq_right (show j ≠ 0 by omega), ite_eq_left (by omega)]
        exact Nat.add_le_add_left (ih p (Nat.sub_le_sub_right hij _)) _
      rw [ite_eq_right (show j ≠ 0 by omega)]
      split
      · exact (capped_upper _ _ _).trans (Nat.le_add_right _ _)
      exact ih _ hij

private lemma capped_stable {m n p : ℕ} (hm : m < (n+1).choose p)
    {k : ℕ} (hk : n ≤ k) : capped k p m = capped n p m := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    cases p with
    | zero => cases n <;> simp [capped]
    | succ p =>
      rw [capped,bin_eq]
      have h := hm.trans_le (Nat.choose_le_choose _ (Nat.succ_le_succ hk))
      rw [ite_eq_right (not_le.mpr h)]
      split
      · rename_i h0
        subst m
        cases n <;> simp [capped]
      exact ih

private lemma cap_bound (m p : ℕ) (hp : 0 < p) : m < (p+m+1).choose p := by
  induction m with
  | zero => exact Nat.choose_pos (by omega)
  | succ m ih =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [← Nat.add_assoc, Nat.choose_succ_succ]
    have h := Nat.choose_pos (show p ≤ p.succ+m+1 by omega)
    omega

lemma K_eq {n p m : ℕ} (hp : 0 < p) (hm : m < (n+1).choose p) :
    K p m = capped n p m := by
  unfold K
  rcases le_total n (p+m) with h|h
  · exact capped_stable hm h
  · exact (capped_stable (cap_bound m p hp) h).symm


private lemma row_real {p l a m u v : ℕ} (ha : 0 < a) (hv : 0 < v)
    (h : row p l a m u v = true) :
    (m:ℝ)/a < ((u:ℝ)/v)^p ∨
    (m:ℝ)/a < 3/2*((u:ℝ)/v)^(p-1) ∨
    ((m:ℝ)/a < (6/5)^p ∧ (m:ℝ)/a < H p l (u/v)) := by
  simp only [row, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h|h)|⟨h,h'⟩
  · left
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), mul_comm _ (a:ℝ)]
    exact_mod_cast h
  · right; left
    rw [div_pow]
    field_simp
    have hh : 2*(m:ℝ)*v^(p-1) < 3*a*(u:ℝ)^(p-1) := by exact_mod_cast h
    linarith only [hh]
  · right; right
    constructor
    · rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), mul_comm _ (a:ℝ)]
      exact_mod_cast h
    · have he : (559/250:ℝ)/(u/v+1) = 559*v/(250*((u:ℝ)+v)) := by
        field_simp
      rw [H,he,div_pow,div_pow,div_mul_div_comm,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have hh : (m:ℝ)*v^p*(250*(u+(v:ℝ)))^(p+l) < a*(u:ℝ)^p*(559*v)^(p+l) := by
        exact_mod_cast h'
      linarith only [hh]

private lemma row_excludes {p l a m u v : ℕ} {r b : ℝ} (hb : Bounds p l r b)
    (ha : 0 < a) (hu : 0 < u) (hv : 0 < v)
    (h : row p l a m u v = true) (hm : b ≤ (m:ℝ)/a) :
    r < (u:ℝ)/v := by
  by_contra! hle
  have ht : 0 < (u:ℝ)/v := by positivity
  rcases row_real ha hv h with h|h|⟨h,h'⟩
  · exact (not_lt.mpr hb.first) ((hm.trans_lt h).trans_le (by gcongr))
  · exact (not_lt.mpr hb.trace) ((hm.trans_lt h).trans_le (by gcongr))
  have hr : r ≤ 6/5 := by
    by_contra! hn
    exact (not_lt.mpr hb.first) ((hm.trans_lt h).trans_le (by gcongr))
  have h₀ : (6/5:ℝ)^p ≤ H p l (6/5) :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have h₁ := hm.trans_lt h'
  have h₂ := (hm.trans_lt h).trans_le h₀
  let f : ℝ → ℝ := fun z => (1*(z+1)^(p+l))*z^(-(p:ℤ))
  have hcv : ConvexOn ℝ (Set.Ioi 0) f := unitLaurent.power (p+l) (-(p:ℤ))
  have he : ∀ z : ℝ, 0 < z → (b < H p l z ↔ f z < (559/250)^(p+l)/b) := by
    intro z hz
    have hbp := zero_lt_one.trans_le hb.hb
    dsimp [f,H]
    rw [one_mul, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_pow,
      ← mul_div_assoc, lt_div_iff₀ (by positivity), div_lt_div_iff₀ (by positivity) hbp]
    ring_nf
  have hr' := hcv.le_max_of_mem_Icc (show (u:ℝ)/v ∈ Set.Ioi (0:ℝ) from ht)
    (show (6/5:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num) (show r ∈ Set.Icc ((u:ℝ)/v) (6/5) from ⟨hle,hr⟩)
  exact (not_lt.mpr hb.middle) ((he _ hb.hr).mpr (hr'.trans_lt
    (max_lt ((he _ ht).mp h₁) ((he _ (by norm_num)).mp h₂))))


private lemma scan_sound {p l n f i j m : ℕ} (h : scan p l n f i j = true)
    (hi : i ≤ m) (hj : m ≤ j) :
    ∃ a b, a ≤ m ∧ m ≤ b ∧ block p l n a b = true := by
  induction f generalizing i j with
  | zero => exact ⟨i,j,hi,hj,h⟩
  | succ f ih =>
    rw [scan, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h|⟨h,h'⟩
    · exact ⟨i,j,hi,hj,h⟩
    by_cases hm : m ≤ (i+j)/2
    · exact ih h hi hm
    exact ih h' (by omega) hj

private lemma allP_sound (n p : ℕ) (h : allP n = true) (hp : 2 ≤ p) (hpn : p ≤ n+1) :
    allL p (max 2 (12-p)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allP, Bool.and_eq_true] at h
    by_cases he : p = n+2
    · rw [he]; exact h.1
    exact ih h.2 (by omega)

private lemma allL_sound {p n l : ℕ} (h : allL p n = true) (hl : 1 ≤ l) (hln : l ≤ n) :
    test p l = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allL, Bool.and_eq_true] at h
    by_cases he : l = n+1
    · rw [he]; exact h.1
    exact ih h.2 (by omega)


private lemma choose_step (p l : ℕ) :
    ((p+1+l).choose (p+1):ℝ) * (p+1) = ((p+l).choose p:ℝ) * (p+l+1) := by
  have he := Nat.choose_mul_succ_eq (p+l) l
  rw [show p+l+1-l=p+1 by omega, show p+l+1=p+1+l by omega,
    ← Nat.choose_symm_add, ← Nat.choose_symm_add] at he
  rw [show (p:ℝ)+l+1 = p+1+l by ring]
  exact_mod_cast he.symm

private lemma T_cap {l s : ℕ} {r : ℝ} (hr : 0 < r) (hs : l*r+1 ≤ s) (p : ℕ) :
    T l 1 r p * (p+l).choose p ≤ ((p+s).choose p:ℝ) := by
  induction p with
  | zero => simp [T]
  | succ p ih =>
    rw [T]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < p+1 by positivity)
    rw [mul_assoc _ (↑((p+1+l).choose (p+1)) : ℝ), choose_step, choose_step]
    calc
      _ = T l 1 r p * (p+l).choose p * (l*r+p+1+1) := by field_simp; ring
      _ ≤ _ := mul_le_mul ih (by linarith) (by positivity) (by positivity)

lemma outside {p l m : ℕ} {r b : ℝ} (hl : 1 ≤ l)
    (h : Bounds p l r b) (he : (m:ℝ) = b * (p+l).choose p)
    (hm : (cap p l).choose p ≤ m) : T l (loss p) r p ≤ b := by
  have hs : T l (loss p) r p ≤ T l 1 r p :=
    T_mono (Nat.cast_nonneg _) (loss_nonneg _) (loss_le _) h.hr.le le_rfl _
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  by_cases hr : 2 ≤ r ∨ (4 ≤ p ∧ 3/2 ≤ r)
  · exact hs.trans ((large hl' hr).trans h.first)
  let s := 1+(if p ≤ 3 then 2*l else (3*l+1)/2)
  have hc : cap p l = p+s := Nat.add_assoc _ _ _
  have ha : 0 < ((p+l).choose p:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hu : l*r+1 ≤ (s:ℝ) := by
    by_cases h₁ : p ≤ 3
    · have hh : r ≤ 2 := le_of_not_ge (fun e => hr (.inl e))
      simp only [s, ite_eq_left h₁]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) l)]
    have hh : r ≤ 3/2 := le_of_not_ge (fun e => hr (.inr ⟨by omega,e⟩))
    have ht : (3:ℝ)*l + 2 ≤ 2*s := by
      exact_mod_cast (show 3*l+2 ≤ 2*s by unfold s; rw [ite_eq_right h₁]; omega)
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) l)]
  refine hs.trans (le_of_mul_le_mul_right ?_ ha)
  rw [← he]
  exact (T_cap h.hr hu p).trans (by rw [hc] at hm; exact_mod_cast hm)


/-- The finite pairs are fully covered except for the same continuous
rounding implication used in the analytic part. No coefficient bound is
assumed. -/
theorem finite {p l m n : ℕ} {r b : ℝ} (hp : 2 ≤ p) (hl : 1 ≤ l) (hs : Small p l)
    (h : Bounds p l r b) (he : (m:ℝ) = b * (p+l).choose p)
    (hn : (p+1:ℝ)*n = r*(l*m)) :
    n ≤ K p m ∨ T l (loss p) r p ≤ b := by
  rcases le_or_gt ((cap p l).choose p) m with hm|hm
  · exact .inr (outside hl h he hm)
  left
  have ha : 0 < (p+l).choose p := Nat.choose_pos (by omega)
  have hlo : (p+l).choose p ≤ m := by
    have hh : ((p+l).choose p:ℝ) ≤ m := by
      rw [he]; exact le_mul_of_one_le_left (by positivity) h.hb
    exact_mod_cast hh
  have hc := allL_sound (allP_sound _ _ checked hp hs.1) hl hs.2
  unfold test at hc
  rw [bin_eq,bin_eq] at hc
  obtain ⟨i,j,hi,hj,hij⟩ := scan_sound hc hlo (by omega)
  unfold block at hij
  rw [bin_eq] at hij
  have huv := row_excludes h ha (by positivity)
    (Nat.mul_pos hl (by omega : 0 < j)) hij (by
      rw [le_div_iff₀ (by positivity), ← he]
      exact_mod_cast hj)
  have hj0 : 0 < j := by omega
  rw [lt_div_iff₀ (by positivity)] at huv
  push_cast at huv
  have hj' : (n:ℝ) < capped (cap p l) p i + 1 := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ p+1 by positivity)
    rw [hn]
    exact lt_of_le_of_lt (by have := h.hr; gcongr) huv
  have hk : n ≤ capped (cap p l) p i := by
    exact Nat.le_of_lt_succ (by exact_mod_cast hj')
  rw [K_eq (by omega) (hm.trans_le (Nat.choose_le_succ _ _))]
  exact hk.trans (capped_mono _ _ hi)


/- An alternative to the residue-class certificates in Section 2.
Transpose the colex digit increments, then bound a product at the
turning point of each column. -/
private def D (s : ℝ) (i j : ℕ) : ℝ :=
  ((i+j+1).choose (j+1):ℝ) - s*(i+j+1).choose j

private def M (s : ℝ) (i j : ℕ) : ℝ :=
  s*(i+j+1).choose (j+1) - (i+j+1).choose (j+2)

private def E (s : ℝ) (w i : ℕ) : ℝ :=
  1 + ∑ j ∈ range w, max (D s i j) 0

private lemma D_sign (s : ℝ) (i j : ℕ) :
    D s i j * (j+1:ℝ) = (i+1-s*(j+1))*((i+j+1).choose j:ℝ) := by
  have he := Nat.choose_succ_right_eq (i+j+1) j
  rw [show i+j+1-j=i+1 by omega] at he
  have hh : ((i+j+1).choose (j+1):ℝ)*(j+1) = ((i+j+1).choose j:ℝ)*(i+1) := by
    exact_mod_cast he
  unfold D
  linear_combination hh

private lemma D_nonpos {s : ℝ} {i j : ℕ} (h : i+1 ≤ s*(j+1)) :
    D s i j ≤ 0 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+1 by positivity)
  rw [D_sign, zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma D_telescope (s : ℝ) (i j : ℕ) :
    D s i j = M s i j - M s (i+1) j := by
  unfold D M
  rw [show i+1+j+1=i+j+1+1 by omega, Nat.choose_succ_succ (i+j+1) j,
    Nat.choose_succ_succ (i+j+1) (j+1)]
  push_cast
  ring

private lemma digit_step (s : ℝ) (i j : ℕ) :
    ((i+1+(j+1)).choose (i+1):ℝ) - s*(i+1+(j+1)).choose (i+2) =
    ((i+1+j).choose (i+1):ℝ) - s*(i+1+j).choose (i+2) + D s i j := by
  have h₁ : (i+1+j).choose i = (i+j+1).choose (j+1) := by
    rw [show i+1+j=i+(j+1) by omega, Nat.choose_symm_add, Nat.add_assoc]
  have h₂ : (i+1+j).choose (i+1) = (i+j+1).choose j := by
    rw [Nat.choose_symm_add, show i+1+j=i+j+1 by omega]
  unfold D
  rw [← Nat.add_assoc, Nat.choose_succ_succ (i+1+j) i,
    Nat.choose_succ_succ (i+1+j) (i+1), h₁, h₂]
  push_cast
  ring

private lemma digit_le {i w : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hi : i+1 ≤ s*(w+1)) (a : ℕ) :
    (a.choose (i+1):ℝ) - s*a.choose (i+2) ≤ E s w i := by
  have he : 0 ≤ E s w i :=
    add_nonneg zero_le_one (sum_nonneg fun _ _ => le_max_right _ _)
  by_cases ha : a < i+1
  · rw [Nat.choose_eq_zero_of_lt ha, Nat.choose_eq_zero_of_lt (by omega : a < i+2)]
    simpa using he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ha)
  have he' : ((i+1+k).choose (i+1):ℝ) - s*(i+1+k).choose (i+2) =
      1 + ∑ j ∈ range k, D s i j := by
    clear ha
    induction k with
    | zero => simp
    | succ k ih => rw [digit_step, ih, sum_range_succ, add_assoc]
  rw [he', E]
  apply add_le_add_right
  rcases le_total k w with h|h
  · exact (sum_le_sum (s:=range k) (fun j _ => le_max_left (D s i j) 0)).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => le_max_right _ _)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_range_add]
    refine (add_le_of_nonpos_right ?_).trans (sum_le_sum fun j _ => le_max_left _ _)
    all_goals
      apply sum_nonpos
      intro j _
      apply D_nonpos
      push_cast
      nlinarith [mul_nonneg hs (Nat.cast_nonneg (α:=ℝ) j)]

private lemma column (s : ℝ) (j p : ℕ) :
    ∃ u, (∑ i ∈ range p, max (D s i j) 0) = M s u j - M s p j := by
  induction p with
  | zero => exact ⟨0, by simp⟩
  | succ p ih =>
    rcases le_total (s*(j+1)) (p+1:ℝ) with h|h
    · obtain ⟨u,hu⟩ := ih
      have hh : 0 ≤ D s p j := by
        apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
        rw [D_sign, zero_mul]
        exact mul_nonneg (by linarith) (by positivity)
      exact ⟨u, by rw [sum_range_succ, hu, max_eq_left hh, D_telescope]; ring⟩
    refine ⟨p+1, ?_⟩
    rw [sub_self]
    refine sum_eq_zero fun i hi => max_eq_right (D_nonpos ?_)
    have hi' : (i:ℝ) ≤ p := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi))
    linarith


private lemma capped_deficit {s : ℝ} (hs : 0 ≤ s) (w n p m : ℕ)
    (hp : (p:ℝ) ≤ s*(w+1)) (hm : m < (n+1).choose p) :
    (m:ℝ) - s*capped n p m ≤ ∑ i ∈ range p, E s w i := by
  induction n generalizing p m with
  | zero =>
    have h : m = 0 := by
      cases p with
      | zero => simpa using hm
      | succ p =>
        cases p with
        | zero => simpa using hm
        | succ p => rw [Nat.choose_eq_zero_of_lt (by omega)] at hm; omega
    rw [h,capped]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact sum_nonneg fun _ _ => add_nonneg zero_le_one
      (sum_nonneg fun _ _ => le_max_right _ _)
  | succ n ih =>
    cases p with
    | zero =>
      have h : m = 0 := by simpa using hm
      simp [h,capped]
    | succ p =>
      rw [capped,bin_eq,bin_eq]
      split
      · rename_i h
        rw [h,Nat.cast_zero,mul_zero,sub_zero]
        exact sum_nonneg fun _ _ => add_nonneg zero_le_one
          (sum_nonneg fun _ _ => le_max_right _ _)
      split
      · rename_i h
        rw [sum_range_succ, Nat.cast_add]
        rw [Nat.choose_succ_succ'] at hm
        push_cast at hp
        have h₁ := ih p (m-(n+1).choose (p+1)) (by linarith) (by omega)
        rw [Nat.cast_sub h] at h₁
        have h₂ := digit_le (i:=p) (w:=w) hs hp (n+1)
        linarith only [h₁,h₂]
      · rename_i h
        exact ih (p+1) m hp (by omega)


private lemma prod_bound {a : ℝ} (ha : 0 < a) {f : ℕ → ℝ} {n : ℕ}
    (hf : ∀ i ∈ range n, 0 < f i) (hs : (∑ i ∈ range n, f i) ≤ n*a) :
    (∏ i ∈ range n, f i) ≤ a^n := by
  apply (Real.log_le_log_iff (prod_pos hf) (by positivity)).mp
  rw [Real.log_prod (fun i hi => (hf i hi).ne'), Real.log_pow]
  have h : (∑ i ∈ range n, (Real.log (f i) - Real.log a)) ≤
      ∑ i ∈ range n, (f i / a - 1) := by
    refine sum_le_sum fun i hi => ?_
    rw [← Real.log_div (hf i hi).ne' ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hf i hi) ha)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, div_eq_mul_inv, ← sum_mul] at h
  rw [← div_eq_mul_inv] at h
  linarith [(div_le_iff₀ ha).mpr hs]

private lemma asc (u q : ℕ) :
    (∏ i ∈ range q, ((u:ℝ)+1+i)) = q.factorial*((u+q).choose q:ℝ) := by
  have he := Nat.ascFactorial_eq_factorial_mul_choose u q
  rw [Nat.ascFactorial_eq_prod_range] at he
  exact_mod_cast he

private lemma ascSum (u q : ℕ) :
    (∑ i ∈ range q, ((u:ℝ)+1+i)) = q*u + q*(q+1:ℝ)/2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private def peak (s : ℝ) (q : ℕ) : ℝ :=
  (q*(s+1/2))^(q+1) / (q * ((q+1).factorial:ℝ))

/-- The extra factor completes the product to q+1 terms with mean
q(s+1/2); the sum is independent of u. -/
private lemma peak_le {s : ℝ} (hs : 0 ≤ s) (u q : ℕ) (hq : 0 < q) :
    s*((u+q).choose q:ℝ) - (u+q).choose (q+1) ≤ peak s q := by
  have he : ((u+q).choose (q+1):ℝ) * (q+1) = ((u+q).choose q:ℝ) * u := by
    have := Nat.choose_succ_right_eq (u+q) q
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hh : (s*((u+q).choose q:ℝ) - (u+q).choose (q+1)) * (q+1) =
      ((u+q).choose q:ℝ)*(s*(q+1)-u) := by linear_combination -he
  by_cases hu : 0 < s*(q+1)-u
  swap
  · apply le_trans (b:=(0:ℝ)) _ (by unfold peak; positivity)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < q+1 by positivity)
    rw [hh, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hu)
  let f (i : ℕ) : ℝ := if i < q then u+1+i else q*(s*(q+1)-u)
  have heq : ∀ i ∈ range q, f i = (u:ℝ)+1+i := fun i hi => ite_eq_left (mem_range.mp hi)
  have hq' : f q = q*(s*(q+1)-u) := ite_eq_right (lt_irrefl _)
  have hp : (∏ i ∈ range (q+1), f i) ≤ (q*(s+1/2))^(q+1) := by
    apply prod_bound (by positivity)
    · intro i _
      unfold f
      split <;> positivity
    · rw [sum_range_succ, sum_congr rfl heq, hq', ascSum]
      push_cast
      exact le_of_eq (by ring)
  rw [prod_range_succ, prod_congr rfl heq, hq', asc] at hp
  rw [peak, le_div_iff₀ (by positivity), Nat.factorial_succ]
  push_cast
  refine le_trans (le_of_eq ?_) hp
  linear_combination q*(q.factorial:ℝ)*hh

private lemma total_M (p w : ℕ) (s : ℝ) :
    (∑ j ∈ range w, M s p j) =
      s*((p+w+1).choose w:ℝ) - (p+w+1).choose (w+1) - s + (p+1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, ih, M, show p+w.succ+1=p+w+1+1 by omega,
      Nat.choose_succ_succ' (p+w+1), Nat.choose_succ_succ' (p+w+1)]
    push_cast
    ring

/-- Uniform colex deficit for integer codimension w+1. -/
theorem deficit {s : ℝ} (p w m : ℕ) (hs : 0 ≤ s) (he : s*(w+1) = p+1) (hp : 0 < p) :
    (m:ℝ) - s*K p m ≤ s-1 + ∑ j ∈ range w, peak s (j+1) := by
  have hk := capped_deficit hs w (p+m) p m (by linarith) (cap_bound m p hp)
  unfold E at hk
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sum_comm] at hk
  have ht : (∑ j ∈ range w, ∑ i ∈ range p, max (D s i j) 0) ≤
      ∑ j ∈ range w, (peak s (j+1) - M s p j) := by
    refine sum_le_sum fun j _ => ?_
    obtain ⟨u,hu⟩ := column s j p
    rw [hu]
    have hu' : M s u j ≤ peak s (j+1) := by
      simpa only [M, Nat.add_assoc] using peak_le hs u (j+1) (by omega)
    linarith only [hu']
  rw [sum_sub_distrib,total_M] at ht
  have hh : s*((p+w+1).choose w:ℝ) = (p+w+1).choose (w+1) := by
    have hj := Nat.choose_succ_right_eq (p+w+1) w
    rw [show p+w+1-w=p+1 by omega] at hj
    have hj' : ((p+w+1).choose (w+1):ℝ)*(w+1) = ((p+w+1).choose w:ℝ)*(p+1) := by
      exact_mod_cast hj
    apply mul_right_cancel₀ (by positivity : (w:ℝ)+1 ≠ 0)
    rw [hj', ← he]
    ring
  unfold K
  linarith only [hk,ht,hh]


private lemma margin (p w : ℕ) {a : ℝ} (h : w = 1 ∧ a = 3/10 ∧ 22 ≤ p ∨
    2 ≤ w ∧ w ≤ 5 ∧ a = 1/3 ∧ 13 ≤ p+w+1) :
    let s := ((p:ℝ)+1)/(w+1)
    s-1 + (∑ j ∈ range w, peak s (j+1)) ≤ a*(p+(w+1)).choose p := by
  dsimp only
  rw [Nat.choose_symm_add]
  have hc : ((p+(w+1)).choose (w+1):ℝ) =
      (∏ i ∈ range (w+1), (p+1+(i:ℝ)))/(w+1).factorial := by
    rw [asc, mul_div_cancel_left₀ _ (by positivity)]
  rw [hc]
  rcases h with ⟨rfl,rfl,hp⟩|⟨hw,hw',rfl,hp⟩
  · have hh : (22:ℝ) ≤ p := by exact_mod_cast hp
    obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hh
    rw [← he]
    norm_num [peak,sum_range_succ, prod_range_succ,Nat.factorial]
    linarith only [hx,sq_nonneg x]
  have hh : ((12-w:ℕ):ℝ) ≤ p := by exact_mod_cast (show 12-w ≤ p by omega)
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hh
  rw [← he]
  interval_cases w <;>
    norm_num [peak,sum_range_succ, prod_range_succ,Nat.factorial] <;>
    linarith only [hx, pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
      pow_nonneg hx 6]


private lemma finish_deficit {p l m n : ℕ} {r b a : ℝ} (hp : 2 ≤ p)
    (hi : (l = 2 ∧ a = 3/10 ∧ 22 ≤ p) ∨ (3 ≤ l ∧ l ≤ 6 ∧ a = 1/3 ∧ 13 ≤ p+l))
    (he : (m:ℝ) = b * (p+l).choose p)
    (hn : (p+1:ℝ)*n = r*(l*m)) (ha : a ≤ (1-r)*b) : n ≤ K p m := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by
    rcases hi with h|h <;> omega)
  let s := ((p:ℝ)+1)/(w+1)
  have hs : 0 < s := by unfold s; positivity
  have hh : s*(w+1) = p+1 := div_mul_cancel₀ _ (by positivity)
  have hx := margin p w (a:=a) (by
    rcases hi with ⟨h,h',h''⟩|⟨h,h',h'',h'''⟩
    · exact .inl ⟨by omega,h',h''⟩
    exact .inr ⟨by omega,by omega,h'',by omega⟩)
  have hy := (deficit p w m hs.le hh (by omega)).trans hx
  have hz := hy.trans (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [mul_assoc (1-r), ← he] at hz
  have hn' : s*n = r*m := by
    apply mul_right_cancel₀ (by positivity : (w:ℝ)+1 ≠ 0)
    push_cast at hn
    rw [mul_right_comm, hh, hn]
    ring
  have ht : (n:ℝ) ≤ K p m := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hn',hz]
  exact_mod_cast ht

private lemma finish_one {p m n : ℕ} {r : ℝ} (hp : 2 ≤ p)
    (hn : (p+1:ℝ)*n = r*m) (hr : r ≤ 1) : n ≤ K p m := by
  have hk := deficit p 0 m (by positivity : 0 ≤ (p:ℝ)+1) (by simp) (by omega)
  simp only [range_zero, sum_empty, add_zero, add_sub_cancel_right] at hk
  by_contra! h
  have hn' : (K p m:ℝ)+1 ≤ n := by exact_mod_cast (show K p m + 1 ≤ n from h)
  have hh := mul_le_mul_of_nonneg_left hn' (show (0:ℝ) ≤ p+1 by positivity)
  nlinarith [mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) m) hr]

/-- Quantitative Bell–Skandera bridge. The conclusion is either the
integer raising inequality itself or precisely the continuous threshold
of Section 2. There are no exceptional pairs or finite checks left. -/
theorem rank_bridge {p l m n : ℕ} {r b : ℝ} (hp : 2 ≤ p) (hl : 1 ≤ l)
    (h : Bounds p l r b) (he : (m:ℝ) = b * (p+l).choose p)
    (hn : (p+1:ℝ)*n = r*(l*m)) :
    n ≤ K p m ∨ T l (loss p) r p ≤ b := by
  by_cases hs : Small p l
  · exact finite hp hl hs h he hn
  rcases analytic hp hl hs h with ht|⟨rfl,hr⟩|⟨h₂,ha⟩|⟨h₃,h₆,ha⟩
  · exact .inr ht
  · left; apply finish_one hp _ hr; simpa using hn
  · unfold Small at hs
    exact .inl (finish_deficit hp (.inl ⟨h₂,rfl,by omega⟩) he hn ha)
  · unfold Small at hs
    exact .inl (finish_deficit hp (.inr ⟨h₃,h₆,rfl,by omega⟩) he hn ha)


/-- Generalized binomial (u+p choose p). -/
def rising (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | p+1 => rising u p * ((u+p+1)/(p+1))

lemma T_eq (l : ℕ) (δ r : ℝ) (p : ℕ) :
    T l δ r p * (p+l).choose p = rising (l*r+δ) p := by
  induction p with
  | zero => simp [T,rising]
  | succ p ih =>
    rw [T,rising, ← ih]
    apply mul_right_cancel₀ (by positivity : (p:ℝ)+1 ≠ 0)
    rw [mul_assoc _ (↑((p+1+l).choose (p+1)) : ℝ), choose_step]
    field_simp
    ring

private lemma rising_pos {u : ℝ} (hu : 0 ≤ u) (p : ℕ) : 0 < rising u p := by
  induction p with
  | zero => simp [rising]
  | succ p ih => rw [rising]; positivity

private lemma rising_lt {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    {p : ℕ} (hp : 0 < p) : rising u p < rising v p := by
  induction p, hp using Nat.le_induction with
  | base => simpa [rising] using huv
  | succ p _ ih =>
    rw [rising,rising]
    have := rising_pos (hu.trans huv.le) p
    gcongr
    exact (rising_pos hu _).le

/-- Rounding statement in Shing–Xie Theorem 3.1's equivalent form,
with their stronger rank-two estimate. No polynomial or degree data
enter this purely combinatorial statement. -/
def Rounding (p m : ℕ) : Prop :=
  (m:ℝ) ≤ rising ((p+1:ℝ)*K p m / m + loss p) p

lemma from_rounding {p l m n : ℕ} {r b : ℝ} (hp : 2 ≤ p) (hm : 0 < m)
    (hs : Rounding p m) (he : (m:ℝ) = b * (p+l).choose p)
    (hn : (p+1:ℝ)*n = r*(l*m)) (ht : T l (loss p) r p ≤ b) :
    n ≤ K p m := by
  have hh : rising (l*r + loss p) p ≤ m := by
    rw [← T_eq,he]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  by_contra! h
  have hv : (p+1:ℝ)*K p m/m < l*r := by
    rw [div_lt_iff₀ (by positivity)]
    calc
      _ < (p+1:ℝ)*n := by gcongr
      _ = _ := by rw [hn]; ring
  exact (not_lt.mpr (hh.trans hs)) (rising_lt (add_nonneg (by positivity) (loss_nonneg p))
    (by linarith) (by omega))

lemma K_one (m : ℕ) : K 1 m = m.choose 2 := by
  rw [K_eq (n:=m) (by decide) (by simp)]
  cases m with
  | zero => simp [capped]
  | succ m =>
    cases m <;> simp [capped,bin_eq]

/-- All rank comparisons for the stripped polynomial, conditional on
Newton, trace and the additive rounding estimate. Normalization
is specified just at the two ranks used. -/
theorem Data.raising {p l m n : ℕ} {c : ℕ → ℝ} {x : Fin (p+l) → ℝ}
    (h : Data (p+l) c x) (hp : 1 ≤ p) (hl : 1 ≤ l)
    (hm : (m:ℝ) = c p * (p+l).choose p)
    (hn : (n:ℝ) = c (p+1) * (p+l).choose (p+1))
    (hs : 2 ≤ p → Rounding p m) :
    n ≤ K p m := by
  have hd : p < p+l := by omega
  have hb := h.positive p hd.le
  let r := c (p+1)/c p
  have he : (p+1:ℝ)*n = r*(l*m) := by
    have hc := Nat.choose_succ_right_eq (p+l) p
    rw [Nat.add_sub_cancel_left] at hc
    have hc' : ((p+l).choose (p+1):ℝ)*(p+1) = ((p+l).choose p:ℝ)*l := by exact_mod_cast hc
    rw [hm, hn]
    unfold r
    field_simp
    linear_combination c (p+1)*hc'
  have ha := Nat.choose_pos (show p ≤ p+l by omega)
  have hm' : 0 < (m:ℝ) := by rw [hm]; positivity
  rcases eq_or_lt_of_le hp with h₁|hp'
  · subst p
    have hr : r ≤ c 1 := by
      have hh := h.newton 0 1 (by omega) hd
      rw [h.start,div_one] at hh
      exact hh
    simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one] at hm
    norm_num at he
    have hc : 1 ≤ c 1 := by linarith [h.trace]
    rw [K_one]
    have hkm := Nat.choose_succ_right_eq m 1
    rw [Nat.choose_one_right] at hkm
    have hk : (m.choose 2:ℝ)*2 = m*((m:ℝ)-1) := by
      have hm0 : 0 < m := by exact_mod_cast hm'
      have := congrArg (Nat.cast (R:=ℝ)) hkm
      rw [Nat.cast_mul,Nat.cast_mul, Nat.cast_sub (by omega)] at this
      norm_num at this
      exact this
    have hy : 2*(n:ℝ) ≤ m.choose 2*2 := by
      have ht : r*l ≤ m-1 := by nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) l)]
      nlinarith [mul_le_mul_of_nonneg_right ht hm'.le]
    exact_mod_cast (show (n:ℝ) ≤ m.choose 2 by linarith only [hy])
  · rcases rank_bridge hp' hl (h.balance hp' hl (r:=r) rfl) hm he with h'|ht
    · exact h'
    exact from_rounding hp' (by exact_mod_cast hm') (hs hp') hm he ht


/- Simultaneous realization of all ranks. No extremal direction of
Kruskal–Katona is needed: construct the initial segments directly. -/

/-- Initial segment of m p-sets on {0,…,N-1}, ordered by maximum
element, then recursively on the remaining elements. -/
def layer : ℕ → ℕ → ℕ → Finset (Finset ℕ)
  | 0, p, m => if p = 0 ∧ m ≠ 0 then {∅} else ∅
  | _+1, 0, m => if m ≠ 0 then {∅} else ∅
  | N+1, p+1, m =>
    if m < N.choose (p+1) then layer N (p+1) m else
    powersetCard (p+1) (range N) ∪
      (layer N p (m-N.choose (p+1))).image (insert N)

lemma layer_shape {N p m : ℕ} {S : Finset ℕ} (h : S ∈ layer N p m) :
    S ⊆ range N ∧ #S = p := by
  induction N generalizing p m S with
  | zero =>
    rw [layer] at h
    split at h
    · rename_i h₀
      rw [mem_singleton] at h
      simp [h,h₀.1]
    simp at h
  | succ N ih =>
    cases p with
    | zero =>
      rw [layer] at h
      split at h
      · rw [mem_singleton] at h; simp [h]
      simp at h
    | succ p =>
      rw [layer] at h
      have hr := range_mono (Nat.le_succ N)
      split at h
      · exact ⟨(ih h).1.trans hr,(ih h).2⟩
      rcases mem_union.mp h with h|h
      · exact ⟨(mem_powersetCard.mp h).1.trans hr,(mem_powersetCard.mp h).2⟩
      obtain ⟨A,hA,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := ih hA
      have hn : N ∉ A := fun hn => (lt_irrefl N) (mem_range.mp (ha hn))
      exact ⟨insert_subset (mem_range.mpr (by omega)) (ha.trans hr),
        by rw [card_insert_of_notMem hn, hb]⟩

private lemma fresh {N : ℕ} {A : Finset ℕ} (hA : A ⊆ range N) : N ∉ A :=
  fun hn => (lt_irrefl N) (mem_range.mp (hA hn))

private lemma insert_inj {N : ℕ} {F : Finset (Finset ℕ)}
    (h : ∀ A ∈ F, A ⊆ range N) : Set.InjOn (insert N) (F : Set (Finset ℕ)) := by
  intro A hA B hB he
  have he' := congrArg (fun S : Finset ℕ => S.erase N) he
  simpa only [erase_insert (fresh (h A hA)),erase_insert (fresh (h B hB))] using he'

private lemma apart {N : ℕ} {F G : Finset (Finset ℕ)}
    (h : ∀ A ∈ F, A ⊆ range N) : Disjoint F (G.image (insert N)) := by
  refine disjoint_left.mpr ?_
  intro A hA hB
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hB
  exact fresh (h _ hA) (mem_insert_self _ _)

lemma layer_card {N p m : ℕ} (h : m ≤ N.choose p) : #(layer N p m) = m := by
  induction N generalizing p m with
  | zero =>
    cases p with
    | zero =>
      simp at h
      interval_cases m <;> simp [layer]
    | succ p =>
      simp at h
      simp [h,layer]
  | succ N ih =>
    cases p with
    | zero =>
      simp at h
      interval_cases m <;> simp [layer]
    | succ p =>
      rw [layer]
      split
      · rename_i hs
        exact ih hs.le
      rename_i hs
      rw [Nat.choose_succ_succ'] at h
      rw [card_union_of_disjoint (apart (fun _ ha => (mem_powersetCard.mp ha).1)),
        card_powersetCard,card_range,
        card_image_of_injOn (insert_inj (fun _ ha => (layer_shape ha).1)),
        ih (by omega)]
      omega

@[simp] lemma layer_empty (N p : ℕ) : layer N p 0 = ∅ :=
  card_eq_zero.mp (layer_card (Nat.zero_le _))

private lemma layer_old {N p m : ℕ} (hm : m ≤ N.choose p) :
    layer (N+1) p m = layer N p m := by
  cases p with
  | zero => cases N <;> simp [layer]
  | succ p =>
    rw [layer]
    split
    · rfl
    rename_i h
    have hz : m = N.choose (p+1) := by omega
    rw [hz, Nat.sub_self, layer_empty, image_empty, union_empty]
    symm
    exact eq_of_subset_of_card_le (fun _ hS => mem_powersetCard.mpr (layer_shape hS))
      (by rw [card_powersetCard, card_range, layer_card le_rfl])

private lemma layer_erase {N p m n : ℕ} (h : n ≤ capped (N-1) p m)
    {A : Finset ℕ} (ha : A ∈ layer N (p+1) n) {i : ℕ} (hi : i ∈ A) :
    A.erase i ∈ layer N p m := by
  induction N generalizing p m n A with
  | zero => simp [layer] at ha
  | succ N ih =>
    cases p with
    | zero =>
      have hn : n = 0 := by cases N <;> simpa [capped] using h
      simp [hn] at ha
    | succ p =>
      cases N with
      | zero =>
        have hn : n = 0 := by simpa [capped] using h
        simp [hn] at ha
      | succ N =>
        rw [Nat.add_sub_cancel, capped, bin_eq, bin_eq] at h
        split at h
        · have : n = 0 := by omega
          simp [this] at ha
        split at h
        swap
        · rename_i hm
          have hn := h.trans (capped_upper _ _ _)
          rw [layer_old hn] at ha
          rw [layer_old (le_of_not_ge hm)]
          exact ih h ha hi
        rename_i hm
        rw [layer, ite_eq_right (not_lt.mpr hm)]
        have old : ∀ S ∈ layer (N+1) (p+2) n, ∀ j ∈ S,
            S.erase j ∈ powersetCard (p+1) (range (N+1)) := by
          intro S hS j hj
          obtain ⟨ht,hc⟩ := layer_shape hS
          exact mem_powersetCard.mpr ⟨(erase_subset j S).trans ht, by
            rw [card_erase_of_mem hj,hc]; omega⟩
        rw [layer] at ha
        split at ha
        · exact mem_union_left _ (old _ ha _ hi)
        rcases mem_union.mp ha with hA|hA
        · obtain ⟨ht,hc⟩ := mem_powersetCard.mp hA
          exact mem_union_left _ (mem_powersetCard.mpr ⟨(erase_subset _ _).trans ht, by
            rw [card_erase_of_mem hi,hc]; omega⟩)
        obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
        obtain ⟨ht,hc⟩ := layer_shape hB
        rcases mem_insert.mp hi with rfl|hj
        · rw [erase_insert (fresh ht)]
          exact mem_union_left _ (mem_powersetCard.mpr ⟨ht,hc⟩)
        rw [erase_insert_of_ne (show N+1 ≠ i by
          intro e; exact fresh ht (e.symm ▸ hj))]
        apply mem_union_right
        exact mem_image_of_mem _ (ih (m:=m-(N+1).choose (p+1)) (by
          rw [Nat.add_sub_cancel]; exact Nat.sub_le_iff_le_add'.mpr h) hB hj)


/-- Face counts by cardinality, including the empty face. -/
def Realizes (q : ℕ → ℕ) : Prop :=
  ∃ (N : ℕ) (F : Finset (Finset ℕ)), (∀ A ∈ F, A ⊆ range N) ∧
    (∀ A ∈ F, ∀ B ⊆ A, B ∈ F) ∧
    ∀ j, #{A ∈ F | #A = j} = q j

private lemma downward {F : Finset (Finset ℕ)}
    (h : ∀ A ∈ F, ∀ i ∈ A, A.erase i ∈ F) :
    ∀ A ∈ F, ∀ B ⊆ A, B ∈ F := by
  intro A hA B hB
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : B = A
    · exact he.symm ▸ hA
    obtain ⟨i,hi,hni⟩ := (ssubset_iff_of_subset hB).mp
      ⟨hB,fun h => he (Subset.antisymm hB h)⟩
    exact ih _ (erase_ssubset hi) (h A hA i hi) (subset_erase.mpr ⟨hB,hni⟩)

/-- Sufficiency of the integer raising tests, via colex initial segments. -/
theorem realizes_of_K {q : ℕ → ℕ} {d : ℕ} (h₀ : q 0 = 1)
    (ht : ∀ j, d < j → q j = 0)
    (h : ∀ p, 1 ≤ p → p < d → q (p+1) ≤ K p (q p)) : Realizes q := by
  let L := d + ∑ j ∈ range (d+1), q j
  let part (p : ℕ) := layer (L+1) p (q p)
  let F := (range (d+1)).biUnion part
  have room : ∀ p, 1 ≤ p → p ≤ d → q p < (L+1).choose p := by
    intro p hp hpd
    apply lt_of_lt_of_le (cap_bound (q p) p hp)
    apply Nat.choose_le_choose
    have hh := single_le_sum (f:=q) (s:=range (d+1)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le hpd))
    unfold L
    omega
  have hpart : ∀ p, {A ∈ F | #A = p} = part p := by
    intro p
    ext A
    constructor
    · intro ha
      obtain ⟨ha,hc⟩ := mem_filter.mp ha
      obtain ⟨j,hj,hA⟩ := mem_biUnion.mp ha
      have hj' : j = p := (layer_shape hA).2.symm.trans hc
      exact hj' ▸ hA
    intro ha
    have hpd : p ≤ d := by
      by_contra! hpd
      simp [part,ht p hpd] at ha
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, mem_range.mpr (by omega), ha⟩,(layer_shape ha).2⟩
  refine ⟨L+1,F,?_,downward ?_,?_⟩
  · intro A hA
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hA
    exact (layer_shape hp).1
  · intro A hA i hi
    obtain ⟨p,hp,ha⟩ := mem_biUnion.mp hA
    have hp' := mem_range.mp hp
    have hpos : 0 < p := (layer_shape ha).2 ▸ card_pos.mpr ⟨i,hi⟩
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    refine mem_biUnion.mpr ⟨p,mem_range.mpr (by omega),?_⟩
    by_cases hp : p = 0
    · subst p
      have he : A.erase i = ∅ := card_eq_zero.mp (by
        rw [card_erase_of_mem hi,(layer_shape ha).2])
      simp [part,layer,h₀,he]
    have hk := h p (by omega) (by omega)
    rw [K_eq (by omega) (room p (by omega) (by omega))] at hk
    exact layer_erase hk ha hi
  · intro j
    rw [hpart]
    apply layer_card
    by_cases hj : j = 0
    · simp [hj,h₀]
    by_cases hd : d < j
    · simp [ht j hd]
    exact (room j (by omega) (by omega)).le


/-- Multiplication of the face polynomial by (1+t). -/
def cone (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => q 0
  | j+1 => q (j+1) + q j

theorem Realizes.cone {q : ℕ → ℕ} (h : Realizes q) : Realizes (BellSkandera.cone q) := by
  obtain ⟨N,F,hN,hF,hc⟩ := h
  let G := F.image (insert N)
  have he : ∀ j, {A ∈ G | #A = j+1} = {A ∈ F | #A = j}.image (insert N) := by
    intro j
    ext A
    constructor
    · intro ha
      obtain ⟨ha,hk⟩ := mem_filter.mp ha
      obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
      rw [card_insert_of_notMem (fresh (hN S hs))] at hk
      exact mem_image.mpr ⟨S,mem_filter.mpr ⟨hs,by omega⟩,rfl⟩
    intro ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,hk⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_image_of_mem _ hs, by
      rw [card_insert_of_notMem (fresh (hN S hs)),hk]⟩
  refine ⟨N+1,F ∪ G,?_,?_,?_⟩
  · intro A hA
    rcases mem_union.mp hA with ha|ha
    · exact (hN A ha).trans (range_mono (Nat.le_succ N))
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    exact insert_subset (mem_range.mpr (by omega)) ((hN S hs).trans (range_mono (Nat.le_succ N)))
  · intro A ha B hb
    rcases mem_union.mp ha with ha|ha
    · exact mem_union_left _ (hF A ha B hb)
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    have hh := hF S hs (B.erase N) ((erase_subset_erase N hb).trans (erase_insert_subset N S))
    by_cases hn : N ∈ B
    · exact mem_union_right _ (mem_image.mpr ⟨_,hh,insert_erase hn⟩)
    rw [erase_eq_of_notMem hn] at hh
    exact mem_union_left _ hh
  intro j
  rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    (apart hN)), hc]
  cases j with
  | zero =>
    have hz : {A ∈ G | #A = 0} = ∅ := by
      refine eq_empty_of_forall_notMem fun A ha => ?_
      obtain ⟨ha,hk⟩ := mem_filter.mp ha
      obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
      rw [card_insert_of_notMem (fresh (hN S hs))] at hk
      omega
    rw [hz,card_empty,Nat.add_zero,BellSkandera.cone]
  | succ j =>
    rw [he,card_image_of_injOn (insert_inj (fun A hA => hN A (mem_filter.mp hA).1)),
      hc,BellSkandera.cone]


/- Newton's inequalities. Adding a factor (1+x t) amounts to a
degree-dependent weighted average of *normalized* coefficients. -/
def Newton (d : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → j < d → c (j+1) / c j ≤ c (i+1) / c i

private lemma convolve {d : ℕ} {u v : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hu : ∀ i, i ≤ d → 0 < u i) (hv : ∀ i, i ≤ d+1 → 0 < v i)
    (hn : Newton d u)
    (he : ∀ i : ℕ, i ≤ d+1 → ((d:ℝ)+1)*v i =
      (d+1-(i:ℝ))*u i + i*x*u (i-1)) : Newton (d+1) v := by
  have adj : ∀ k : ℕ, 1 ≤ k → k ≤ d → v (k+1)/v k ≤ v k / v (k-1) := by
    intro k hk hkd
    have hu₀ := hu (k-1) (by omega)
    have hu₁ := hu k hkd
    have hkd' : (k:ℝ) ≤ d := by exact_mod_cast hkd
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have L : u (k-1) * ((d+1-(k:ℝ))*u k + k*x*u (k-1) + (u k-x*u (k-1))) ≥
        ((d:ℝ)+1)*v (k-1)*u k := by
      rw [he _ (by omega), Nat.cast_sub hk, Nat.cast_one]
      by_cases h : k = 1
      · subst k; norm_num; exact le_of_eq (by ring)
      have hr := hn (k-1-1) (k-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel hk,Nat.sub_add_cancel (by omega : 1 ≤ k-1),
        div_le_div_iff₀ hu₀ (hu _ (by omega))] at hr
      have hh := mul_le_mul_of_nonneg_left hr (mul_nonneg (sub_nonneg.mpr hk') hx.le)
      linarith only [hh]
    have R : u k * ((d+1-(k:ℝ))*u k + k*x*u (k-1) - (u k-x*u (k-1))) ≥
        ((d:ℝ)+1)*v (k+1)*u (k-1) := by
      rw [he _ (by omega), Nat.add_sub_cancel]
      push_cast
      by_cases h : k = d
      · subst k; exact le_of_eq (by ring)
      have hr := hn (k-1) k (by omega) (by omega)
      rw [Nat.sub_add_cancel hk, div_le_div_iff₀ hu₁ hu₀] at hr
      linarith only [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hkd')]
    have hm := he k (by omega)
    rw [← hm] at L R
    have hp : 0 < ((d:ℝ)+1)*v (k-1)*u k :=
      mul_pos (mul_pos (by positivity) (hv _ (by omega))) hu₁
    have hf := mul_le_mul L R
      (show 0 ≤ ((d:ℝ)+1)*v (k+1)*u (k-1) from
        mul_nonneg (mul_nonneg (by positivity) (hv _ (by omega)).le) hu₀.le) (hp.le.trans L)
    rw [div_le_div_iff₀ (hv _ (by omega)) (hv _ (by omega))]
    apply le_of_mul_le_mul_left _ (show 0 < ((d:ℝ)+1)^2*u k*u (k-1) by positivity)
    linarith only [hf,mul_nonneg (mul_pos hu₀ hu₁).le (sq_nonneg (u k-x*u (k-1)))]
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    intro hj
    exact (adj (j+1) (by omega) (by omega)).trans (ih (by omega))


open Polynomial

def productQ {d : ℕ} (x : Fin d → ℝ) : ℝ[X] :=
  ∏ i, (1 + C (x i)*X)

def normalized (d : ℕ) (Q : ℝ[X]) (k : ℕ) : ℝ := Q.coeff k / d.choose k

private lemma mul_zero_coeff (P : ℝ[X]) (x : ℝ) :
    ((1+C x*X)*P).coeff 0 = P.coeff 0 := by
  rw [add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero]

private lemma mul_coeff (P : ℝ[X]) (x : ℝ) (i : ℕ) :
    ((1+C x*X)*P).coeff (i+1) = P.coeff (i+1) + x*P.coeff i := by
  rw [add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul]

private lemma normalized_eq {d : ℕ} {P : ℝ[X]} (hd : P.natDegree ≤ d) (k : ℕ) :
    normalized d P k * d.choose k = P.coeff k := by
  unfold normalized
  rcases le_or_gt k d with hk|hk
  · have := Nat.choose_pos hk
    exact div_mul_cancel₀ _ (by positivity)
  simp [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk)]

private lemma normalized_next {d : ℕ} {P : ℝ[X]} (hd : P.natDegree ≤ d)
    (x : ℝ) (k : ℕ) (hk : k ≤ d+1) :
    ((d:ℝ)+1)*normalized (d+1) ((1+C x*X)*P) k =
      (d+1-(k:ℝ))*normalized d P k + k*x*normalized d P (k-1) := by
  cases k with
  | zero => simp [normalized]
  | succ k =>
    have hp := Nat.choose_pos hk
    have hu := Nat.choose_mul_succ_eq d (k+1)
    have hu' : (d.choose (k+1):ℝ)*(d+1) = ((d+1).choose (k+1):ℝ)*(d+1-(k+1:ℝ)) := by
      have hh := congrArg (Nat.cast (R:=ℝ)) hu
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk] at hh
      push_cast at hh
      exact hh
    have hv : (d.choose k:ℝ)*(d+1) = ((d+1).choose (k+1):ℝ)*(k+1) := by
      have hh := Nat.choose_succ_right_eq (d+1) k
      have hh' := Nat.choose_mul_succ_eq d k
      exact_mod_cast hh'.trans hh.symm
    rw [Nat.add_sub_cancel]
    push_cast
    apply mul_right_cancel₀ (by positivity : (((d+1).choose (k+1)):ℝ) ≠ 0)
    rw [mul_assoc, show normalized (d+1) ((1+C x*X)*P) (k+1) *
        (d+1).choose (k+1) = ((1+C x*X)*P).coeff (k+1) from
        div_mul_cancel₀ _ (by positivity), mul_coeff,
      ← normalized_eq hd (k+1), ← normalized_eq hd k]
    linear_combination normalized d P (k+1)*hu' + x*normalized d P k*hv

private lemma productQ_next {d : ℕ} (x : Fin (d+1) → ℝ) :
    productQ x = (1+C (x 0)*X)*productQ (fun i : Fin d => x i.succ) := by
  unfold productQ
  rw [Fin.prod_univ_succ]

private lemma facts {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 < x i) :
    (productQ x).natDegree ≤ d ∧
    (productQ x).coeff 0 = 1 ∧
    (productQ x).coeff d = ∏ i, x i ∧
    (∀ i, i ≤ d → 0 < (productQ x).coeff i) ∧
    (∑ i, x i) = (productQ x).coeff 1 ∧
    2 * (productQ x).coeff 2 = ((productQ x).coeff 1)^2 - ∑ i, x i^2 := by
  induction d with
  | zero => simp [productQ,coeff_one]
  | succ d ih =>
    let y := fun i : Fin d => x i.succ
    obtain ⟨hd,h₀,ht,hp,ho,hw⟩ := ih y (fun i => hx _)
    have hz := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _))
    rw [productQ_next]
    change ((1+C (x 0)*X)*productQ y).natDegree ≤ d+1 ∧ _
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [mul_coeff,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : d < n+1)),
        coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : d < n)),mul_zero,add_zero]
    · rw [mul_zero_coeff,h₀]
    · rw [mul_coeff,hz,zero_add,ht,Fin.prod_univ_succ]
    · intro i hi
      cases i with
      | zero => rw [mul_zero_coeff,h₀]; norm_num
      | succ i =>
        rw [mul_coeff]
        apply add_pos_of_nonneg_of_pos _ (mul_pos (hx _) (hp i (by omega)))
        rcases lt_or_eq_of_le (show i ≤ d by omega) with h|rfl
        · exact (hp _ h).le
        exact hz.ge
    · rw [Fin.sum_univ_succ,mul_coeff,h₀,mul_one,← ho,add_comm]
    · rw [Fin.sum_univ_succ,mul_coeff,mul_coeff,h₀,mul_one]
      change 2*((productQ y).coeff 2 + x 0 * (productQ y).coeff 1) =
        ((productQ y).coeff 1 + x 0)^2 - ((x 0)^2 + ∑ i, y i ^ 2)
      linear_combination hw

theorem product_newton {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 < x i) :
    Newton d (normalized d (productQ x)) := by
  have pos : ∀ n : ℕ, ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      ∀ i, i ≤ n → 0 < normalized n (productQ z) i := by
    intro n z hz i hi
    have := Nat.choose_pos hi
    exact div_pos ((facts z hz).2.2.2.1 i hi) (by positivity)
  induction d with
  | zero => intro i j _ h; omega
  | succ d ih =>
    let y := fun i : Fin d => x i.succ
    have hy : ∀ i, 0 < y i := fun i => hx _
    apply convolve (hx 0) (pos d y hy) (pos _ x hx) (ih y hy)
    rw [productQ_next]
    exact normalized_next (facts y hy).1 _


private lemma peel {Q : ℝ[X]} {d : ℕ} (hd : Q.natDegree = d+1)
    (h₀ : Q.coeff 0 = 1) (hs : Q.Splits)
    (hh : ∀ t : ℝ, 0 ≤ t → Q.eval t ≠ 0) {a : ℝ} (ha : Q.eval a = 0) :
    0 < (-a)⁻¹ ∧ ∃ P : ℝ[X], Q = (1 + C ((-a)⁻¹)*X)*P ∧ P.natDegree = d ∧
      P.coeff 0 = 1 ∧ P.Splits ∧ (∀ t : ℝ, 0 ≤ t → P.eval t ≠ 0) := by
  have hn : Q ≠ 0 := by intro h; simp [h] at h₀
  have hna : 0 < -a := neg_pos.mpr (lt_of_not_ge (fun h => hh a h ha))
  obtain ⟨B,hB⟩ := (dvd_iff_isRoot.mpr ha : X - C a ∣ Q)
  let P := C (-a)*B
  have he : Q = (1+C ((-a)⁻¹)*X)*P := by
    have hc : C ((-a)⁻¹) * C (-a) = (1 : ℝ[X]) := by
      rw [← map_mul,inv_mul_cancel₀ hna.ne',map_one]
    rw [hB, show P=C (-a)*B by rfl, ← mul_assoc, add_mul,one_mul,
      mul_right_comm (C ((-a)⁻¹)),hc,one_mul,map_neg]
    ring
  refine ⟨inv_pos.mpr hna,P,he,?_,?_,hs.of_dvd hn (dvd_of_mul_left_eq _ he.symm),?_⟩
  · have hg : (X-C a)*B ≠ 0 := hB ▸ hn
    rw [hB, natDegree_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg),
      natDegree_X_sub_C] at hd
    unfold P
    rw [natDegree_C_mul hna.ne']
    omega
  · rwa [he,mul_zero_coeff] at h₀
  intro t ht ht'
  apply hh t ht
  rw [he,eval_mul,ht',mul_zero]

theorem factorization {Q : ℝ[X]} {d : ℕ} (hd : Q.natDegree = d)
    (h₀ : Q.coeff 0 = 1) (hs : Q.Splits)
    (hh : ∀ t : ℝ, 0 ≤ t → Q.eval t ≠ 0) :
    ∃ x : Fin d → ℝ, (∀ i, 0 < x i) ∧ Q = productQ x := by
  induction d generalizing Q with
  | zero =>
    exact ⟨fun _ => 1, fun _ => zero_lt_one,
      by simpa [productQ,h₀] using eq_C_of_natDegree_eq_zero hd⟩
  | succ d ih =>
    obtain ⟨a,ha⟩ := hs.exists_eval_eq_zero (by
      intro h; have h' : Q.natDegree = 0 := by simp [natDegree,h]
      omega)
    obtain ⟨hx,P,he,hp,hz,hs',hh'⟩ := peel hd h₀ hs hh ha
    obtain ⟨y,hy,rfl⟩ := ih hp hz hs' hh'
    let z : Fin (d+1) → ℝ := Fin.cons ((-a)⁻¹) y
    refine ⟨z,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => simpa [z] using hy i
    · rw [productQ_next]
      simpa only [z,Fin.cons_zero,Fin.cons_succ] using he

private lemma sign_sq {Q : ℝ[X]} {q : ℕ → ℕ} (he : ∀ i, Q.coeff i = q i)
    (h : Q.eval (-1) ≠ 0) : 1 ≤ (Q.eval (-1))^2 := by
  let z : ℤ := ∑ i ∈ range (Q.natDegree+1), (q i:ℤ)*(-1)^i
  have hz : Q.eval (-1) = (z:ℝ) := by
    rw [eval_eq_sum_range]
    simp [z,he]
  have hn : z ≠ 0 := by intro h₀; simp [hz,h₀] at h
  have hp : (0:ℤ) < z^2 := sq_pos_of_ne_zero hn
  rw [hz]
  exact_mod_cast (show (1:ℤ) ≤ z^2 by omega)


/-- The arithmetic input supplied by Siegel's trace theorem, in the
form of Shing–Xie Lemma 2.1 (for the stripped polynomial only). -/
def Trace : Prop :=
  ∀ P : ℝ[X], P.Splits → P.coeff 0 = 1 → (∀ j, ∃ m : ℕ, P.coeff j = m) →
    P.eval (-1) ≠ 0 → 3/2 * (P.natDegree:ℝ) ≤ P.coeff 1

private lemma unitless {c : ℕ → ℝ} {d : ℕ} (hd : 3 ≤ d)
    (hu : 2 ≤ c d) (hc : ∀ i, i ≤ d → 0 < c i)
    (hz : c 0 = 1) (hn : Newton d c) : 3/2 ≤ c (d-1) := by
  by_contra! h
  let r := c d / c (d-1)
  have hr : 4/3 ≤ r := by
    unfold r
    rw [le_div_iff₀ (hc _ (by omega))]
    linarith
  have he : r = c (d-1+1)/c (d-1) := by rw [Nat.sub_add_cancel (by omega)]
  have hs := support (show d-1 < d by omega) c hc hn he 0 (by omega)
  rw [hz,one_mul,pow_zero,mul_one] at hs
  have hm : (4/3:ℝ)^2 ≤ r^(d-1) := by
    exact (pow_le_pow_left₀ (by norm_num) hr 2).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  linarith

private lemma eval_ne {Q : ℝ[X]} {q : ℕ → ℕ} (h₀ : Q.coeff 0 = 1)
    (he : ∀ i, Q.coeff i = q i) (t : ℝ) (ht : 0 ≤ t) : Q.eval t ≠ 0 := by
  rw [eval_eq_sum_range]
  apply ne_of_gt
  apply sum_pos'
  · intro i _
    rw [he]
    positivity
  exact ⟨0,mem_range.mpr (by omega),by simp [h₀]⟩

private lemma coeff_two (d : ℕ) :
    2*(d.choose 2:ℝ) = d*((d:ℝ)-1) := by
  cases d with
  | zero => simp
  | succ d =>
    have h := Nat.choose_succ_right_eq (d+1) 1
    rw [Nat.add_sub_cancel,Nat.choose_one_right] at h
    have hh : ((d+1).choose 2:ℝ)*2 = (d+1:ℝ)*d := by exact_mod_cast h
    push_cast
    linarith only [hh]


private lemma linear_small (x : ℝ) : (1+C x*X).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))

private lemma split_product {d : ℕ} (x : Fin d → ℝ) : (productQ x).Splits := by
  exact Splits.prod fun i _ => Splits.of_natDegree_le_one (linear_small _)

private lemma reverse_info {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 < x i)
    (h : (productQ x).eval (-1) ≠ 0) :
    (productQ x).reverse.Splits ∧ (productQ x).reverse.eval (-1) ≠ 0 := by
  induction d with
  | zero =>
    simp only [productQ, Fintype.prod_empty]
    rw [← map_one (C : ℝ →+* ℝ[X]), reverse_C]
    exact ⟨Splits.of_natDegree_le_one (by simp), by simp⟩
  | succ d ih =>
    rw [productQ_next, eval_mul] at h
    obtain ⟨hs,hn⟩ := ih (fun i => x i.succ) (fun _ => hx _) (right_ne_zero_of_mul h)
    rw [productQ_next,reverse_mul_of_domain,eval_mul]
    refine ⟨(Splits.of_natDegree_le_one
      ((reverse_natDegree_le _).trans (linear_small _))).mul hs, mul_ne_zero ?_ hn⟩
    have hl := left_ne_zero_of_mul h
    have hd : (1+C (x 0)*X).natDegree = 1 := by
      apply natDegree_eq_of_le_of_coeff_ne_zero (linear_small _)
      simp [coeff_add,coeff_one,(hx 0).ne']
    rw [reverse,hd,reflect_add,reflect_one,reflect_C_mul,reflect_one_X]
    simp at hl ⊢
    intro he
    apply hl
    linarith

private lemma reverse_trace {d : ℕ} {q : ℕ → ℕ} (ht : Trace)
    {x : Fin d → ℝ} (hx : ∀ i, 0 < x i)
    (hd : (productQ x).natDegree = d) (he : ∀ i, (productQ x).coeff i = q i)
    (h : (productQ x).eval (-1) ≠ 0)
    (hh : (productQ x).coeff d = 1) (hd3 : 3 ≤ d) :
    3/2 ≤ normalized d (productQ x) (d-1) := by
  obtain ⟨hs,hn⟩ := reverse_info x hx h
  have hr : (productQ x).reverse.natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero ((reverse_natDegree_le _).trans hd.le)
    rw [coeff_reverse,hd,revAt_le le_rfl,Nat.sub_self,(facts x hx).2.1]
    exact one_ne_zero
  have hv := ht _ hs (by rw [coeff_reverse,hd,revAt_zero]; exact hh)
    (fun j => ⟨_,(coeff_reverse _ j).trans (he _)⟩) hn
  rw [hr,coeff_reverse,hd,revAt_le (by omega)] at hv
  have hd0 : 0 < d := by omega
  rw [normalized,Nat.choose_symm (by omega : 1 ≤ d),Nat.choose_one_right,
    le_div_iff₀ (by positivity)]
  exact hv


private lemma make_data {d : ℕ} {q : ℕ → ℕ} (ht : Trace) (hd0 : 0 < d)
    {x : Fin d → ℝ} (hx : ∀ i, 0 < x i)
    (hd : (productQ x).natDegree = d) (he : ∀ i, (productQ x).coeff i = q i)
    (h : (productQ x).eval (-1) ≠ 0) :
    Data d (normalized d (productQ x)) x := by
  let Q := productQ x
  let c := normalized d Q
  obtain ⟨hl,hz,hp,hpos,h₁,h₂⟩ := facts x hx
  have hc : ∀ i, i ≤ d → 0 < c i := by
    intro i hi
    have := Nat.choose_pos hi
    exact div_pos (hpos _ hi) (by positivity)
  have hc₀ : c 0 = 1 := by simp [c,normalized,Q,hz]
  have hcd : c d = (q d:ℝ) := by simp [c,normalized,Q,he]
  have hqd : 1 ≤ q d := by
    have hq : 0 < (q d:ℝ) := hcd ▸ hc d le_rfl
    exact_mod_cast hq
  have htop : 1 ≤ c d := hcd.symm ▸ (by exact_mod_cast hqd : (1:ℝ) ≤ q d)
  have hon : (d:ℝ)*c 1 = Q.coeff 1 := by
    simpa only [Nat.choose_one_right,mul_comm] using normalized_eq hl 1
  have hn := product_newton x hx
  have hin : ∀ j, ∃ m : ℕ, Q.coeff j = m := fun j => ⟨_,he j⟩
  have hs : Q.Splits := split_product x
  refine ⟨hc,hc₀,htop,fun i => (hx i).le,?_,?_,?_,h₁.trans hon.symm,?_,hn,?_,?_⟩
  · rw [← hp,he]; exact_mod_cast hqd
  · have hh := sign_sq he h
    simpa [productQ,eval_prod,sub_eq_add_neg] using hh
  · have hh := eval_eq_sum_range (p:=Q) (1:ℝ)
    rw [show Q.natDegree = d from hd] at hh
    simp only [one_pow,mul_one] at hh
    simp_rw [normalized_eq hl]
    simpa [Q,productQ,eval_prod] using hh
  · change (d:ℝ)*(d-1)*c 2 = (d*c 1)^2 - _
    rw [hon, ← coeff_two]
    have hh := normalized_eq hl 2
    change c 2 * d.choose 2 = Q.coeff 2 at hh
    rw [mul_assoc, mul_comm _ (c 2), hh]
    exact h₂
  · have hh := ht Q hs hz hin h
    rw [show Q.natDegree = d from hd,←hon] at hh
    have hd0 : 0 < (d:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hd0
    rw [mul_comm] at hh
    exact hh
  intro hd3
  rcases eq_or_lt_of_le hqd with hq|hq
  · have hh : Q.coeff d = 1 := by rw [he,←hq,Nat.cast_one]
    exact reverse_trace ht hx hd he h hh hd3
  have hu : 2 ≤ c d := by rw [hcd]; exact_mod_cast (show 2 ≤ q d by omega)
  exact unitless hd3 hu hc hc₀ hn


/- An auxiliary-polynomial proof of Trace. The quadratic factor
corresponds to pairs with trace exactly 3. -/
private def aux (x : ℝ) : ℝ := x^2-3*x+1

private lemma log_cut {b z : ℝ} (hb : 0 < b) (hz : 0 < 1+z/128)
    (he : b ≤ (1+z/128)^128) : Real.log b ≤ z := by
  have hh := Real.log_le_log hb he
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith [Real.log_le_sub_one_of_pos hz]

private lemma log_three {x t f a b c u v z : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hf : 0 < f)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) (he : f ≤ c*u*v)
    (hz : Real.log (a^2*b^3*c) ≤ z) :
    2*Real.log x + 3*Real.log t + Real.log f ≤
      z + 2*(x/a-1) + 3*(t/b-1) + (u-1) + (v-1) := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx ha)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos ht hb)
  have h₃ := Real.log_le_log hf he
  rw [Real.log_div hx.ne' ha.ne'] at h₁
  rw [Real.log_div ht.ne' hb.ne'] at h₂
  rw [Real.log_mul (by positivity) hv.ne', Real.log_mul hc.ne' hu.ne'] at h₃
  rw [Real.log_mul (by positivity) hc.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at hz
  norm_num at hz
  linarith [Real.log_le_sub_one_of_pos hu,Real.log_le_sub_one_of_pos hv]

private lemma auxiliary {x : ℝ} (hx : 0 < x) (ht : 1-x ≠ 0) (hf : aux x ≠ 0) :
    2*Real.log x + 3*Real.log (1-x) + Real.log (aux x) ≤ 10/3*x-5 := by
  rw [← Real.log_abs (1-x),← Real.log_abs (aux x)]
  have ht' := abs_pos.mpr ht
  have hf' := abs_pos.mpr hf
  unfold aux at hf hf' ⊢
  rcases lt_or_gt_of_ne ht with h|h
  · rw [abs_of_neg h] at ht' ⊢
    rcases lt_or_gt_of_ne hf with hf|hf
    · rw [abs_of_neg hf] at hf' ⊢
      let u := 1 - 360/419*(x-39/20)
      have hu : 0 < u := by unfold u; nlinarith [sq_nonneg (x-3)]
      refine le_trans (log_three (a:=39/20) (b:=19/20) (c:=419/400) (z:=13/10)
        hx ht' hf' (by norm_num) (by norm_num) (by norm_num) hu zero_lt_one
        (by unfold u; nlinarith [sq_nonneg (x-39/20)]) (log_cut (by norm_num)
          (by norm_num) (by norm_num))) ?_
      unfold u
      linarith
    · rw [abs_of_pos hf] at hf' ⊢
      let u := 1 + 780/1021*(x-69/20)
      have hu : 0 < u := by
        have hx' : 5/2 < x := by nlinarith
        unfold u; linarith
      refine le_trans (log_three (a:=69/20) (b:=49/20) (c:=1021/400) (z:=63/10)
        hx ht' hf' (by norm_num) (by norm_num) (by norm_num) hu hu
        (by unfold u; nlinarith [sq_nonneg (x-69/20)]) (log_cut (by norm_num)
          (by norm_num) (by norm_num))) ?_
      unfold u
      linarith
  · rw [abs_of_pos h] at ht' ⊢
    rcases lt_or_gt_of_ne hf with hf|hf
    · rw [abs_of_neg hf] at hf' ⊢
      let u := 1 + 435/71*(x-8/15)
      have hu : 0 < u := by unfold u; nlinarith [sq_nonneg (x-8/15)]
      refine le_trans (log_three (a:=8/15) (b:=7/15) (c:=71/225) (z:=-4)
        hx ht' hf' (by norm_num) (by norm_num) (by norm_num) hu zero_lt_one
        (by unfold u; nlinarith [sq_nonneg (x-8/15)]) (log_cut (by norm_num)
          (by norm_num) (by norm_num))) ?_
      unfold u
      linarith
    · rw [abs_of_pos hf] at hf' ⊢
      let u := 1 - 48/19*(x-1/6)
      have hu : 0 < u := by
        have hx' : x < 1/2 := by nlinarith
        unfold u; linarith
      refine le_trans (log_three (a:=1/6) (b:=5/6) (c:=19/36) (z:=-23/5)
        hx ht' hf' (by norm_num) (by norm_num) (by norm_num) hu hu
        (by unfold u; nlinarith [sq_nonneg (x-1/6)]) (log_cut (by norm_num)
          (by norm_num) (by norm_num))) ?_
      unfold u
      linarith


private def quad (t : ℝ) : Prop := t^2 + 3*t + 1 = 0

private lemma quadratic_pair :
    ∃ a b : ℝ, quad a ∧ quad b ∧ a+b = -3 ∧ a*b = 1 ∧ a ≠ b := by
  let z := Real.sqrt 5
  have hz : z^2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨(-3+z)/2,(-3-z)/2,?_,?_,?_,?_,?_⟩
  · unfold quad; nlinarith
  · unfold quad; nlinarith
  · ring
  · nlinarith
  · intro h
    have hh : z = 0 := by linarith
    rw [hh] at hz
    norm_num at hz

private lemma linear_eval {P : ℝ[X]} {q : ℕ → ℕ} (he : ∀ i, P.coeff i = q i) :
    ∃ A B : ℤ, ∀ x, quad x → P.eval x = A*x + B := by
  have pow : ∀ i : ℕ, ∃ A B : ℤ, ∀ x, quad x → x^i = A*x + B := by
    intro i
    induction i with
    | zero => exact ⟨0,1,fun x _ => by simp⟩
    | succ i ih =>
      obtain ⟨A,B,h⟩ := ih
      refine ⟨B-3*A,-A,?_⟩
      intro x hx
      rw [pow_succ,h x hx]
      push_cast
      unfold quad at hx
      linear_combination A*hx
  have ho : ∀ n : ℕ, ∃ A B : ℤ, ∀ x, quad x →
      (∑ i ∈ range n, (q i:ℝ)*x^i) = A*x+B := by
    intro n
    induction n with
    | zero => exact ⟨0,0,fun _ _ => by simp⟩
    | succ i ih =>
      obtain ⟨A,B,h⟩ := ih
      obtain ⟨C,D,hp⟩ := pow i
      refine ⟨A+q i*C,B+q i*D,?_⟩
      intro x hx
      rw [sum_range_succ, h x hx, hp x hx]
      push_cast
      ring
  obtain ⟨A,B,h⟩ := ho (P.natDegree+1)
  exact ⟨A,B,fun x hx => by simpa [he,eval_eq_sum_range] using h x hx⟩

private lemma log_ge {d : ℕ} {f : Fin d → ℝ} (h : 1 ≤ (∏ i, f i)^2) :
    (∀ i, f i ≠ 0) ∧ 0 ≤ ∑ i, Real.log (f i) := by
  have hn : ∀ i, f i ≠ 0 := by
    intro i he
    rw [prod_eq_zero (mem_univ i) he] at h
    norm_num at h
  have hl := Real.log_nonneg h
  rw [Real.log_pow, Real.log_prod (fun i _ => hn i)] at hl
  norm_num at hl
  exact ⟨hn,by linarith⟩

private lemma trace_regular {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 < x i)
    (ht : 1 ≤ ∏ i, x i) (hs : 1 ≤ (∏ i, (1-x i))^2)
    (hr : 1 ≤ (∏ i, aux (x i))^2) : 3/2*(d:ℝ) ≤ ∑ i, x i := by
  obtain ⟨h₁,h₂⟩ := log_ge hs
  obtain ⟨h₃,h₄⟩ := log_ge hr
  have h₅ := Real.log_nonneg ht
  rw [Real.log_prod fun i _ => (hx i).ne'] at h₅
  have he := sum_le_sum (s:=univ) fun i _ => auxiliary (hx i) (h₁ i) (h₃ i)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul] at he
  linarith


private lemma pell {A B : ℤ} (h : A^2-3*A*B+B^2=0) : A=0 ∧ B=0 := by
  by_cases ha : A=0
  · subst A
    simp at h
    exact ⟨rfl,h⟩
  have h5 : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (p:=5) (by decide)
  have he : (Real.sqrt 5*A)^2 = (((2*B-3*A:ℤ):ℝ))^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    have hh : (A:ℝ)^2-3*A*B+B^2=0 := by exact_mod_cast h
    linear_combination -4*hh
  exfalso
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact (h5.mul_intCast ha).ne_int _ h
  exact (h5.mul_intCast ha).ne_int (-(2*B-3*A)) (by rw [Int.cast_neg,h])

private lemma dichotomy {d : ℕ} {x : Fin d → ℝ} {q : ℕ → ℕ}
    (he : ∀ i, (productQ x).coeff i = q i) :
    1 ≤ (∏ i, aux (x i))^2 ∨
    (∀ a, quad a → (productQ x).eval a = 0) := by
  obtain ⟨a,b,ha,hb,hs,hp,_⟩ := quadratic_pair
  obtain ⟨A,B,h⟩ := linear_eval he
  let z := A^2 - 3*A*B+B^2
  by_cases hz : z = 0
  · right
    obtain ⟨rfl,rfl⟩ := pell hz
    intro t ht
    simp [h t ht]
  left
  have he' : (∏ i, aux (x i)) = (z:ℝ) := by
    calc
      _ = (productQ x).eval a * (productQ x).eval b := by
        simp only [productQ,eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X,
          ← prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        unfold aux
        linear_combination -(x i)*hs - (x i)^2*hp
      _ = _ := by
        rw [h a ha,h b hb]
        unfold z
        push_cast
        linear_combination (A:ℝ)*B*hs + (A:ℝ)^2*hp
  rw [he']
  exact_mod_cast (show 1 ≤ z^2 from sq_pos_of_ne_zero hz)


private lemma peel_two {Q : ℝ[X]} {d : ℕ} (hd : Q.natDegree = d+1)
    (h₀ : Q.coeff 0 = 1) (hs : Q.Splits)
    (hh : ∀ t : ℝ, 0 ≤ t → Q.eval t ≠ 0) (hr : ∀ a, quad a → Q.eval a = 0) :
    ∃ (e : ℕ) (R : ℝ[X]), d = e+1 ∧ R.natDegree = e ∧ R.coeff 0 = 1 ∧
      R.Splits ∧ (∀ t : ℝ, 0 ≤ t → R.eval t ≠ 0) ∧
      Q = (1 + C 3*X + X*X)*R := by
  obtain ⟨a,b,ha,hb,hadd,hmul,hne⟩ := quadratic_pair
  obtain ⟨_,P,he,hp,hz,hps,hpn⟩ := peel hd h₀ hs hh (hr a ha)
  have ea : (-a)⁻¹ = -b := inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg,hmul])
  have eb : (-b)⁻¹ = -a := inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg,mul_comm,hmul])
  have hroot := hr b hb
  rw [he,eval_mul] at hroot
  have hn : P.eval b = 0 := by
    refine (mul_eq_zero.mp hroot).resolve_left ?_
    simp only [eval_add,eval_one,eval_mul,eval_C,eval_X,ea]
    intro h
    apply hne
    apply mul_right_cancel₀ (right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero : a*b ≠ 0) : b ≠ 0)
    nlinarith
  cases d with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero hp,eval_C,hz] at hn
    norm_num at hn
  | succ e =>
    obtain ⟨_,R,hf,hR,hR₀,hRs,hRn⟩ := peel hp hz hps hpn hn
    refine ⟨e,R,rfl,hR,hR₀,hRs,hRn,?_⟩
    rw [he,hf,ea,eb, ← mul_assoc]
    have hu : C (-b) + C (-a) = (C 3:ℝ[X]) := by rw [← map_add]; congr 1; linarith
    have hv : C (-b)*C (-a) = (1:ℝ[X]) := by rw [← map_mul,neg_mul_neg,mul_comm,hmul,map_one]
    rw [← hu]
    linear_combination X^2*R*hv


private lemma quad_coeff (R : ℝ[X]) (k : ℕ) :
    ((1+C 3*X + X*X)*R).coeff (k+2) =
      R.coeff (k+2) + 3*R.coeff (k+1) + R.coeff k := by
  rw [add_mul,coeff_add,mul_coeff, mul_assoc X,coeff_X_mul, coeff_X_mul]

private lemma first_coeff {R : ℝ[X]} (h : R.coeff 0 = 1) :
    ((1+C 3*X + X*X)*R).coeff 1 = R.coeff 1 + 3 := by
  rw [add_mul,coeff_add,mul_coeff,mul_assoc X,coeff_X_mul,coeff_X_mul_zero,h,mul_one,add_zero]

private lemma lift_nat {x : ℝ} {a b : ℕ} (hx : 0 ≤ x) (h : x + a = b) :
    ∃ n : ℕ, x = n := by
  have hh : a ≤ b := by exact_mod_cast (show (a:ℝ) ≤ b by linarith)
  exact ⟨b-a, by rw [Nat.cast_sub hh]; linarith⟩

private lemma integral_two {R : ℝ[X]} {q : ℕ → ℕ}
    (h₀ : R.coeff 0 = 1)
    (he : ∀ i, ((1+C 3*X + X*X)*R).coeff i = (q i:ℝ))
    (hn : ∀ i, 0 ≤ R.coeff i) : ∀ i, ∃ n : ℕ, R.coeff i = n := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact ⟨1,by simpa using h₀⟩
    | 1 =>
      have hh := he 1
      rw [first_coeff h₀] at hh
      exact lift_nat (a:=3) (b:=q 1) (hn 1) (by simpa using hh)
    | k+2 =>
      obtain ⟨a,ha⟩ := ih (k+1) (by omega)
      obtain ⟨b,hb⟩ := ih k (by omega)
      have hh := he (k+2)
      rw [quad_coeff,ha,hb,add_assoc] at hh
      exact lift_nat (a:=3*a+b) (b:=q (k+2)) (hn _) (by push_cast; exact hh)

private lemma nonneg_coeff {P : ℝ[X]} {d : ℕ} (hd : P.natDegree = d)
    (h₀ : P.coeff 0 = 1) (hs : P.Splits)
    (hh : ∀ t : ℝ, 0 ≤ t → P.eval t ≠ 0) : ∀ i, 0 ≤ P.coeff i := by
  obtain ⟨x,hx,rfl⟩ := factorization hd h₀ hs hh
  intro i
  rcases le_or_gt i d with hi|hi
  · exact ((facts x hx).2.2.2.1 i hi).le
  exact (coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)).ge

/-- Elementary replacement for the trace theorem input in this problem. -/
theorem trace_bound : Trace := by
  intro Q hs h₀ he h
  generalize hd : Q.natDegree = d
  induction d using Nat.strong_induction_on generalizing Q with
  | h d ih =>
    choose q hq using he
    have hh := eval_ne h₀ hq
    cases d with
    | zero =>
      rw [hq]
      simp
    | succ d =>
      obtain ⟨x,hx,rfl⟩ := factorization hd h₀ hs hh
      rcases dichotomy hq with hreg|hbad
      · obtain ⟨_,_,hp,hpos,ho,_⟩ := facts x hx
        have ht : 1 ≤ ∏ i, x i := by
          have hp' := hpos _ le_rfl
          rw [← hp, hq]
          rw [hq] at hp'
          have hq' : 0 < q (d+1) := by exact_mod_cast hp'
          exact_mod_cast (show 1 ≤ q (d+1) from hq')
        have hz : 1 ≤ (∏ i, (1-x i))^2 := by
          have hh' := sign_sq hq h
          simpa [productQ,eval_prod,sub_eq_add_neg] using hh'
        exact (trace_regular hx ht hz hreg).trans (ho.le)
      obtain ⟨e,R,rfl,hR,hR₀,hRs,hRn,hQ⟩ := peel_two hd h₀ hs hh hbad
      rw [hQ] at hq h ⊢
      have hi := integral_two hR₀ hq (nonneg_coeff hR hR₀ hRs hRn)
      rw [eval_mul] at h
      have hu := ih e (by omega) R hRs hR₀ hi (right_ne_zero_of_mul h) hR
      rw [first_coeff hR₀]
      push_cast
      linarith


private lemma quotient_integral {P : ℝ[X]} {q : ℕ → ℕ}
    (h : ∀ i, ((1+C 1*X)*P).coeff i = (q i:ℝ))
    (hp : ∀ i, 0 ≤ P.coeff i) :
    ∃ b : ℕ → ℕ, (∀ i, P.coeff i = b i) ∧ q = cone b := by
  have hh : ∀ i, ∃ n : ℕ, P.coeff i = n := by
    intro i
    induction i with
    | zero => exact ⟨q 0, by simpa only [mul_zero_coeff] using h 0⟩
    | succ i ih =>
      obtain ⟨n,hn⟩ := ih
      have hk := h (i+1)
      rw [mul_coeff,one_mul,hn] at hk
      have hn' : n ≤ q (i+1) := by
        exact_mod_cast (show (n:ℝ) ≤ q (i+1) by linarith [hp (i+1)])
      exact ⟨q (i+1)-n,by rw [Nat.cast_sub hn']; linarith⟩
  choose b hb using hh
  refine ⟨b,hb,?_⟩
  funext i
  cases i with
  | zero =>
    have hh := h 0
    rw [mul_zero_coeff, hb] at hh
    exact Nat.cast_injective (R:=ℝ) hh.symm
  | succ i =>
    have hh := h (i+1)
    rw [mul_coeff,one_mul,hb,hb] at hh
    rw [cone]
    exact_mod_cast hh.symm

/-- All degrees, with the additive rounding statement as sole input.
`Splits` is over the reals. The conclusion counts the faces of
*every* size, including zero, of one finite downward-closed family. -/
theorem bell_skandera_of_rounding
    (hsx : ∀ p m, 2 ≤ p → 0 < m → Rounding p m)
    (Q : ℝ[X]) (q : ℕ → ℕ) (h₀ : Q.coeff 0 = 1)
    (he : ∀ i, Q.coeff i = q i) (hs : Q.Splits) : Realizes q := by
  generalize hd : Q.natDegree = d
  induction d generalizing Q q with
  | zero =>
    apply realizes_of_K (d:=0)
    · exact_mod_cast (he 0).symm.trans h₀
    · intro j hj
      have hz := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj)
      exact_mod_cast (he j).symm.trans hz
    · intro p _ h; omega
  | succ d ih =>
    by_cases h : Q.eval (-1) = 0
    · obtain ⟨_,P,hP,hpd,hpz,hps,hpn⟩ := peel hd h₀ hs (eval_ne h₀ he) h
      rw [neg_neg,inv_one] at hP
      have hp := nonneg_coeff hpd hpz hps hpn
      rw [hP] at he
      obtain ⟨b,hb,rfl⟩ := quotient_integral he hp
      exact (ih P b hpz hb hps hpd).cone
    obtain ⟨x,hx,rfl⟩ := factorization hd h₀ hs (eval_ne h₀ he)
    have hu := make_data trace_bound (by omega) hx hd he h
    apply realizes_of_K (d:=d+1)
    · exact_mod_cast (he 0).symm.trans h₀
    · intro j hj
      have hz := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj)
      exact_mod_cast (he j).symm.trans hz
    intro p hp hpd
    have hm : 0 < (q p:ℝ) := by
      rw [← he]
      exact (facts x hx).2.2.2.1 _ hpd.le
    have h₁ : ∀ i, (q i:ℝ) = normalized (d+1) (productQ x) i * (d+1).choose i :=
      fun i => (he i).symm.trans (normalized_eq hd.le i).symm
    have aux : ∀ e : ℕ, ∀ z : Fin e → ℝ, p < e → Data e (normalized e (productQ z)) z →
        (∀ i, (q i:ℝ) = normalized e (productQ z) i * e.choose i) → q (p+1) ≤ K p (q p) := by
      intro e z hpe hz heq
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hpe.le
      exact hz.raising hp (by omega) (heq p) (heq (p+1))
        (fun hp' => hsx _ _ hp' (by exact_mod_cast hm))
    exact aux _ x hpd hu h₁


/- Formalization of the additive rounding estimate of Shing–Xie,
Theorem 3.1. We use an algebraic chord bound, and the same transposed
digit sums as in the small-codimension argument. -/

private lemma K_zero (p : ℕ) : K p 0 = 0 := by
  cases p <;> simp [K,capped]

private lemma K_step {p a r : ℕ} (hp : 0 < p) (ha : p ≤ a)
    (hr : r < a.choose (p-1)) :
    K p (a.choose p + r) = a.choose (p+1) + K (p-1) r := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  simp only [Nat.succ_sub_one] at hr ⊢
  simp only [Nat.succ_eq_add_one] at hr ha ⊢
  have hh : (a+1).choose (p+1) + r < (a+1+1).choose (p+1) := by
    rw [Nat.choose_succ_succ' (a+1)]
    omega
  have hn := Nat.choose_pos ha
  rw [K_eq (by omega) hh,capped,bin_eq,bin_eq,ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]
  cases p with
  | zero =>
    simp at hr
    cases a <;> simp [hr,capped,K]
  | succ p => rw [K_eq (by omega) hr]

private lemma decomp {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    ∃ k r : ℕ, m = (p+k).choose p + r ∧ r < (p+k).choose (p-1) := by
  have h : ∃ k, m < (p+k+1).choose p := ⟨m,cap_bound _ _ hp⟩
  let k := Nat.find h
  have ha : (p+k).choose p ≤ m := by
    have hu : ∀ j, j < k → (p+j+1).choose p ≤ m := fun j hj =>
      le_of_not_gt (Nat.find_min h hj)
    cases hk : k with
    | zero => simpa
    | succ k => exact hu k (by rw [hk]; omega)
  have he : m < (p+k+1).choose p := Nat.find_spec h
  rw [Nat.choose_succ_left _ _ hp] at he
  exact ⟨k,m-(p+k).choose p, by omega, by omega⟩

private lemma rising_nat (k p : ℕ) : rising k p = ((p+k).choose p:ℝ) := by
  induction p with
  | zero => simp [rising]
  | succ p ih =>
    rw [rising,ih,← mul_div_assoc,div_eq_iff (by positivity)]
    rw [choose_step,add_comm (k:ℝ)]

private lemma rise_mono {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (p : ℕ) :
    rising u p ≤ rising v p := by
  rcases hv.eq_or_lt with rfl|h
  · exact le_rfl
  cases p with
  | zero => simp [rising]
  | succ p => exact (rising_lt hu h (by omega)).le

/-- Rational bound for the chord: after dividing by A(z)=rising(k+z,p)
we get 1−A(0)/A(z) ≥ pz/(k+p+z). -/
private lemma chord {k z : ℝ} (hk : 0 ≤ k) (hz : 0 ≤ z)
    (hz' : z ≤ 1) (p : ℕ) :
    rising k p*(k+p+z) ≤ rising (k+z) p*(k+p+z-p*z) := by
  induction p with
  | zero => simp [rising]
  | succ p ih =>
    have hh : rising k p*(k+p+1) ≤ rising (k+z) p*(k+p+1-p*z) := by
      linarith only [ih,mul_nonneg (sub_nonneg.mpr (rise_mono hk
        (show k ≤ k+z by linarith) p)) (sub_nonneg.mpr hz')]
    rw [rising,rising]
    push_cast
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ k+p+1+z by positivity)]

private lemma chord_apply {k p : ℕ} {m r z : ℝ} (hp : 0 < p)
    (hm : 0 < m) (hr : 0 ≤ r) (he : m = (p+k).choose p + r)
    (hmax : m ≤ ((p+k+1).choose p:ℝ))
    (h : (p+k+1:ℝ)*r ≤ p*m*z) : m ≤ rising (k+z) p := by
  rcases le_total 1 z with hz|hz
  · have hh := rise_mono (Nat.cast_nonneg (α:=ℝ) (k+1))
      (show ((k+1:ℕ):ℝ) ≤ k+z by push_cast; linarith) p
    rw [rising_nat,← Nat.add_assoc] at hh
    exact hmax.trans hh
  have hz0 : 0 ≤ z := nonneg_of_mul_nonneg_right
    ((show 0 ≤ (p+k+1:ℝ)*r by positivity).trans h) (by positivity)
  have ht := chord (Nat.cast_nonneg (α:=ℝ) k) hz0 hz p
  rw [rising_nat] at ht
  have hp' : (0:ℝ) < p := by positivity
  have hv : 0 < (k+p+z-p*z:ℝ) := by
    have hk : (0:ℝ) ≤ k := by positivity
    rcases hz0.eq_or_lt with h'|h'
    · rw [← h']; simpa using add_pos_of_nonneg_of_pos hk hp'
    nlinarith
  apply le_of_mul_le_mul_right _ hv
  refine le_trans ?_ ht
  linear_combination h + (k+p+z)*he + mul_nonneg hr (sub_nonneg.mpr hz)


/-- Weighted arithmetic-geometric inequality with one term distinguished. -/
private lemma one_distinct {a b t : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (h : n*a + b ≤ (n+1)*t) : a^n*b ≤ t^(n+1) := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) hb.ne', Real.log_pow,Real.log_pow]
  push_cast
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha ht)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb ht)
  rw [Real.log_div ha.ne' ht.ne'] at h₁
  rw [Real.log_div hb.ne' ht.ne'] at h₂
  have h₃ : n*(a/t) + b/t ≤ n+1 := by rw [← mul_div_assoc,← add_div]; exact (div_le_iff₀ ht).mpr h
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) n),h₂,h₃]

private lemma shrink {n : ℕ} (hn : 3 ≤ n) : ((n:ℝ)/(n+1))^n ≤ 27/64 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 0 < n := by omega
    have hh := one_distinct (n:=n) (a:=(n+1:ℝ)/n) (b:=1)
      (t:=((n+1:ℝ)+1)/(n+1)) (by positivity) (by positivity) (by positivity)
      (by field_simp; linarith)
    rw [mul_one] at hh
    have hv := one_div_le_one_div_of_le (by positivity) hh
    simp only [one_div, ← inv_pow,inv_div] at hv
    push_cast
    exact hv.trans ih

private lemma max_power {n : ℕ} (hn : 0 < n) {a z : ℝ}
    (ha : 0 < a) (hz : 0 < z) (hl : z < a) :
    (n+1:ℝ)*(a-z)*z^n ≤ ((n:ℝ)/(n+1))^n * a^(n+1) := by
  have he := one_distinct (n:=n) hz (mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr hl))
    (show 0 < (n:ℝ)/(n+1)*a by positivity) (by field_simp; linarith)
  rw [mul_pow,pow_succ ((n:ℝ)/(n+1)), mul_right_comm, mul_assoc,
    ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ)<n)
  linarith only [he]

private lemma small_increase {a : ℝ} {p : ℕ} (ha : 0 ≤ a)
    (h : p*a ≤ 1/10) : (1+a)^p ≤ 10/9 := by
  have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -(a/(1+a)) by
    rw [le_neg,div_le_iff₀ (by positivity)]; linarith) p
  rw [show (1:ℝ)+ -(a/(1+a)) = 1/(1+a) by field_simp; ring,
    div_pow,one_pow] at hh
  have ht : a/(1+a) ≤ a := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hv : 9/10 ≤ 1/(1+a)^p := by
    linarith only [hh,h,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) p)]
  rw [le_div_iff₀ (by positivity)] at hv
  linarith

private lemma ratio_prod {a u : ℝ} (n : ℕ) (hu : 0 ≤ u) (ha : u ≤ a) (ha' : 0 < a+n) :
    rising u n ≤ rising a n * ((u+n)/(a+n))^n := by
  have hlo := hu.trans ha
  have aux : ∀ i : ℕ, i ≤ n →
      rising u i ≤ rising a i * ((u+n)/(a+n))^i := by
    intro i hi
    induction i with
    | zero => simp [rising]
    | succ i ih =>
      rw [rising,rising,pow_succ, mul_mul_mul_comm (rising a i)]
      apply mul_le_mul (ih (by omega)) _ (by positivity)
        (mul_nonneg (rising_pos hlo i).le (by positivity))
      have hi' : (i+1:ℝ) ≤ n := by exact_mod_cast hi
      rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha)
        (sub_nonneg.mpr hi')) (show 0 ≤ (i:ℝ)+1 by positivity)]
  exact aux _ le_rfl


/-- Continuous maximization used for both ranks. A is the integer
top argument, while y is the comparison top argument. -/
private lemma envelope {n : ℕ} (hn : 0 < n) {A y m B ε : ℝ}
    (hA : n ≤ A) (hy : n ≤ y) (hm : 0 ≤ m)
    (hB : B = rising (A-n) n) (hu : m ≤ rising (y-n) n)
    (he : 0 ≤ ε) (hs : ε = 0 ∨ m ≤ B) :
    (n+1:ℝ)*m*(A+ε-y) ≤
      ((n:ℝ)/(n+1))^n * (1+ε/A)^(n+1) * A * B := by
  have ha := (Nat.cast_pos.mpr hn : (0:ℝ)<n).trans_le hA
  have hy' := (Nat.cast_pos.mpr hn : (0:ℝ)<n).trans_le hy
  have hb : 0 < B := by rw [hB]; exact rising_pos (by linarith) _
  by_cases hh : y < A+ε
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (by positivity)
  have hc : m ≤ B*(y/A)^n := by
    rcases le_total y A with h|h
    · have h₁ := ratio_prod (a:=A-n) (u:=y-n) n (by linarith) (by linarith) (by linarith)
      rw [sub_add_cancel,sub_add_cancel,← hB] at h₁
      exact hu.trans h₁
    · exact (hs.resolve_left (by linarith)).trans
        (le_mul_of_one_le_right hb.le (one_le_pow₀ (by rwa [le_div_iff₀ ha,one_mul])))
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity)) (sub_nonneg.mpr hh.le)).trans ?_
  have h₁ := max_power hn (show 0 < 1+ε/A by positivity) (div_pos hy' ha)
    (by rw [show 1+ε/A=(A+ε)/A by field_simp]; gcongr)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_pos ha hb).le
  have heq : A*(1+ε/A-y/A) = A+ε-y := by field_simp
  rw [← heq]
  linarith only [h₂]

/-- Normalize the result by (A choose p), A = p+k. -/
private lemma envelope_choose {p k : ℕ} (hp : 2 ≤ p) {m y ε C : ℝ}
    (hy : ((p-1:ℕ):ℝ) ≤ y) (hm : 0 ≤ m)
    (hu : m ≤ rising (y-((p-1:ℕ):ℝ)) (p-1)) (he : 0 ≤ ε)
    (hs : ε = 0 ∨ m ≤ ((p+k).choose (p-1):ℝ))
    (hC : (((p:ℝ)-1)/p)^(p-1) * (1+ε/(p+k))^p ≤ C) :
    (k+1:ℝ)*m*(p+k+ε-y) ≤ C*(p+k)*(p+k).choose p := by
  have ha : ((p-1:ℕ):ℝ) ≤ p+k := by exact_mod_cast (show p-1 ≤ p+k by omega)
  have hb : ((p+k).choose (p-1):ℝ) = rising (p+k-((p-1:ℕ):ℝ)) (p-1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,
      show (p:ℝ)+k-(p-1) = ((k+1:ℕ):ℝ) by push_cast; ring,rising_nat,
      show p-1+(k+1)=p+k by omega]
  have h := envelope (by omega : 0 < p-1) ha hy hm hb hu he hs
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one,sub_add_cancel] at h
  have hc := Nat.choose_succ_right_eq (p+k) (p-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), show p+k-(p-1)=k+1 by omega] at hc
  have hf : ((p+k).choose p:ℝ)*p = ((p+k).choose (p-1):ℝ)*(k+1) := by exact_mod_cast hc
  have hh := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < p) : 0 < (p:ℝ))
  linear_combination (k+1)*hh - C*(p+k)*hf


private def Tail (p k r : ℕ) : Prop :=
  (((p:ℝ)+1)*k+1)*r ≤ p*((p+k).choose p:ℝ) + p*(p+1:ℝ)*K (p-1) r

private lemma tail_three {k r : ℕ} (hk : 2 ≤ k) (hr : 0 < r)
    (hi : Rounding 2 r) : Tail 3 k r := by
  let y : ℝ := 3*K 2 r/r + 3/4 + 2
  have hy : (2:ℝ) ≤ y := by unfold y; exact le_add_of_nonneg_left (by positivity)
  have he : y*r = 3*K 2 r + (3/4+2)*r := by unfold y; field_simp; ring
  have h := envelope_choose (p:=3) (k:=k) (ε:=0) (m:=r) (y:=y) (C:=4/9)
    (by omega) (by norm_num; exact hy) (by positivity)
    (by norm_num [Rounding,loss,y] at hi ⊢; exact hi)
    le_rfl (.inl rfl) (by norm_num)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold Tail
  norm_num at h ⊢
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
  linarith only [h, mul_nonneg (sub_nonneg.mpr hk')
    (Nat.cast_nonneg (α:=ℝ) ((3+k).choose 3)), Nat.cast_nonneg (α:=ℝ) ((3+k).choose 3),he,
    congrArg (fun z : ℝ => k*z) he]

private lemma tail_large {p k r : ℕ} (hp : 4 ≤ p) (hk : p ≤ k)
    (hr : 0 < r) (hr' : r < (p+k).choose (p-1))
    (hi : Rounding (p-1) r) : Tail p k r := by
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (p:ℝ) ≤ k := by exact_mod_cast hk
  have pp : 0 < (p:ℝ) := by linarith
  let y : ℝ := p*K (p-1) r/r+p
  let ε : ℝ := 1/(p+1)
  have he : (0:ℝ) ≤ ε := by unfold ε; positivity
  have heq : ((p:ℝ)+1)*ε = 1 := by unfold ε; field_simp
  have hy : ((p-1:ℕ):ℝ) ≤ y := by
    unfold y
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    have : (0:ℝ) ≤ p*K (p-1) r/r := by positivity
    norm_num; linarith
  have hC : (((p:ℝ)-1)/p)^(p-1)*(1+ε/(p+k))^p ≤ 1/2 := by
    have hh := shrink (show 3 ≤ p-1 by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,sub_add_cancel] at hh
    have hb := small_increase (p:=p) (show (0:ℝ) ≤ ε/(p+k) by positivity)
      (by unfold ε; field_simp; nlinarith [mul_nonneg pp.le (sub_nonneg.mpr hk')])
    exact (mul_le_mul hh hb (by positivity) (by norm_num)).trans (by norm_num)
  have hd : loss (p-1) = 1 := by unfold loss; rw [ite_eq_right (by omega)]
  have hu : (r:ℝ) ≤ rising (y-((p-1:ℕ):ℝ)) (p-1) := by
    unfold Rounding at hi
    rw [hd,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one, sub_add_cancel] at hi
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    unfold y
    convert hi using 2
    ring
  have hh := envelope_choose (p:=p) (k:=k) (ε:=ε) (m:=r)
    (by omega) hy (by positivity) hu he (.inr (by exact_mod_cast hr'.le)) hC
  have hy' : y*r = p*K (p-1) r + (p:ℝ)*r := by unfold y; field_simp
  unfold Tail
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<k+1 by positivity)
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (p:ℝ)+1 by positivity)
  have hw : ((p:ℝ)+1)*(p+k)/2 ≤ (k+1)*p := by nlinarith
  linear_combination hh' + mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) ((p+k).choose p)) +
    ((p:ℝ)+1)*(k+1)*hy' - (k+1)*r*heq


private def height (s : ℝ) (j : ℕ) := ⌊s*(j+1)⌋₊

private def L (s : ℝ) (w : ℕ) := ∑ j ∈ range w, (height s j+j+1).choose (j+1)

private lemma L_lt {s : ℝ} (hs : 0 ≤ s) (w : ℕ) :
    L s w < (height s w+w+1).choose w := by
  induction w with
  | zero => simp [L]
  | succ w ih =>
    have hh : height s w ≤ height s (w+1) := by
      unfold height
      apply Nat.floor_mono
      push_cast
      gcongr; linarith
    have hu : L s (w+1) = L s w + (height s w+w+1).choose (w+1) := sum_range_succ _ _
    rw [hu]
    refine lt_of_lt_of_le ?_ (Nat.choose_le_choose _
      (show height s w+w+1+1 ≤ height s (w+1)+(w+1)+1 by omega))
    rw [Nat.choose_succ_succ' (height s w+w+1)]
    omega

private lemma KL {s : ℝ} (hs : 0 ≤ s) (w : ℕ) :
    K w (L s w) = ∑ j ∈ range w, (height s j+j+1).choose (j+2) := by
  induction w with
  | zero => simp [L,K_zero]
  | succ w ih =>
    have hu : L s (w+1) = L s w + (height s w+w+1).choose (w+1) := sum_range_succ _ _
    rw [hu,add_comm (L s w), K_step (a:=height s w+w+1) (p:=w+1) (by omega) (by omega) (by simpa using L_lt hs w),
      Nat.add_sub_cancel,ih,sum_range_succ]
    exact Nat.add_comm _ _

private lemma column_eq {s : ℝ} (hs : 0 ≤ s) (j p : ℕ)
    (hu : height s j ≤ p) :
    (∑ i ∈ range p, max (D s i j) 0) = M s (height s j) j - M s p j := by
  induction p,hu using Nat.le_induction with
  | base =>
    rw [sub_self]
    refine sum_eq_zero fun i hi => max_eq_right (D_nonpos ?_)
    have hv : (i+1:ℝ) ≤ height s j := by exact_mod_cast mem_range.mp hi
    exact hv.trans (Nat.floor_le (by positivity))
  | succ p hp ih =>
    have hh : 0 ≤ D s p j := by
      have hh := Nat.lt_floor_add_one (s*(j+1))
      have ht : (height s j:ℝ) ≤ p := by exact_mod_cast hp
      unfold height at ht
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<j+1 by positivity)
      rw [D_sign,zero_mul]
      exact mul_nonneg (by linarith) (by positivity)
    rw [sum_range_succ,ih,max_eq_left hh,D_telescope]
    ring

private lemma sum_cols {s : ℝ} (hs : 1 ≤ s) (w p : ℕ)
    (h : s*(w+1) ≤ p+1) :
    (∑ i ∈ range p, E s w i) =
      s-1 - (s*((p+w+1).choose w:ℝ) - (p+w+1).choose (w+1)) +
        (s * L s w - K w (L s w)) := by
  have hs0 : 0 ≤ s := by linarith
  unfold E
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul,mul_one,sum_comm]
  have he : (∑ j ∈ range w, ∑ i ∈ range p, max (D s i j) 0) =
      (∑ j ∈ range w, (M s (height s j) j - M s p j)) := by
    refine sum_congr rfl fun j hj => column_eq hs0 _ _ ?_
    have hj' : (j:ℝ)+1 ≤ w := by exact_mod_cast mem_range.mp hj
    have hh := Nat.floor_le (show (0:ℝ) ≤ s*(j+1) by positivity)
    have ht : (height s j:ℝ) ≤ p := by
      unfold height
      linarith [mul_le_mul_of_nonneg_left hj' hs0]
    exact_mod_cast ht
  rw [he,sum_sub_distrib,total_M,KL hs0]
  simp only [M,L,sum_sub_distrib,← mul_sum,Nat.cast_sum]
  ring


private def A (p k : ℕ) : ℝ := ((p+k).choose p:ℝ)
private def B (p k : ℕ) : ℝ := A p k / (p+1)
private def slope (p k : ℕ) : ℝ :=
  (((p:ℝ)+1)*k+1)/(p*(p+1:ℝ))

private lemma factor_tail {p k r : ℕ} (hp : 0 < p) :
    Tail p k r ↔ slope p k*r - K (p-1) r ≤ B p k := by
  unfold Tail B A slope
  field_simp
  constructor <;> intro h <;> linarith only [h]

private lemma smaller_choose {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    let a := p-1+(k-1)+1
    (a.choose (k-1):ℝ)*(p+k) = A p k*k ∧ (a.choose k:ℝ)*(p+k) = A p k*p := by
  let a := p-1+(k-1)+1
  have he : a+1 = p+k := by unfold a; omega
  have h := Nat.choose_mul_succ_eq a k
  rw [he,Nat.add_sub_cancel,←Nat.choose_symm_add] at h
  have h' := Nat.choose_mul_succ_eq a p
  rw [he,Nat.add_sub_cancel_left,← Nat.choose_symm (show p ≤ a by unfold a; omega),
    show a-p=k-1 by unfold a; omega] at h'
  unfold A
  exact ⟨by exact_mod_cast h', by exact_mod_cast h⟩

private lemma slope_facts {p k : ℕ} (hk : 1 ≤ k) (hkp : k < p) :
    0 < slope p k ∧ slope p k ≤ 1 ∧
    (slope p k)⁻¹*k ≤ p ∧ (p:ℝ)-1 ≤ (slope p k)⁻¹*k ∧
    slope p k*(p:ℝ)-k = 1/(p+1:ℝ) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp' : (k:ℝ)+1 ≤ p := by exact_mod_cast hkp
  have hp : (0:ℝ) < p := by linarith
  unfold slope
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · field_simp; nlinarith
  · field_simp; nlinarith
  · field_simp; nlinarith
  · field_simp; ring

private lemma transpose {p k r : ℕ} (hk : 1 ≤ k) (hkp : k < p)
    (hr : r < (p+k).choose (p-1)) :
    let c := slope p k
    c*r - K (p-1) r ≤ 1 - c + B p k/(p+k) +
      (L c⁻¹ (k-1) - c*K (k-1) (L c⁻¹ (k-1))) := by
  intro c
  have hp : 1 ≤ p := by omega
  obtain ⟨hc,hc',hl,hh,he⟩ := slope_facts hk hkp
  change 0 < c at hc
  change c ≤ 1 at hc'
  have hu : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hc'
  have hv : ((p-1:ℕ):ℝ) ≤ c⁻¹*(((k-1:ℕ):ℝ)+1) := by
    rw [Nat.cast_sub hk,Nat.cast_one,sub_add_cancel,Nat.cast_sub hp,Nat.cast_one]
    exact hh
  have ha := capped_deficit (zero_le_one.trans hu) (k-1) (p+k-1) (p-1) r hv (by
    rw [Nat.sub_add_cancel (by omega)]; exact hr)
  have ht := sum_cols hu (k-1) (p-1) (by
    rw [Nat.cast_sub hk,Nat.cast_sub hp,Nat.cast_one,sub_add_cancel,sub_add_cancel]
    exact hl)
  have heq : K (p-1) r = capped (p+k-1) (p-1) r := K_eq (by omega)
    (by rw [Nat.sub_add_cancel (by omega)]; exact hr)
  rw [← heq,ht,Nat.sub_add_cancel hk] at ha
  have hsmall := smaller_choose hp hk
  dsimp only at hsmall
  let a := p-1+(k-1)+1
  have hv' : c*a.choose k - a.choose (k-1) = B p k/(p+k) := by
    rw [B,eq_div_iff (by positivity)]
    change c*p-k=1/((p:ℝ)+1) at he
    linear_combination c*hsmall.2 - hsmall.1 + (A p k)*he
  have hhh := mul_le_mul_of_nonneg_left ha hc.le
  simp only [mul_add,mul_sub,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul,mul_one] at hhh
  unfold a at hv'
  linarith only [hhh,hv']


private lemma B_formula (p k : ℕ) :
    B p k = (∏ i ∈ range k, ((p:ℝ)+1+i)) / k.factorial / (p+1) := by
  rw [B,A,Nat.choose_symm_add,asc,mul_div_cancel_left₀ _ (by positivity)]

private lemma B_min {p k : ℕ} (hk : 4 ≤ k) (hkp : k < p) : 21 ≤ B p k := by
  have hh : B p 4 ≤ B p k :=
    div_le_div_of_nonneg_right (by
      unfold A; exact_mod_cast Nat.choose_le_choose p (Nat.add_le_add_left hk p)) (by positivity)
  refine le_trans ?_ hh
  have hp : (5:ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
  rw [B_formula]
  norm_num [prod_range_succ,Nat.factorial]
  field_simp
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hp
  rw [← he]
  linarith only [hx,sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4]

private lemma c_max {p k : ℕ} (hk : 4 ≤ k) (hkp : k < p) :
    slope p k*(p+k) ≤ 2*(k:ℝ) := by
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hkp' : (k:ℝ)+1 ≤ p := by exact_mod_cast hkp
  have hp : (0:ℝ) < p := by linarith
  rw [slope]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ k*((p:ℝ)+1) by positivity)
    (show (0:ℝ) ≤ p-k-1 by linarith)]

private lemma small_margin {p k : ℕ} (hk : 4 ≤ k) (hkp : k < p) :
    1 - slope p k + B p k/(p+k) + (27/32)*B p k ≤ B p k := by
  have hb := B_min hk hkp
  have hc := (slope_facts (by omega : 1 ≤ k) hkp).1
  by_cases h : 10 ≤ p+k
  · have hh : B p k/(p+k) ≤ B p k/10 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by exact_mod_cast h)
    linarith
  have hp : p = 5 := by omega
  have hh : k = 4 := by omega
  subst p k
  norm_num [slope] at hb ⊢
  linarith

private lemma dual_large {p k t : ℕ} (hk : 4 ≤ k) (hkp : k < p)
    (hi : 0 < t → Rounding (k-1) t) :
    (t:ℝ) - slope p k*K (k-1) t ≤ 27/32 * B p k := by
  have hb := B_min hk hkp
  by_cases ht : 0 < t
  swap
  · rw [show t = 0 by omega,K_zero]
    norm_num
    linarith
  have hk0 : 1 ≤ k := by omega
  have hk' : (0:ℝ) < k := by positivity
  have h := hi ht
  let y : ℝ := k*K (k-1) t/t + k
  have hy : ((k-1:ℕ):ℝ) ≤ y := by
    rw [Nat.cast_sub hk0,Nat.cast_one]
    have : 0 ≤ k*(K (k-1) t:ℝ)/t := by positivity
    unfold y; linarith
  have hu : (t:ℝ) ≤ rising (y-((k-1:ℕ):ℝ)) (k-1) := by
    unfold Rounding at h
    rw [show loss (k-1)=1 by unfold loss; rw [ite_eq_right (by omega)],
      Nat.cast_sub hk0,Nat.cast_one,sub_add_cancel] at h
    rw [Nat.cast_sub hk0,Nat.cast_one]
    unfold y
    convert h using 2
    ring
  have hh := envelope_choose (p:=k) (k:=p) (m:=t) (ε:=0) (C:=27/64) (by omega)
    hy (by positivity) hu le_rfl (.inl rfl) (by
      have hh := shrink (show 3 ≤ k-1 by omega)
      rw [Nat.cast_sub hk0,Nat.cast_one,sub_add_cancel] at hh
      simpa using hh)
  rw [add_zero, Nat.choose_symm_add, Nat.add_comm k p] at hh
  have hy' : y*t = (k:ℝ)*K (k-1) t + k*(t:ℝ) := by unfold y; field_simp
  have hc := slope_facts hk0 hkp
  have h₁ : k ≤ slope p k*p := by
    have := hc.2.2.2.2
    linarith [show (0:ℝ) ≤ 1/(p+1) by positivity]
  have h₂ : (k:ℝ)*(t - slope p k*K (k-1) t) ≤ slope p k * (t*(k+p-y)) := by
    linear_combination mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) t) + slope p k*hy'
  have h₃ := mul_le_mul_of_nonneg_left hh hc.1.le
  have h₄ := mul_le_mul_of_nonneg_right (c_max hk hkp)
    (Nat.cast_nonneg (α:=ℝ) ((p+k).choose p))
  rw [B,A,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hk'
  linear_combination (p+1)*h₂ + h₃ + 27/64*h₄


private lemma dual_bound {s v : ℝ} (hs : 0 ≤ s) (hv : s ≤ v) (w : ℕ) :
    s*L s w - K w (L s w) ≤ ∑ j ∈ range w, peak v (j+1) := by
  rw [KL hs,L]
  push_cast
  rw [mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  rw [Nat.add_assoc]
  refine le_trans ?_ (peak_le (hs.trans hv) (height s j) (j+1) (by omega))
  gcongr

private lemma tiny_margin {p k : ℕ} (hk : 1 ≤ k) (hkp : k < p) (h₃ : k ≤ 3) :
    1 - slope p k + B p k/(p+k) +
      slope p k * (∑ j ∈ range (k-1), peak (p/k) (j+1)) ≤ B p k := by
  rw [B_formula,slope]
  have hp : (k:ℝ)+1 ≤ p := by exact_mod_cast hkp
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hp
  rw [← he]
  interval_cases k <;>
    norm_num [peak,sum_range_succ,prod_range_succ,Nat.factorial] <;>
    field_simp <;>
    linarith only [hx,sq_nonneg x,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5,
      pow_nonneg hx 6,pow_nonneg hx 7,pow_nonneg hx 8]

private lemma tail_small {p k r : ℕ} (hk : 1 ≤ k) (hkp : k < p)
    (hr : r < (p+k).choose (p-1))
    (hi : 4 ≤ k → ∀ t, 0 < t → Rounding (k-1) t) : Tail p k r := by
  rw [factor_tail (by omega)]
  refine (transpose hk hkp hr).trans ?_
  rcases le_or_gt 4 k with h|h
  · have hh := dual_large h hkp (hi h (L (slope p k)⁻¹ (k-1)))
    exact le_trans (by gcongr) (small_margin h hkp)
  have hc := (slope_facts hk hkp).1
  have hh := (slope_facts hk hkp).2.2.1
  have hv := dual_bound (inv_pos.mpr hc).le
    ((le_div_iff₀ (Nat.cast_pos.mpr hk : (0:ℝ)<k)).mpr hh) (k-1)
  have ht := mul_le_mul_of_nonneg_left hv hc.le
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at ht
  exact le_trans (by gcongr) (tiny_margin hk hkp (by omega))


private lemma rank_two_loss (k r : ℕ) :
    (3*(k:ℝ)+3/2)*r ≤ 3/2*((2+k).choose 2:ℝ)+6*K 1 r := by
  rw [K_one]
  have h₁ := coeff_two (2+k)
  have h₂ : 2*(r.choose 2:ℝ) = r*((r:ℝ)-1) := coeff_two r
  push_cast at h₁
  rcases le_or_gt (2+k) (2*r) with hh|hh
  · have hh' : 2+(k:ℝ) ≤ 2*r := by exact_mod_cast hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh')
      (show 0 ≤ (2:ℝ)*r-(2+k-1) by linarith)]
  · have hh' : (2:ℝ)*r+1 ≤ 2+k := by exact_mod_cast hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh')
      (show 0 ≤ (2:ℝ)+k-2*r by linarith)]

private lemma top_digit {p k : ℕ} :
    ((p+k).choose (p+1):ℝ)*(p+1) = ((p+k).choose p:ℝ)*k := by
  have hh := Nat.choose_succ_right_eq (p+k) p
  rw [Nat.add_sub_cancel_left] at hh
  exact_mod_cast hh

private lemma rounding_of_tail {p k r : ℕ} (hp : 2 ≤ p) (hr : r < (p+k).choose (p-1))
    (h : 3 ≤ p → Tail p k r) : Rounding p ((p+k).choose p + r) := by
  have ha := Nat.choose_pos (show p ≤ p+k by omega)
  let m := (p+k).choose p + r
  have hm : (0:ℝ) < m := by unfold m; positivity
  have hm' : (m:ℝ) = ((p+k).choose p:ℝ) + r := by unfold m; push_cast; rfl
  have hm'' : (m:ℝ) ≤ (p+k+1).choose p := by
    exact_mod_cast (show m ≤ (p+k+1).choose p by
      rw [Nat.choose_succ_left _ _ (by omega)]
      unfold m
      omega)
  change Rounding p m
  unfold Rounding
  let z := ((p:ℝ)+1)*K p m / m + loss p - k
  have hz : (m:ℝ)*z = ((p:ℝ)+1)*K p m + ((m:ℝ))*(loss p-k) := by
    unfold z
    field_simp
    ring
  have hk : K p m = (p+k).choose (p+1) + K (p-1) r := K_step (by omega) (by omega) hr
  rw [hk,hm', Nat.cast_add ((p+k).choose (p+1))] at hz
  have he : (k:ℝ)+z = ((p:ℝ)+1)*K p m/m+loss p := by unfold z; ring
  rw [← he]
  apply chord_apply (p:=p) (k:=k) (r:=r) (by omega) hm (by positivity) hm' hm''
  rw [hm']
  rcases eq_or_lt_of_le hp with h'|h'
  · subst p
    have hh := rank_two_loss k r
    have h₀ := top_digit (p:=2) (k:=k)
    norm_num [loss] at hz h₀ ⊢
    linarith only [hh,hz,h₀]
  have hh := h h'
  unfold Tail at hh
  rw [show loss p = 1 by unfold loss; rw [ite_eq_right (by omega)]] at hz
  linear_combination hh - p*hz - p*(top_digit (p:=p) (k:=k))

/-- The additive rounding estimate (Shing–Xie, Theorem 3.1), with
their stronger constant in rank two. -/
theorem additive_rounding (p m : ℕ) (hp : 2 ≤ p) (hm : 0 < m) : Rounding p m := by
  induction p using Nat.strong_induction_on generalizing m with
  | h p ih =>
    obtain ⟨k,r,rfl,hr⟩ := decomp (by omega : 0 < p) hm
    apply rounding_of_tail hp hr
    intro hp'
    by_cases hz : r = 0
    · subst r
      unfold Tail
      simp only [Nat.cast_zero,mul_zero]
      positivity
    have hi := ih (p-1) (by omega) r (by omega) (by omega)
    by_cases hk : k = 0
    · subst k
      rw [Nat.add_zero,Nat.choose_symm (by omega : 1 ≤ p),Nat.choose_one_right] at hr
      have hh : (r:ℝ) ≤ p := by exact_mod_cast hr.le
      unfold Tail
      simp only [Nat.add_zero,Nat.choose_self,Nat.cast_one,Nat.cast_zero,mul_zero,zero_add,
        one_mul,mul_one]
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    by_cases h : k < p
    · exact tail_small (by omega) h hr fun _ t ht => ih _ (by omega) t (by omega) ht
    rcases eq_or_lt_of_le hp' with h'|h'
    · subst p
      exact tail_three (by omega) (by omega) hi
    exact tail_large h' (by omega) (by omega) hr hi


/-- Bell–Skandera Question 1.1. The input is even allowed to have
nonnegative rather than strictly positive integer coefficients. By
`Realizes`, the conclusion counts faces in each cardinality, including
the empty face, with zero counts beyond the degree. -/
theorem bell_skandera (Q : ℝ[X]) (q : ℕ → ℕ) (h₀ : Q.coeff 0 = 1)
    (he : ∀ i, Q.coeff i = q i) (hs : Q.Splits) : Realizes q :=
  bell_skandera_of_rounding additive_rounding Q q h₀ he hs

end
end BellSkandera
