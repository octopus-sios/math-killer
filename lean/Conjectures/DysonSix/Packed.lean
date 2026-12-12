import Conjectures.DysonSix.Incidence
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Kronecker substitution for the finite check. A vector is represented by
a polynomial in a large base, with signed, palindromic digits. The central
digit of a product recovers a Gram entry. We only have to extract one bit
*after summing*: the error from every lower digit is controlled together.
-/

namespace DysonSix

open Finset
variable {B T x y a b c d : ℤ}

structure Tracks (B T x a c : ℤ) : Prop where
  size : |a| ≤ c
  low : ∃ r : ℤ, |r| ≤ c * T ∧ x ≡ a * (B*T) + r [ZMOD B*(B*T)]

theorem Tracks.add (h : Tracks B T x a c) (k : Tracks B T y b d) :
    Tracks B T (x+y) (a+b) (c+d) := by
  obtain ⟨r, hr, er⟩ := h.low
  obtain ⟨s, hs, es⟩ := k.low
  refine ⟨(abs_add_le ..).trans (add_le_add h.size k.size), r+s, ?_, ?_⟩
  · rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add hr hs)
  · convert er.add es using 1
    ring

theorem Tracks.scale (h : Tracks B T x a c) {w : ℤ} (hw : 0 ≤ w) :
    Tracks B T (w*x) (w*a) (w*c) := by
  obtain ⟨r, hr, er⟩ := h.low
  refine ⟨?_, w*r, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left h.size hw
  · rw [abs_mul, abs_of_nonneg hw, mul_assoc]
    exact mul_le_mul_of_nonneg_left hr hw
  · convert (Int.ModEq.refl w).mul er using 1
    ring

theorem Tracks.sum {α : Type*} (s : Finset α) {f g h : α → ℤ}
    (e : ∀ i ∈ s, Tracks B T (f i) (g i) (h i)) :
    Tracks B T (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨by simp, 0, by simp, by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (e i (mem_insert_self ..)).add (ih fun j hj => e j (mem_insert_of_mem hj))

theorem Tracks.uniform {α : Type*} (s : Finset α) {f g : α → ℤ}
    (e : ∀ i ∈ s, Tracks B T (f i) (g i) c) :
    Tracks B T (∑ i ∈ s, f i) (∑ i ∈ s, g i) (s.card * c) := by
  simpa only [sum_const, nsmul_eq_mul] using Tracks.sum s (h := fun _ => c) e

/-- Probe the top half of the residue after adding half a unit in the
central position. -/
theorem Tracks.negative (h : Tracks B T x a c) (hb : 1 < B) (ht : 0 < T)
    (hc : 2*c+1 < B)
    {z : ℤ} (hz : 2*z = B*T)
    (test : B*(B*T) ≤ 2*((x+z) % (B*(B*T)))) : a < 0 := by
  obtain ⟨r, hr, er⟩ := h.low
  by_contra! h0
  have ha := le_trans (le_abs_self a) h.size
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  have ht' := mul_lt_mul_of_pos_right hc ht
  have ht'' := mul_lt_mul_of_pos_right hc (show 0 < B*T from mul_pos (by omega) ht)
  have hlo : 0 ≤ a * (B*T) + r + z := by
    have hu : 0 ≤ a * (B*T) := mul_nonneg h0 (by positivity)
    linarith
  have hhi : 2 * (a * (B*T) + r + z) < B*(B*T) := by
    have aux := mul_le_mul_of_nonneg_right ha (show 0 ≤ B*T by positivity)
    have hgap := mul_le_mul_of_nonneg_right (show 2*c+2 ≤ B by omega)
      (show 0 ≤ B*T by positivity)
    linarith
  change B*(B*T) ≤ 2*((x+z) % (B*(B*T))) at test
  rw [show (x+z) % (B*(B*T)) = _ from er.add (Int.ModEq.refl z),
    Int.emod_eq_of_lt hlo (by linarith)] at test
  linarith

variable {n : ℕ} {K : ℤ}

/-- A signed palindrome, specified modulo the base raised to its length.
There are n+2 entries and the monitored coefficient is number n+1. -/
def Represents (B K : ℤ) (x : ℤ) (v : Fin (n+2) → ℤ) : Prop :=
  (∀ i, |v i| ≤ K) ∧ (∀ i, v i.rev = v i) ∧
  x ≡ ∑ i, v i * B ^ i.val [ZMOD B*(B*B^n)]

private theorem digit (i j : Fin (n+2)) (v u : Fin (n+2) → ℤ)
    (hb : 1 < B) (hv : ∀ k, |v k| ≤ K) (hu : ∀ k, |u k| ≤ K)
    (pal : ∀ k, u k.rev = u k) :
    Tracks B (B^n) (v i * B^i.val * (u j * B^j.val))
      (if j = i.rev then v i * u i else 0) (K*K) := by
  have hk : 0 ≤ K := (abs_nonneg _).trans (hv i)
  have hb' : 0 < B := by omega
  have bound : |v i * u j| ≤ K*K := by
    rw [abs_mul]
    exact mul_le_mul (hv i) (hu j) (abs_nonneg _) hk
  rw [mul_mul_mul_comm, ← pow_add]
  by_cases e : j = i.rev
  · rw [ite_eq_left e, e, pal, show i.val + i.rev.val = n+1 by simp only [Fin.val_rev]; omega,
      pow_succ']
    rw [e, pal] at bound
    exact ⟨bound, 0, by simp; positivity, by simp⟩
  rw [ite_eq_right e]
  have ne : i.val + j.val ≠ n+1 := by
    intro eq
    apply e
    ext
    rw [Fin.val_rev]
    omega
  refine ⟨by rw [abs_zero]; positivity, ?_⟩
  rcases lt_or_gt_of_ne ne with hl|hl
  · refine ⟨v i * u j * B ^ (i.val+j.val), ?_, by simp⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < B ^ (i.val+j.val))]
    exact mul_le_mul bound (pow_le_pow_right₀ (by omega) (by omega)) (by positivity) (by positivity)
  · refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
    simp only [zero_mul, add_zero]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, sub_zero, ← pow_succ', ← pow_succ']
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem Represents.product {v u : Fin (n+2) → ℤ} (h : Represents B K x v)
    (k : Represents B K y u) (hb : 1 < B) :
    Tracks B (B^n) (x*y) (∑ i, v i*u i) ((n+2 : ℤ) * ((n+2) * (K*K))) := by
  have aux := Tracks.uniform univ fun i (_ : i ∈ univ) =>
    Tracks.uniform univ fun j (_ : j ∈ univ) => digit i j v u hb h.1 k.1 k.2.1
  simp only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat,
    sum_ite_eq', mem_univ, ite_true, ← mul_sum, ← sum_mul] at aux
  obtain ⟨r, hr, er⟩ := aux.low
  exact ⟨aux.size, r, hr, (h.2.2.mul k.2.2).trans er⟩


theorem Tracks.weaken (h : Tracks B T x a c) (hle : c ≤ d) (ht : 0 ≤ T) :
    Tracks B T x a d := by
  obtain ⟨r, hr, er⟩ := h.low
  exact ⟨h.size.trans hle, r, hr.trans (mul_le_mul_of_nonneg_right hle ht), er⟩

abbrev radix : ℤ := 2^72

/-- A single bit in the result of the entire packed positive integer calculation. -/
def probe (z : ℕ) : Bool :=
  Nat.blt (2^10079) ((z + 2^10007) % 2^10080)

set_option exponentiation.threshold 11000 in
set_option maxRecDepth 4096 in
theorem probe_sound {z : ℕ} (a : ℤ)
    (h : Tracks radix (radix^138) z a
      (70 * (6 * (6 * (1640 * (140 * (140 * (65536*65536))))))))
    (e : probe z = true) : a < 0 := by
  apply h.negative (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (z := (2:ℤ)^10007) (by decide +kernel)
  unfold probe at e
  rw [Nat.blt_eq] at e
  have he := e.le
  rw [show radix * (radix * radix ^ 138) = ((2^10080 : ℕ) : ℤ) by decide +kernel,
    show (2:ℤ)^10007 = ((2^10007 : ℕ) : ℤ) by decide +kernel, ← Int.natCast_add, ← Int.natCast_mod]
  have hcast : ((2^10079 : ℕ) : ℤ) ≤ (((z+2^10007)%2^10080 : ℕ) : ℤ) :=
    Int.ofNat_le.mpr he
  rw [show ((2^10080 : ℕ) : ℤ) = 2*((2^10079 : ℕ) : ℤ) by decide +kernel]
  exact mul_le_mul_of_nonneg_left hcast (by decide)

/-- Window proof via a raw natural calculation. No packing condition needs
to be checked on sets other than the flags that occur. -/
theorem packed_score {V : Type*} [DecidableEq V] (S : Finset V) (hs : S.card = 8)
    (f : Finset V → Finset V → Fin 140 → ℤ)
    (X : Finset V → Finset V → ℕ)
    (rep : ∀ R ∈ S.powersetCard 4, ∀ P ∈ (S \ R).powersetCard 2,
      Represents (n := 138) radix 65536 (X R P) (f R P))
    (z : ℕ) (hz : (z : ℤ) = score (fun R P Q => (X R P : ℤ) * X R Q) S)
    (test : probe z = true) :
    score (gram f) S < 0 := by
  refine probe_sound _ ?_ test
  rw [hz]
  unfold score gram
  rw [show (70 : ℤ) = ((S.powersetCard 4).card : ℤ) by
        rw [card_powersetCard, hs]; decide]
  apply Tracks.uniform
  intro R hr
  have hc : (((S \ R).powersetCard 2).card : ℤ) = 6 := by
    obtain ⟨hr, h⟩ := mem_powersetCard.mp hr
    rw [card_powersetCard, card_sdiff_of_subset hr, h, hs]
    decide
  rw [← hc]
  apply Tracks.uniform
  intro P hp
  apply Tracks.uniform
  intro Q hq
  have hw : 0 ≤ weight P Q ∧ weight P Q ≤ 1640 := by
    unfold weight
    split_ifs <;> decide
  have tr := (rep R hr P hp).product (rep R hr Q hq) (by decide +kernel)
  apply (tr.scale hw.1).weaken
  · rw [show ((138:ℕ) : ℤ) + 2 = 140 by decide]
    exact mul_le_mul_of_nonneg_right hw.2 (by decide)
  · decide +kernel

end DysonSix
