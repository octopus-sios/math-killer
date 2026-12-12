import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
A negative answer to Jonathon Hales's thesis Question 3.4.12.
The residue is fixed, even for the limiting exponent 4/11.
-/
namespace HalesSix

-- Nonnegative expansions after y = 12t + 15.
private def D (t : ℕ) := 144*t^2 + 372*t + 239
private def S (t : ℕ) := D t * (144*t^2 + 324*t + 175) + 4*(12*t+15)
private def N (t : ℕ) := 12 * D t * (S t + 3) * ((t+1) * S t + 1)
private def B (t : ℕ) := 12*t + 12
private def U (t : ℕ) := 144*t^2 + 336*t + 191
private def V (t : ℕ) := 1728*t^3 + 6192*t^2 + 7296*t + 2820
private def W (t : ℕ) := 4*((t+1)*S t + 3*t+4)

private lemma large (t : ℕ) : 12 < S t := by unfold S; omega

private lemma big (t : ℕ) : t < N t := by
  have hc : t < 12 * D t := by unfold D; omega
  unfold N
  exact hc.trans_le (le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < S t + 3))
    (Nat.le_mul_of_pos_right _ (by omega)))

private lemma rem_coprime {u v q w e : ℕ}
    (h : u * w = v * q + e) (he : v.Coprime e) : u.Coprime v := by
  have hd := dvd_mul_of_dvd_left (Nat.gcd_dvd_left u v) w
  have hv := Nat.gcd_dvd_right u v
  rw [h, ← Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hv q)] at hd
  have hg := Nat.dvd_gcd hv hd
  rw [he.gcd_eq_one] at hg
  exact Nat.dvd_one.mp hg

private lemma cop12 (t : ℕ) : (S t).Coprime 12 := by
  refine rem_coprime (w := 1) (e := 5)
    (q := 1728*t^4 + 8352*t^3 + 15012*t^2 + 11882*t + 3490) ?_ (by decide)
  unfold S D
  ring

private lemma cop (t : ℕ) : (N t).Coprime (S t) := by
  have hc := cop12 t
  have hc3 : (S t).Coprime 3 := hc.of_dvd_right (by decide)
  have hd4 : (D t).Coprime 4 := by
    refine rem_coprime (w := 1) (q := 36*t^2+93*t+59) (e := 3) ?_ (by decide)
    unfold D
    ring
  have hd : (S t).Coprime (D t) := by
    refine rem_coprime (q := (144*t^2 + 324*t + 175)*(12*t+16) + 4)
      (w := 12*t+16) ?_ hd4
    unfold S D
    ring
  have h3 : (S t + 3).Coprime (S t) :=
    rem_coprime (q := 1) (w := 1) (by ring) hc3
  have h1 : ((t+1) * S t + 1).Coprime (S t) :=
    rem_coprime (q := t+1) (w := 1) (e := 1) (by ring) (by simp)
  exact ((hc.symm.mul_left hd.symm).mul_left h3).mul_left h1

private lemma count_six {F : Finset ℕ} {a b c d e f : ℕ}
    (h0 : a ∈ F) (h1 : b ∈ F) (h2 : c ∈ F) (h3 : d ∈ F) (h4 : e ∈ F) (h5 : f ∈ F)
    (lt1 : a < b) (lt2 : b < c) (lt3 : c < d) (lt4 : d < e) (lt5 : e < f) :
    6 ≤ F.card := by
  let G : Finset ℕ := {a, b, c, d, e, f}
  have sub : G ⊆ F := by
    intro x hx
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have card : G.card = 6 := by
    unfold G
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega)]
    simp
  exact card.ge.trans (Finset.card_le_card sub)

set_option maxHeartbeats 1500000 in
private lemma many (t : ℕ) :
    6 ≤ ((N t).divisors.filter fun d => d % S t = 12).card := by
  have hs := large t
  have hn := (Nat.zero_le _).trans_lt (big t)
  let F := (N t).divisors.filter fun d => d % S t = 12
  let d := fun x => x * S t + 12
  have mem (x a : ℕ) (h : N t = (x * S t + 12) * a) : d x ∈ F := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨a, h⟩, hn.ne'⟩, ?_⟩
    simp [d, Nat.add_mod, Nat.mod_eq_of_lt hs]
  have h0 := mem 0 (D t * (S t + 3) * ((t+1) * S t + 1)) (by unfold N; ring)
  have h1 := mem 4 (3 * D t * ((t+1) * S t + 1)) (by unfold N; ring)
  have h2 := mem (B t) (D t * (S t + 3)) (by unfold N B; ring)
  have h3 := mem (U t) ((12*t+15) * S t + 3 * D t) (by unfold N U S D; ring)
  have h4 := mem (V t) (S t + 3 * D t) (by unfold N V S D; ring)
  have h5 := mem (W t) (3 * D t) (by unfold N W; ring)
  have hd : StrictMono d := fun _ _ h => Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_right h (by omega)) _
  refine count_six h0 h1 h2 h3 h4 h5 (hd ?_) (hd ?_) (hd ?_) (hd ?_) (hd ?_)
  · decide
  · unfold B; omega
  · unfold B U; omega
  · unfold U V; omega
  · unfold V W S D; ring_nf; omega

set_option maxHeartbeats 1500000 in
private lemma size (t : ℕ) : N t ^ 4 < S t ^ 11 := by
  -- Two low-degree coefficient comparisons suffice.
  have h : N t ≤ (B t * D t + 1) * S t ^ 2 := by
    unfold N B S D
    ring_nf
    omega
  have h' : (B t * D t + 1)^4 < S t ^ 3 := by
    unfold B S D
    ring_nf
    omega
  calc
    N t ^ 4 ≤ ((B t * D t + 1) * S t ^ 2)^4 := Nat.pow_le_pow_left h _
    _ = (B t * D t + 1)^4 * S t ^ 8 := by ring
    _ < S t ^ 3 * S t ^ 8 :=
      Nat.mul_lt_mul_of_pos_right h' (pow_pos ((Nat.zero_le 12).trans_lt (large t)) _)
    _ = S t ^ 11 := by ring

/-- Arbitrarily large examples, even at the endpoint and with residue fixed at 12. -/
theorem six_divisors (β : ℝ) (hβ : β ≤ 4/11) (M : ℕ) :
    ∃ n s : ℕ, M < n ∧ 12 < s ∧ n.Coprime s ∧ s.Coprime 12 ∧
      (n : ℝ)^β < s ∧ 6 ≤ (n.divisors.filter fun d => d % s = 12).card := by
  refine ⟨N M, S M, big M, large M, cop M, cop12 M, ?_, many M⟩
  have hn : (1 : ℝ) ≤ N M := by
    exact_mod_cast (show 1 ≤ N M from (Nat.zero_le M).trans_lt (big M))
  refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn hβ) ?_
  have hp : ((N M : ℝ) ^ (4/11 : ℝ)) ^ 11 < (S M : ℝ)^11 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (N M : ℝ)),
      show (4/11 : ℝ) * ↑(11 : ℕ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast size M
  exact lt_of_not_ge (fun h => hp.not_ge (pow_le_pow_left₀ (by positivity) h _))

/-- The assertion fails for every positive ε at most 1/33. -/
theorem counterexamples (ε : ℝ) (hε : ε ≤ 1/33) (M : ℕ) :
    ∃ n s : ℕ, M < n ∧ 12 < s ∧ n.Coprime s ∧ s.Coprime 12 ∧
      (n : ℝ)^(1/3 + ε) < s ∧ 6 ≤ (n.divisors.filter fun d => d % s = 12).card :=
  six_divisors _ (by linarith) M

/-- Negative answer to Hales's Question 3.4.12, even with both coprimalities. -/
theorem not_hales_3_4_12 :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n s r : ℕ, M < n → 0 < r → r < s →
        n.Coprime s → r.Coprime s → (n : ℝ)^(1/3 + ε) < s →
        (n.divisors.filter fun d => d % s = r).card ≤ 5 := by
  intro h
  obtain ⟨M, hM⟩ := h (1/33) (by norm_num)
  obtain ⟨n, s, hn, hs, hc, hr, hp, hd⟩ := counterexamples (1/33) le_rfl M
  exact (by decide : ¬ (6 : ℕ) ≤ 5) (hd.trans (hM n s 12 hn (by decide) hs hc hr.symm hp))

end HalesSix
