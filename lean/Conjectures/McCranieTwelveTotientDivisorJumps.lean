import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Restrictions on simultaneous jumps of size twelve

See `even_restriction`, `not_three`, `no_squarefree_triple`,
`no_even_core_triple` and `not_two_repeated_triples`.
-/

namespace McCranieTwelve

open ArithmeticFunction

local notation "P" => Nat.totient
local notation "S" => ArithmeticFunction.sigma 1

private lemma smul' {a b : ℕ} (h : a.Coprime b) : S (a * b) = S a * S b :=
  isMultiplicative_sigma.map_mul_of_coprime h

private lemma sg {p : ℕ} (hp : p.Prime) (i : ℕ) :
    S (p ^ i) * (p - 1) + 1 = p ^ i * p := by
  rw [sigma_one_apply_prime_pow hp, ← pow_succ]
  simpa only [Nat.sub_add_cancel hp.one_le] using geom_sum_mul_add (p - 1) (i + 1)

private lemma power_id {p : ℕ} (hp : p.Prime) (i : ℕ) :
    P (p ^ (i + 1)) + p ^ i = p ^ (i + 1) ∧
    P (p ^ (i + 1)) * S (p ^ (i + 1)) + p ^ i = (p ^ (i + 1)) ^ 2 := by
  rw [Nat.totient_prime_pow_succ hp]
  constructor
  · rw [← mul_add_one, Nat.sub_add_cancel hp.one_le, pow_succ]
  · have h := congrArg (p ^ i * ·) (sg hp (i + 1))
    simp only [pow_succ] at *
    nlinarith only [h]

private lemma bounds (m : ℕ) :
    2 * m ≤ S m + P m ∧ P m * S m ≤ m ^ 2 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p i hp =>
    cases i with
    | zero => simp
    | succ i =>
      obtain ⟨h, h'⟩ := power_id hp i
      have hh : p ^ (i+1) + p ^ i ≤ S (p ^ (i+1)) := by
        rw [sigma_one_apply_prime_pow hp, geom_sum_succ', geom_sum_succ']
        omega
      omega
  | coprime a b ha hb h ab bb =>
    rw [smul' h, Nat.totient_mul h]
    constructor
    · have h₁ : a ≤ S a := by have := Nat.totient_le a; omega
      have h₂ : b ≤ S b := by have := Nat.totient_le b; omega
      have h₃ := Nat.mul_le_mul ab.1 bb.1
      have h₄ := Nat.mul_le_mul_left (S a - P a) (show P b ≤ S b from (Nat.totient_le b).trans h₂)
      have := Nat.sub_add_cancel ((Nat.totient_le a).trans h₁)
      nlinarith only [h₃, h₄, congrArg (· * S b) this, congrArg (· * P b) this]
    · nlinarith only [Nat.mul_le_mul ab.2 bb.2]

private def Power (m : ℕ) := ∃ p i : ℕ, Nat.Prime p ∧ m = p ^ (i + 1)

private lemma split_num {m : ℕ} (h : 1 < m) :
    Power m ∨ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧ m = a * b := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p n hp =>
    cases n with
    | zero => simp at h
    | succ i => exact .inl ⟨p, i, hp, rfl⟩
  | coprime a b ha hb h' => exact .inr ⟨a,b,ha,hb,h',rfl⟩

private lemma four {m : ℕ} (hm : 1 < m) (ho : ¬2 ∣ m) (h : ¬ Power m) : 4 ∣ P m := by
  obtain ⟨a,b,ha,hb,hc,rfl⟩ := (split_num hm).resolve_left h
  have oa : ¬2 ∣ a := fun e => ho (dvd_mul_of_dvd_left e b)
  have ob : ¬2 ∣ b := fun e => ho (dvd_mul_of_dvd_right e a)
  have ea := Nat.even_iff.mp (Nat.totient_even (n := a) (by omega))
  have eb := Nat.even_iff.mp (Nat.totient_even (n := b) (by omega))
  rw [Nat.totient_mul hc]
  exact mul_dvd_mul (Nat.dvd_of_mod_eq_zero ea) (Nat.dvd_of_mod_eq_zero eb)

private def Rough (m : ℕ) := ¬2 ∣ m ∧ ¬3 ∣ m

private lemma Rough.of_dvd {m n : ℕ} (h : Rough n) (d : m ∣ n) : Rough m :=
  ⟨fun e => h.1 (e.trans d), fun e => h.2 (e.trans d)⟩

private lemma Rough.five {m : ℕ} (h : Rough m) (hm : 1 < m) : 5 ≤ m := by
  unfold Rough at h
  omega

private lemma base_rough {n p i : ℕ} (h : Rough n) (e : n = p ^ (i + 1)) : Rough p :=
  h.of_dvd (by rw [e, pow_succ]; exact Nat.dvd_mul_left _ _)

private lemma low {m : ℕ} (hm : 0 < m) (h : Rough m) (hp : ¬4 ∣ P m) :
    4 * m ≤ 5 * P m := by
  by_cases hu : m = 1
  · subst m; simp
  obtain ⟨p,i,hp',he⟩ := of_not_not (mt (four (by omega : 1 < m) h.1) hp)
  have h5 := (base_rough h he).five hp'.one_lt
  subst m
  have h1 := (power_id hp' i).1
  rw [pow_succ] at h1 ⊢
  nlinarith only [h1, Nat.mul_le_mul_left (p ^ i) h5]


/-! ## The higher power of two -/

private lemma high_two {m : ℕ} (hm : 8 < m) (h8 : 8 ∣ m) :
    8 ∣ P m ∧ 15 * m ≤ 4 * S m + 15 * P m ∧
    (3 ∣ m → 3 ∣ S m ∨ 16 ∣ m ∧ 16 ∣ P m) := by
  obtain ⟨i,h,ho,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) 2 (by decide)
  have hi : 3 ≤ i := by
    by_contra! hi
    interval_cases i <;> norm_num at h8 <;> omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left (3 + j)
  rw [Nat.totient_mul hc, smul' hc]
  have hs := sg Nat.prime_two (3 + j)
  rw [pow_add] at hs
  have ht : P (2 ^ (3+j)) = 4 * 2 ^ j := by
    rw [show 3 + j = 2 + j + 1 by omega, Nat.totient_prime_pow_succ Nat.prime_two, pow_add]
    simp
  rw [ht, pow_add] at *
  norm_num at hs hm ⊢
  have hj : 0 < 2 ^ j := by positivity
  have he : 1 < h → 2 ∣ P h := fun hh =>
    Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.totient_even (by omega)))
  refine ⟨?_, ?_, ?_⟩
  · cases j with
    | zero =>
      norm_num at hm ⊢
      specialize he (by omega)
      omega
    | succ j =>
      rw [pow_succ]
      exact ⟨2 ^ j * P h, by ring⟩
  · have hs' : 15 * 2 ^ j ≤ S (8 * 2 ^ j) := by omega
    nlinarith only [Nat.mul_le_mul_right (S h) hs',
      Nat.mul_le_mul_left (2 ^ j) (bounds h).1]
  · intro h3
    have hh : 3 ∣ h := (Nat.prime_three.dvd_mul.mp h3).resolve_left (by
      rw [show 8 * 2 ^ j = 2 ^ (3+j) by rw [pow_add]; rfl]
      exact fun d => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow d))
    cases j with
    | zero =>
      norm_num at hs ⊢
      exact .inl (dvd_mul_of_dvd_left (by omega) _)
    | succ j =>
      have hp : h ≠ 0 := by intro hf; simp [hf] at hm
      obtain ⟨k,hk⟩ := he (by omega)
      rw [pow_succ, hk]
      exact .inr ⟨⟨2 ^ j * h, by ring⟩, ⟨2 ^ j * k, by ring⟩⟩

private lemma low_two {l : ℕ} (hl : 48 < l) (ho : ¬2 ∣ l) (hp : ¬4 ∣ P l)
    (hs : 60 * l ≤ 28 * S l + 30 * P l + 48) :
    3 ∣ l ∧ 3 * P l = 2 * l ∧ ¬3 ∣ S l := by
  obtain ⟨p,i,hp',he⟩ := of_not_not (mt (four (by omega : 1 < l) ho) hp)
  have hd : p ∣ l := by rw [he, pow_succ]; exact Nat.dvd_mul_left _ _
  have g := sg hp' (i+1)
  have b := (power_id hp' i).1
  rw [← he] at g b
  have d : p ^ i * p = l := by rw [← pow_succ, he]
  by_cases h3 : p = 3
  · subst p
    omega
  have hp2 := hp'.two_le
  have hp5 : 5 ≤ p := by
    have : p ≠ 2 := by rintro rfl; contradiction
    have := hp'.eq_two_or_odd
    omega
  have hsl : l ≤ S l := by have := (bounds l).1; have := Nat.totient_le l; omega
  have hpp := Nat.sub_add_cancel hp'.one_le
  have hl' : 5 * p ^ i ≤ l := by nlinarith only [d, Nat.mul_le_mul_left (p ^ i) hp5]
  have hsl' : 4 * S l ≤ 5 * l := by
    nlinarith only [g, congrArg (l * ·) hpp, Nat.mul_le_mul_left (S l - l) (show 4 ≤ p-1 by omega),
      congrArg (· * (p-1)) (Nat.sub_add_cancel hsl), Nat.sub_add_cancel hsl]
  have hx : 4 * S l ≤ 4 * l + 5 * p ^ i := by
    have : S l * p + 1 = l * p + S l := by
      nlinarith only [g, congrArg (S l * ·) hpp]
    apply Nat.le_of_mul_le_mul_right _ hp'.pos
    nlinarith only [this, hsl', d]
  omega

private lemma no_four {n : ℕ} (hn : 0 < n) (hp : P (n+12) = P n + 12)
    (hs : S (n+12) = S n + 12) (h4 : 4 ∣ n) : False := by
  by_cases small : n ≤ 196
  · obtain ⟨k,rfl⟩ := h4
    have hk : k ≤ 49 := by omega
    have hk' : 1 ≤ k := by omega
    interval_cases k <;> exact absurd (And.intro hp hs) (by decide +kernel)
  obtain ⟨l,m,hl,ho,h8,hm,e⟩ : ∃ l m : ℕ, 48 < l ∧ ¬2 ∣ l ∧ 8 ∣ m ∧ 8 < m ∧
      (n = 4*l ∧ n+12 = m ∨ n = m ∧ n+12 = 4*l) := by
    by_cases h : 8 ∣ n
    · exact ⟨(n+12)/4,n,by omega,by omega,h,by omega,.inr ⟨rfl,by omega⟩⟩
    · exact ⟨n/4,n+12,by omega,by omega,by omega,by omega,.inl ⟨by omega,rfl⟩⟩
  have hc : Nat.Coprime 4 l := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left 2
  have pl : P (4*l) = 2 * P l := by rw [Nat.totient_mul hc]; rfl
  have sl : S (4*l) = 7 * S l := by rw [smul' hc, show S 4 = 7 by decide]
  obtain ⟨h1,h2,h3⟩ := high_two hm h8
  have eq : (m = 4*l+12 ∧ P m = 2*P l+12 ∧ S m = 7*S l+12) ∨
      (4*l = m+12 ∧ 2*P l = P m+12 ∧ 7*S l = S m+12) := by
    rcases e with (⟨e,f⟩ | ⟨e,f⟩) <;> rw [f,e] at hp hs <;> omega
  obtain ⟨a,b,c⟩ := low_two hl ho (by omega) (by omega)
  specialize h3 (by omega)
  omega


/-! ## Mixed powers of three in odd cores -/

private lemma high_three {t : ℕ} (ht : 0 < t) (ho : ¬2 ∣ t) (hd : 3 ∣ t) :
    ∃ x : ℕ, P (3*t) = 2*x ∧ 26*t ≤ 3*S (3*t) + 13*x ∧ (¬4 ∣ x → 4*t ≤ 5*x) := by
  obtain ⟨i,h,h3,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' 3 (by decide)
  have ih : 1 ≤ i := by
    by_contra! h
    have : i = 0 := by omega
    simp [this] at he
    omega
  have hh : 0 < h := by
    by_contra! e
    have hz : h = 0 := by omega
    simp [hz] at he
    omega
  have hr : Rough h := ⟨fun d => ho (he ▸ dvd_mul_of_dvd_right d (3 ^ i)), h3⟩
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left (i+1)
  have e : 3*t = 3^(i+1)*h := by rw [he,pow_succ]; ring
  have hs := sg Nat.prime_three (i+1)
  have hi := Nat.pow_le_pow_right (by decide : 0 < 3) ih
  rw [pow_succ] at hs
  have hs' : 13 * 3^i ≤ 3*S (3^(i+1)) := by rw [pow_succ]; omega
  refine ⟨3^i * P h, ?_, ?_, ?_⟩
  · rw [e,Nat.totient_mul hc,Nat.totient_prime_pow_succ Nat.prime_three]
    ring
  · rw [e,smul' hc,he]
    nlinarith only [Nat.mul_le_mul_right (S h) hs', Nat.mul_le_mul_left (3^i) (bounds h).1]
  · intro hn
    rw [he]
    have := low hh hr (fun d => hn (dvd_mul_of_dvd_right d (3 ^ i)))
    nlinarith only [Nat.mul_le_mul_left (3^i) this]

private lemma mix_bound {l : ℕ}
    (hs : 26*l ≤ 12*S l + 13*P l + 38) (hl : 4*l ≤ 5*P l + 22) : l ≤ 130 := by
  let d := l - P l
  have e : d + P l = l := Nat.sub_add_cancel (Nat.totient_le l)
  have e1 : 5*d ≤ l + 22 := by omega
  have e2 : l^2 ≤ 13*d^2 + 38*l := by
    have h := Nat.mul_le_mul_right (P l) hs
    nlinarith only [h, (bounds l).2, Nat.zero_le d, e, congrArg (· ^ 2) e,
      congrArg (· * P l) e]
  by_contra! h
  nlinarith only [e2, Nat.mul_le_mul e1 e1, h, Nat.mul_le_mul_left l h]

private lemma mix {t l : ℕ} (ht : 0 < t) (ho : ¬2 ∣ t) (ht3 : 3 ∣ t)
    (hl : 0 < l) (hr : Rough l)
    (he : (t = l+2 ∧ P (3*t) = P (3*l)+12 ∧ S (3*t) = S (3*l)+4) ∨
      (t = l+4 ∧ P (3*t) = P (3*l)+12 ∧ S (3*t) = S (3*l)+12) ∨
      (l = t+2 ∧ P (3*l) = P (3*t)+12 ∧ S (3*l) = S (3*t)+4) ∨
      (l = t+4 ∧ P (3*l) = P (3*t)+12 ∧ S (3*l) = S (3*t)+12)) : False := by
  obtain ⟨x,px,sx,bx⟩ := high_three ht ho ht3
  have hc := Nat.prime_three.coprime_iff_not_dvd.mpr hr.2
  rw [Nat.totient_mul hc, smul' hc, show P 3 = 2 by decide, show S 3 = 4 by decide] at he
  have bl := low hl hr
  rcases he with ⟨e,pe,se⟩ | ⟨e,pe,se⟩ | he
  · have hb := mix_bound (l := l) (by omega) (by omega)
    have hl2 := hr.1
    have hl' : l = 6 * (l / 6) + 1 := by omega
    obtain ⟨k,hk,rfl⟩ : ∃ k : ℕ, k ≤ 21 ∧ l = 6*k+1 := ⟨_,by omega,hl'⟩
    subst t
    interval_cases k <;> exact absurd (And.intro pe se) (by decide +kernel)
  · have hb := mix_bound (l := l) (by omega) (by omega)
    have hl2 := hr.1
    have hl' : l = 6 * (l / 6) + 5 := by omega
    obtain ⟨k,hk,rfl⟩ : ∃ k : ℕ, k ≤ 20 ∧ l = 6*k+5 := ⟨_,by omega,hl'⟩
    subst t
    interval_cases k <;> exact absurd (And.intro pe se) (by decide +kernel)
  · have h5 : 4*l ≤ 5*P l := by omega
    have hs : 26*l+10 ≤ 12*S l + 13*P l := by omega
    nlinarith only [Nat.mul_le_mul_right (P l) hs, (bounds l).2,
      Nat.mul_le_mul h5 (Nat.totient_le l), Nat.mul_le_mul_left l h5,
      Nat.mul_le_mul_left (P l) (Nat.totient_le l), hl, Nat.totient_pos.mpr hl,
      Nat.mul_le_mul (Nat.totient_le l) (Nat.totient_le l),
      Nat.mul_le_mul_left (l-P l) h5,
      congrArg (· * l) (Nat.sub_add_cancel (Nat.totient_le l)),
      congrArg (· * P l) (Nat.sub_add_cancel (Nat.totient_le l))]


/-! ## Product loss and additive excess for rough odd cores -/

private lemma strict {m : ℕ} (hm : 1 < m) : P m * S m + 1 ≤ m^2 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p i hp =>
    cases i with
    | zero => simp at hm
    | succ i =>
      have := (power_id hp i).2
      have := Nat.pow_pos (n := i) hp.pos
      omega
  | coprime a b ha hb h ia ib =>
    rw [Nat.totient_mul h, smul' h]
    nlinarith only [Nat.mul_le_mul (ia ha) (ib hb), Nat.zero_le (P a * S a), Nat.zero_le (P b * S b)]

private lemma composite {m : ℕ} (hm : 1 < m) (hr : Rough m) (hp : ¬m.Prime) :
    P m + 5 ≤ m ∧ P m * S m + 5 ≤ m^2 ∧ (m = 25 ∨ P m * S m + 7 ≤ m^2) := by
  rcases split_num hm with ⟨p,i,hp',he⟩ | ⟨a,b,ha,hb,hc,rfl⟩
  · have hpr := base_rough hr he
    have h5 := hpr.five hp'.one_lt
    subst m
    obtain ⟨h,h'⟩ := power_id hp' i
    have hi : 1 ≤ i := by
      by_contra! h
      have : i = 0 := by omega
      simp [this,hp'] at hp
    have hi' := Nat.pow_le_pow_right hp'.pos hi
    rw [pow_one] at hi'
    by_cases h7 : 7 ≤ p ^ i
    · omega
    have hp5 : p = 5 := by unfold Rough at hpr; omega
    subst p
    have hi1 : i = 1 := by
      by_contra e
      have := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ i by omega)
      omega
    exact ⟨by omega,by omega,.inl (by rw [hi1]; decide)⟩
  · have h5 := (hr.of_dvd (Nat.dvd_mul_right a b)).five ha
    rw [Nat.totient_mul hc, smul' hc]
    have h₁ := Nat.mul_le_mul (Nat.totient_le a) (show P b + 1 ≤ b from Nat.totient_lt _ hb)
    have h₂ := Nat.mul_le_mul (le_refl a) (show P b + 1 ≤ b from Nat.totient_lt _ hb)
    have h₃ := Nat.mul_le_mul_right (P b) (Nat.totient_le a)
    have h₄ : P a * P b * (S a * S b) + 7 ≤ (a*b)^2 := by
      nlinarith only [Nat.mul_le_mul_left (a^2) (strict hb),
        Nat.mul_le_mul_right (P b * S b) (bounds a).2, h5, Nat.mul_le_mul h5 h5]
    exact ⟨by nlinarith only [h₂,h₃,h5],by omega,.inr h₄⟩


/-- A coprime splitting with a composite factor; this implies at least three
prime factors counted with multiplicity, and at least two distinct primes. -/
def Split (m : ℕ) :=
  ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ ¬a.Prime ∧ a.Coprime b ∧ m = a*b


private lemma prime_sum {p : ℕ} (hp : p.Prime) : S p = p + 1 := by
  simpa [geom_sum_succ'] using (sigma_one_apply_prime_pow (i := 1) hp)

private lemma power_or_many {m : ℕ} (hm : 1 < m) (h : ¬ Power m) :
    S m + P m = 2*m+2 ∨ Split m := by
  obtain ⟨a,b,ha,hb,hc,rfl⟩ := (split_num hm).resolve_left h
  by_cases hpa : a.Prime
  · by_cases hpb : b.Prime
    · left
      rw [smul' hc,Nat.totient_mul hc,prime_sum hpa,prime_sum hpb]
      have h1 : P a + 1 = a := by rw [Nat.totient_prime hpa]; omega
      have h2 : P b + 1 = b := by rw [Nat.totient_prime hpb]; omega
      nlinarith only [congrArg (· * P b) h1,congrArg (a * ·) h2,h2]
    · exact .inr ⟨b,a,hb,ha,hpb,hc.symm,mul_comm _ _⟩
  · exact .inr ⟨a,b,ha,hb,hpa,hc,rfl⟩

private lemma many_bounds {m : ℕ} (hr : Rough m) (hm : Split m) :
    2*m + 10 ≤ S m + P m ∧ P m * S m + 4*m + 6 < m^2 ∧
    (2000 ≤ m → P m * S m + 5*m < m^2) := by
  obtain ⟨a,b,ha,hb,hp,hc,rfl⟩ := hm
  obtain ⟨h1,h2,h3⟩ := composite ha (hr.of_dvd (Nat.dvd_mul_right _ _)) hp
  have hb5 := (hr.of_dvd (Nat.dvd_mul_left _ _)).five hb
  have pb := Nat.totient_lt b hb
  have sa := (bounds a).1
  have sb := (bounds b).1
  rw [Nat.totient_mul hc,smul' hc]
  refine ⟨?_,?_,?_⟩
  · have hd : P a + 10 ≤ S a := by omega
    nlinarith only [Nat.mul_le_mul_left (S a) sb, Nat.mul_le_mul_left b sa,
      Nat.mul_le_mul_left (S a - P a) (show P b + 1 ≤ b from pb),
      congrArg (· * b) (Nat.sub_add_cancel (by omega : P a ≤ S a)),
      congrArg (· * P b) (Nat.sub_add_cancel (by omega : P a ≤ S a)),
      show 10 ≤ S a - P a by omega]
  · have h := Nat.mul_le_mul h2 (strict hb)
    nlinarith only [Nat.mul_le_mul (bounds a).2 (strict hb),h2,hb5,
      Nat.mul_le_mul h2 (show b^2 - 1 ≤ b^2 - 1 from le_rfl),
      Nat.mul_le_mul_left (P a * S a) (show P b * S b + 1 ≤ b^2 from strict hb),
      Nat.mul_le_mul_right (b^2) h2, Nat.mul_le_mul hb5 hb5,
      sq_nonneg ((a : ℤ) - 2*b),
      congrArg (· * (P a * S a)) (Nat.sub_add_cancel (by nlinarith : 1 ≤ b^2)),
      congrArg (· * 5) (Nat.sub_add_cancel (by nlinarith : 1 ≤ b^2)),
      congrArg (· * a^2) (Nat.sub_add_cancel (by nlinarith : 1 ≤ b^2))]
  · intro hm
    rcases h3 with rfl | h7
    · have h : 80 ≤ b := by omega
      nlinarith only [Nat.mul_le_mul_left (P 25 * S 25) (bounds b).2,
        Nat.mul_le_mul_right (b^2) h2, h, Nat.mul_le_mul_left b h]
    · have d := Nat.sub_add_cancel (show 1 ≤ b^2 by nlinarith)
      nlinarith only [Nat.mul_le_mul_right (b^2 - 1) h7,
        Nat.mul_le_mul_left (P a * S a) (strict hb),
        Nat.mul_le_mul hb5 hb5, sq_nonneg ((2:ℤ)*a-5*b),
        congrArg (· * (P a * S a)) d,congrArg (· * 7) d,congrArg (· * a^2) d]


private lemma sigma_bound {p : ℕ} (hp : p.Prime) (i c : ℕ) (hc : c+1 ≤ p) :
    c * S (p^i) ≤ (c+1) * p^i := by
  have g := sg hp i
  have h : p^i ≤ S (p^i) := by
    have := (bounds (p^i)).1
    have := Nat.totient_le (p^i)
    omega
  have e := Nat.sub_add_cancel h
  nlinarith only [g, congrArg (p ^ i * ·) (Nat.sub_add_cancel hp.one_le),
    Nat.mul_le_mul_left (S (p^i) - p^i) (show c ≤ p-1 by omega),
    congrArg (· * (p-1)) e, congrArg (· * c) e]

private lemma equal_three {k l : ℕ} (h1 : 1 < k) (rk : Rough k) (rl : Rough l)
    (hp : P l = P k + 6)
    (jump : (l = k+2 ∧ S l = S k+1) ∨ (l = k+4 ∧ S l = S k+3)) : False := by
  have nk : ¬Power k := by
    rintro ⟨p,i,hp',rfl⟩
    obtain ⟨a,b⟩ := power_id hp' i
    have c := (bounds l).2
    rcases jump with ⟨e,hs⟩ | ⟨e,hs⟩ <;> rw [hp,hs,e] at c <;>
      nlinarith only [c,b,(bounds (p^(i+1))).1,Nat.totient_le (p^(i+1)),a,
        Nat.zero_le (P (p^(i+1)))]
  have fk := four h1 rk.1 nk
  obtain ⟨p,i,hp',he⟩ : Power l := by
    by_contra hn
    have := four (by omega : 1 < l) rl.1 hn
    omega
  have hpr := base_rough rl he
  have h7 : 7 ≤ p := by
    have h5 := hpr.five hp'.one_lt
    by_contra! h
    have : p = 5 := by unfold Rough at hpr; omega
    subst p
    have := Nat.totient_prime_pow_succ hp' i
    rw [← he] at this
    omega
  have hu := sigma_bound hp' (i+1) 6 h7
  have g := sg hp' (i+1)
  obtain ⟨a,b⟩ := power_id hp' i
  rw [← he] at hu g a b
  rcases power_or_many h1 nk with h | h
  · have d : 3*p ≤ p^i + 2 ∧ p^i + 4 ≤ 5*p := by
      have hh : l + p^i + 3 ≤ S l ∧ S l ≤ l + p^i + 5 := by omega
      constructor <;> nlinarith only [g,show p^i*p = l by rw [he,pow_succ],
        Nat.mul_le_mul_right (p-1) hh.1, Nat.mul_le_mul_right (p-1) hh.2,
        congrArg (l * ·) (Nat.sub_add_cancel hp'.one_le),
        congrArg (p^i * ·) (Nat.sub_add_cancel hp'.one_le),
        Nat.sub_add_cancel hp'.one_le]
    by_cases hi : i ≤ 1
    · have := Nat.pow_le_pow_right hp'.pos hi
      rw [pow_one] at this
      omega
    have hi2 := Nat.pow_le_pow_right hp'.pos (show 2 ≤ i by omega)
    nlinarith only [d.2, hi2, Nat.mul_le_mul_left p h7, h7]
  · have hm := (many_bounds rk h).2.1
    rcases jump with ⟨e,hs⟩ | ⟨e,hs⟩ <;> rw [hp,hs,e] at b <;>
      nlinarith only [b,hm,hu,a,hp,hs,e,Nat.zero_le (p^i),Nat.zero_le k]

private lemma no_three {u v : ℕ} (hu : 0 < u) (ho : ¬2 ∣ u)
    (hp : P v = P u + 12)
    (hs : (v = u+6 ∧ S v = S u+4) ∨ (v = u+12 ∧ S v = S u+12 ∧ 3 < u))
    (hd : 3 ∣ u) : False := by
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨l,rfl⟩ : 3 ∣ v := by omega
  by_cases hk : 3 ∣ k
  · exact mix (by omega : 0 < k) (by omega) hk (by omega : 0 < l)
      ⟨by omega,by omega⟩ (by omega)
  by_cases hl : 3 ∣ l
  · exact mix (by omega : 0 < l) (by omega) hl (by omega : 0 < k)
      ⟨by omega,hk⟩ (by omega)
  rw [Nat.totient_mul (Nat.prime_three.coprime_iff_not_dvd.mpr hk),
      Nat.totient_mul (Nat.prime_three.coprime_iff_not_dvd.mpr hl), show P 3 = 2 by decide] at hp
  rw [smul' (Nat.prime_three.coprime_iff_not_dvd.mpr hk),
      smul' (Nat.prime_three.coprime_iff_not_dvd.mpr hl), show S 3 = 4 by decide] at hs
  exact equal_three (by omega : 1 < k) ⟨by omega,hk⟩ (l := l) ⟨by omega,hl⟩
    (by omega) (by omega)


/-! ## The surviving residue class -/

private lemma pair_dvd {m c : ℕ} (h : ∀ a b : ℕ, a*b = m → c ∣ a+b) :
    c ∣ S m + S m := by
  rw [sigma_one_apply]
  have he := Nat.sum_div_divisors m (fun i => i)
  nth_rw 1 [← he]
  rw [← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d hd => h _ _ (Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1)

private lemma sigma3 {m : ℕ} (h : m % 3 = 2) : 3 ∣ S m := by
  have hh : 3 ∣ S m + S m := by
    apply pair_dvd
    intro a b e
    rw [← e,Nat.mul_mod] at h
    have ha := Nat.mod_lt a (by decide : 0 < 3)
    interval_cases x : a % 3 <;> omega
  omega

private lemma sigma2 {m : ℕ} (h : m % 4 = 3) : 2 ∣ S m := by
  have hh : 4 ∣ S m + S m := by
    apply pair_dvd
    intro a b e
    rw [← e,Nat.mul_mod] at h
    have ha := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases x : a % 4 <;> omega
  omega

private lemma five_mod (i : ℕ) : 5^i % 24 = 1 ∨ 5^i % 24 = 5 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ,Nat.mul_mod]; omega

set_option maxHeartbeats 800000 in
private lemma not_power_right {u v : ℕ} (hu : 1 < u) (ru : Rough u) (rv : Rough v)
    (hv : v % 3 = 1) (e : v = u + 6) (hp : P v = P u + 12) (hs : S v = S u + 4)
    (nu : ¬Power u) (nv : Power v) : False := by
  have fu := four hu ru.1 nu
  obtain ⟨p,i,hp',he⟩ := nv
  have hr := base_rough rv he
  have g := sg hp' (i+1)
  obtain ⟨a,b⟩ := power_id hp' i
  rw [← he] at g a b
  have hi : 2 ≤ i := by
    have h := (bounds u).1
    by_contra! h'
    have f : v + p^i + 4 ≤ S v := by omega
    have d := Nat.pow_le_pow_right hp'.pos (show i ≤ 1 by omega)
    rw [pow_one] at d
    nlinarith only [Nat.mul_le_mul_right (p-1) f, g,d,hp'.two_le,
      show p^i*p = v by rw [he,pow_succ], Nat.sub_add_cancel hp'.one_le,
      congrArg (v * ·) (Nat.sub_add_cancel hp'.one_le),
      congrArg (p^i * ·) (Nat.sub_add_cancel hp'.one_le)]
  have h4 : 4 ∣ p-1 := by
    have hc : Nat.Coprime 4 (p^i) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hr.1).pow_left 2).pow_right i
    apply (hc.dvd_mul_left).mp
    rw [← Nat.totient_prime_pow_succ hp' i, ← he]
    omega
  have h13 : 13 ≤ p := by
    have h5 := hr.five hp'.one_lt
    by_contra! hh
    have : p = 5 := by unfold Rough at hr; omega
    subst p
    have h := five_mod (i+1)
    rw [← he] at h
    have := sigma2 (m := u) (by omega)
    norm_num at g
    omega
  have hv' : 2197 ≤ v := by
    rw [he]
    exact (Nat.pow_le_pow_left h13 3).trans (Nat.pow_le_pow_right hp'.pos (by omega))
  have s := sigma_bound hp' (i+1) 12 h13
  rw [← he] at s
  rcases power_or_many hu nu with h | h
  · have c : S v = v + p^i + 6 := by omega
    have h2 := Nat.pow_le_pow_right hp'.pos hi
    rw [c] at g
    nlinarith only [g,show p^i*p = v by rw [he,pow_succ], h13,h2,Nat.mul_le_mul_left p h13,
      congrArg (v * ·) (Nat.sub_add_cancel hp'.one_le),
      congrArg (p^i * ·) (Nat.sub_add_cancel hp'.one_le),
      Nat.sub_add_cancel hp'.one_le]
  · have hm := (many_bounds ru h).2.2 (by omega)
    rw [hp,hs,e] at b
    have h3 := Nat.pow_le_pow_right hp'.pos (show 1 ≤ i by omega)
    rw [pow_one] at h3
    nlinarith only [b,hm,s,a,hp,hs,e,h3,h13]

/-- Two distinct primes, both 3 modulo 4. -/
def TwoBases (m : ℕ) :=
  ∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧
    m = p^(i+1) * q^(j+1)

private lemma base_mod {p i : ℕ} (hp : p.Prime) (ho : ¬2 ∣ p^(i+1))
    (hf : ¬4 ∣ P (p^(i+1))) : p % 4 = 3 := by
  have he : ¬2 ∣ p := fun d => ho (by rw [pow_succ]; exact dvd_mul_of_dvd_right d _)
  have hc : ¬4 ∣ p-1 := fun d => hf (by
    rw [Nat.totient_prime_pow_succ hp]
    exact dvd_mul_of_dvd_right d _)
  omega

private lemma two_bases {m : ℕ} (hr : Rough m) (hm : ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧ m = a*b)
    (hf : ¬8 ∣ P m) :
    TwoBases m := by
  obtain ⟨a,b,ha,hb,hc,rfl⟩ := hm
  have oa := (hr.of_dvd (Nat.dvd_mul_right a b)).1
  have ob := (hr.of_dvd (Nat.dvd_mul_left b a)).1
  have ea := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.totient_even (n := a) (by omega)))
  have eb := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.totient_even (n := b) (by omega)))
  rw [Nat.totient_mul hc] at hf
  have fa : ¬4 ∣ P a := fun d => hf (mul_dvd_mul d eb)
  have fb : ¬4 ∣ P b := fun d => hf (mul_dvd_mul ea d)
  obtain ⟨p,i,hp,rfl⟩ := of_not_not (mt (four ha oa) fa)
  obtain ⟨q,j,hq,rfl⟩ := of_not_not (mt (four hb ob) fb)
  have hne : p ≠ q := by
    have h := hc.of_dvd (show p ∣ p^(i+1) by rw [pow_succ]; exact Nat.dvd_mul_left _ _)
      (show q ∣ q^(j+1) by rw [pow_succ]; exact Nat.dvd_mul_left _ _)
    exact (Nat.coprime_primes hp hq).mp h
  exact ⟨p,q,i,j,hp,hq,hne,base_mod hp oa fa,base_mod hq ob fb,rfl⟩

/-- Every even solution has residue 2 modulo 12. Both odd cores must
admit composite coprime splittings, and one uses just two bases, both
3 modulo 4. In particular that core has a repeated prime factor. -/
theorem even_restriction {n : ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (hp : Nat.totient (n+12) = Nat.totient n + 12)
    (hs : ArithmeticFunction.sigma 1 (n+12) = ArithmeticFunction.sigma 1 n + 12) :
    n % 12 = 2 ∧ ∃ u v : ℕ, n = 2*u ∧ n+12 = 2*v ∧
      Split u ∧ Split v ∧ (TwoBases u ∨ TwoBases v) := by
  have h4 : ¬4 ∣ n := no_four hn hp hs
  obtain ⟨u,rfl⟩ := he
  let v := u+6
  have ev : v = u+6 := rfl
  have e : 2*u+12 = 2*v := by dsimp [v]; omega
  have ou : ¬2 ∣ u := by omega
  have ov : ¬2 ∣ v := by omega
  rw [e,Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr ou),
    Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr ov),Nat.totient_two] at hp
  rw [e,smul' (Nat.prime_two.coprime_iff_not_dvd.mpr ou),
    smul' (Nat.prime_two.coprime_iff_not_dvd.mpr ov),show S 2 = 3 by decide] at hs
  have p : P v = P u + 12 := by omega
  have s : S v = S u + 4 := by omega
  have h3 : ¬3 ∣ u := no_three (by omega : 0 < u) ou (v := v) p (.inl ⟨rfl,s⟩)
  have rv : Rough v := ⟨ov,by omega⟩
  have ru : Rough u := ⟨ou,h3⟩
  have hv : v % 3 = 1 := by
    by_contra hv
    have := sigma3 (m := v) (by omega)
    have := sigma3 (m := u) (by omega)
    omega
  have hu : 1 < u := by
    by_contra! h
    have h1 : u = 1 := by omega
    have := Nat.totient_le v
    omega
  have nu : ¬ Power u := by
    rintro ⟨q,i,hq,eq⟩
    obtain ⟨a,b⟩ := power_id hq i
    rw [← eq] at a b
    have h := (bounds v).2
    rw [p,s,show v = u+6 by rfl] at h
    nlinarith only [h,b,(bounds u).1,Nat.totient_le u,a,Nat.zero_le u]
  have nv := not_power_right hu ru rv hv rfl p s nu
  have mv : Split v := by
    rcases power_or_many (by omega : 1 < v) nv with h | h
    · have := (bounds u).1; omega
    · exact h
  have mu : Split u := by
    rcases power_or_many hu nu with h | h
    · have := (many_bounds rv mv).1; omega
    · exact h
  refine ⟨by omega,u,v,rfl,e,mu,mv,?_⟩
  by_cases h : 8 ∣ P u
  · obtain ⟨a,b,ha,hb,_,hc,he⟩ := mv
    exact .inr (two_bases rv ⟨a,b,ha,hb,hc,he⟩ (by omega))
  · obtain ⟨a,b,ha,hb,_,hc,he⟩ := mu
    exact .inl (two_bases ru ⟨a,b,ha,hb,hc,he⟩ h)


/-- The exclusion of three, with no parity hypothesis. -/
theorem not_three {n : ℕ} (hn : 3 < n)
    (hp : Nat.totient (n+12) = Nat.totient n + 12)
    (hs : ArithmeticFunction.sigma 1 (n+12) = ArithmeticFunction.sigma 1 n + 12) :
    ¬3 ∣ n ∧ ¬3 ∣ n+12 := by
  by_cases he : 2 ∣ n
  · have := (even_restriction (by omega) he hp hs).1
    omega
  have h3 : ¬3 ∣ n := no_three (by omega) he hp (.inr ⟨rfl,hs,hn⟩)
  omega


/-! ## The squarefree-triple obstruction -/

set_option maxHeartbeats 600000 in
/-- The two small primes have sum at most 4q/3. Here x = q-1, y = p+1,
t is the penultimate power of q, c is the largest of the three primes,
and k is the sum of the other two. -/
private lemma small_sum {k c q x y t L : ℕ} (qx : q = x+1)
    (hy : y ≤ q) (hq : 19 ≤ q) (ht : q^3 ≤ t)
    (hk : k ≤ 2*c) (hL : L ≤ k+c+2)
    (he : 2*x*L + y = (2*x+y)*t)
    (hd : k*c ≤ (x+y-1)*t + c + 6) : 3*k ≤ 4*q := by
  have hq2 := Nat.mul_le_mul_left q hq
  have hq3 := Nat.mul_le_mul_left (q*q) hq
  have hq4 : 16*q^2 + 16*q + 24 ≤ t := by nlinarith only [ht,hq2,hq3,hq]
  have hA : t ≤ k+c+2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*x by omega)
    nlinarith only [he,Nat.mul_le_mul_left y (show 1 ≤ t by omega),
      Nat.mul_le_mul_left x hL]
  have he' : 3*k*c ≤ 4*x*(k+c+3) + 3*c + 18 := by
    nlinarith only [he,hd, Nat.mul_le_mul_right t (show 3*(x+y-1) ≤ 2*(2*x+y) by omega),
      show 2*y ≤ 4*x by omega,Nat.mul_le_mul_left x hL]
  have hkc : k ≤ 4*q := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < c by omega)
    nlinarith only [he',Nat.mul_le_mul_left x hk,congrArg (· * c) qx,
      show 12*x + 18 ≤ 9*c by omega]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < c by omega)
  nlinarith only [he',Nat.mul_le_mul_left x hkc,congrArg (· * c) qx, qx,
    congrArg (· * q) qx,hA,hkc,hq4]

set_option maxHeartbeats 800000 in
/-- The integer gap tolerates discrepancies up to six in D and four in E. -/
theorem gap {a b c p q t L M : ℕ}
    (ha : 5 ≤ a) (hab : a < b) (hbc : b < c)
    (hp : p % 4 = 3) (hq : q % 4 = 3) (h : p < q) (hl : 19 ≤ q)
    (ht : q^3 ≤ t)
    (he : 2*(q-1)*L + (p+1) = (2*(q-1)+(p+1))*t)
    (hd : (a+b)*c + a*b + 1 = M + (a+b+c))
    (hL : a+b+c ≤ L+2 ∧ L ≤ a+b+c+2)
    (hM : M ≤ (q+p-1)*t+6 ∧ (q+p-1)*t ≤ M+6) : False := by
  let k := a+b
  let x := q-1
  let y := p+1
  let z := q+p-1
  let K := k-1
  have ek : K+1 = k := by unfold K k; omega
  have qx : q = x+1 := by unfold x; omega
  have hy : y ≤ q := by unfold y; omega
  have hz : z = x+y-1 := by unfold z x y; omega
  change 2*x*L + y = (2*x+y)*t at he
  change k*c + a*b + 1 = M + (k+c) at hd
  change k+c ≤ L+2 ∧ L ≤ k+c+2 at hL
  change M ≤ z*t+6 ∧ z*t ≤ M+6 at hM
  have hkab : k ≤ a*b+1 := by unfold k; nlinarith
  have hk : 3*k ≤ 4*q := small_sum qx hy hl ht (by unfold k; omega)
    hL.2 he (by rw [← hz]; omega)
  let U := K*(2*x+y)
  let V := 2*x*z
  have ident : U*t + 2*x*(a*b+1) + 2*x*K*(k+c) =
      2*x*M + 2*x*k^2 + K*y + 2*x*K*L := by
    unfold U
    nlinarith only [congrArg (K * ·) he,congrArg (2*x * ·) hd,
      congrArg (· * (x*c)) ek, congrArg (· * (x*k)) ek]
  have hlt : V < U := by
    by_contra! hle
    have hab' : a*b+1+2*K+6 < k^2 := by
      have ek' : K+1 = a+b := ek
      unfold k
      nlinarith only [Nat.mul_le_mul_left a ha,Nat.mul_le_mul_left b (ha.trans hab.le),
        Nat.zero_le (a*b),ha,hab,ek']
    have hv : U*t ≤ 2*x*z*t := Nat.mul_le_mul_right t hle
    nlinarith only [ident,hv,Nat.mul_le_mul_left (2*x*K) hL.1,Nat.mul_le_mul_left (2*x) hM.2,
      Nat.mul_lt_mul_of_pos_left hab' (show 0 < 2*x by omega),Nat.zero_le (K*y)]
  have du : 4 ∣ U := dvd_mul_of_dvd_right (by unfold x y; omega : 4 ∣ 2*x+y) _
  have dv : 4 ∣ V := dvd_mul_of_dvd_left (by unfold x; omega : 4 ∣ 2*x) _
  have heq : V+4 ≤ U := by omega
  have htop : 2*x*k^2 + K*y + 4*x*K + 12*x < 4*t := by
    have hk' : 3*K ≤ 4*q := by omega
    nlinarith only [Nat.mul_le_mul_left x (Nat.mul_le_mul hk hk),Nat.mul_le_mul hk' hy,
      Nat.mul_le_mul hk' (show x ≤ q by omega),
      congrArg (· * (q*q)) qx,ht,Nat.mul_le_mul_left q hl,
      Nat.mul_le_mul_left (q*q) hl, qx,hl]
  unfold V at heq
  nlinarith only [htop,ident,Nat.mul_le_mul_right t heq,Nat.zero_le (2*x*(a*b+1)),
    Nat.mul_le_mul_left (2*x*K) hL.2,Nat.mul_le_mul_left (2*x) hM.1]

/-! ## Comparing a squarefree triple with its partner

For m = abc put M = m - φ(m) and A = a + b + c. Then σ(m) = m + M + 2A.
A strengthened Cauchy bound M² ≥ 3φ(m)(A+3) gives 4(T² - φ(T)σ(T)) ≥ D²
for D = T - φ(T), even for the unequal jumps in the odd cores.
-/

set_option maxHeartbeats 600000 in
private lemma cauchy {r s w : ℕ} (h : 4 ≤ r) (g : 6 ≤ s) (f : 10 ≤ w) :
    3*(r*s*w)*(r+s+w+6) ≤ (r*s+r*w+s*w+r+s+w+1)^2 ∧
    6*(r+s+w+3) ≤ r*s+r*w+s*w+r+s+w+1 := by
  let X := r+s+w
  let Y := r*s+r*w+s*w
  have h1 : 3*(r*s*w)*X ≤ Y^2 := by
    unfold X Y
    nlinarith only [sq_nonneg ((r:ℤ)*s-r*w),sq_nonneg ((r:ℤ)*w-s*w),
      sq_nonneg ((s:ℤ)*w-r*s)]
  have h2 : 9*(r*s*w) ≤ Y*X := by
    unfold X Y
    have aux (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by nlinarith only [sq_nonneg ((a:ℤ)-b)]
    nlinarith only [Nat.mul_le_mul_left r (aux s w), Nat.mul_le_mul_left s (aux r w),
      Nat.mul_le_mul_left w (aux r s)]
  constructor
  · change 3*(r*s*w)*(X+6) ≤ (Y + r + s + w + 1)^2
    rw [show Y + r + s + w + 1 = Y + X + 1 by unfold X; ring]
    nlinarith only [h1,h2,Nat.zero_le X,Nat.zero_le Y,Nat.zero_le (X^2)]
  · nlinarith only [Nat.mul_le_mul_left r g, Nat.mul_le_mul_left s f, Nat.mul_le_mul_left w h,
      Nat.mul_le_mul_left w g, Nat.mul_le_mul_left r f, Nat.mul_le_mul_left s h, h,g,f,
      Nat.mul_le_mul_left (r-4) f,congrArg (· * w) (Nat.sub_add_cancel h),
      Nat.mul_le_mul_left (s-6) f,congrArg (· * w) (Nat.sub_add_cancel g),
      Nat.sub_add_cancel h,Nat.sub_add_cancel g]

private lemma transfer {m T D M A L : ℕ}
    (h : P T ≤ P m + 12) (hm : 240 ≤ P m) (hc : 3*P m*(A+3) ≤ M^2)
    (hA : 23 ≤ A) (ha : 6*A ≤ M) (hd : M ≤ D+6) (he : L ≤ A+2)
    (hp : P T + D = T) (hs : S T = T + D + 2*L) :
    4*P T*S T + D^2 ≤ 4*T^2 := by
  have hd' : 132 ≤ D := by omega
  have hh : 8*P T*L ≤ 3*D^2 := by
    nlinarith only [Nat.mul_le_mul_right L h, Nat.mul_le_mul_left (P m) he,
      Nat.mul_le_mul hd hd, hm,hc,he,ha,hd,hd', Nat.mul_le_mul_left D hd']
  rw [hs]
  nlinarith only [hh,congrArg (· ^ 2) hp,congrArg (P T * ·) hp]

private lemma singleton {p q z X Y : ℕ} (hp : 7 ≤ p) (hq : p+4 ≤ q)
    (hz : z+1 = p+q) (hx : p ≤ X) (hy : 1 ≤ Y)
    (loss : (z*X*Y)^2 + 4*X*Y ≤ 4*X*Y*(p^2*X+q^2*Y)) : False := by
  have h1 : 4*p^3 + 4*q^2 < p*z^2 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show z = 17 + 2*r + s by omega]
    nlinarith only [Nat.zero_le r, Nat.zero_le s, Nat.zero_le (r*s), Nat.zero_le (r^2*s),
      Nat.zero_le (r*s^2), Nat.zero_le (r^2), Nat.zero_le (s^2)]
  have h2 : z^2*X*Y + 4 ≤ 4*(p^2*X+q^2*Y) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < X) (by omega : 0 < Y))
    nlinarith only [loss]
  nlinarith only [Nat.mul_le_mul_left p h2,Nat.mul_le_mul_right (X*Y) h1.le,
    Nat.mul_le_mul_left (p^3*X) hy, Nat.mul_le_mul_left (q^2*Y) hx,hp]

set_option maxHeartbeats 800000 in
private lemma sorted_loss {p q i j D : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h7 : 7 ≤ p) (hg : p+4 ≤ q)
    (hd : P (p^(i+1)*q^(j+1)) + D = p^(i+1)*q^(j+1))
    (hf : 4*P (p^(i+1)*q^(j+1))*S (p^(i+1)*q^(j+1)) + D^2 ≤
      4*(p^(i+1)*q^(j+1))^2) :
    i = 0 ∧ D = (q+p-1)*q^j := by
  have hc := (((Nat.coprime_primes hp hq).mpr (by omega)).pow_left (i+1)).pow_right (j+1)
  rw [Nat.totient_mul hc] at hd hf
  rw [smul' hc] at hf
  obtain ⟨ap,bp⟩ := power_id hp i
  obtain ⟨aq,bq⟩ := power_id hq j
  let z := q+p-1
  have hz : z+1 = p+q := by unfold z; omega
  have de : D = z*p^i*q^j := by
    have e1 := congrArg (· * P (q^(j+1))) ap
    have e2 := congrArg (p ^ (i+1) * ·) aq
    have e3 := congrArg (p ^ i * ·) aq
    rw [pow_succ p] at e1 e2
    rw [pow_succ q] at e1 e2 e3
    rw [pow_succ p,pow_succ q] at hd
    nlinarith only [hd,e1,e2,e3,congrArg (· * (p^i*q^j)) hz]
  have hi : i = 0 := by
    by_contra e
    have hx := Nat.pow_le_pow_right hp.pos (show 1 ≤ i by omega)
    rw [pow_one] at hx
    apply singleton h7 hg hz hx (show 1 ≤ q^j from Nat.pow_pos hq.pos)
    have e1 := congrArg (· * (P (q^(j+1))*S (q^(j+1)))) bp
    have e2 := congrArg ((p^(i+1))^2 * ·) bq
    have e3 := congrArg (p^i * ·) bq
    rw [de] at hf
    simp only [pow_succ] at e1 e2 e3 hf
    nlinarith only [e1,e2,e3,hf]
  exact ⟨hi,by simpa [hi,z] using de⟩

set_option maxHeartbeats 800000 in
private lemma last_shape {a b c p q j D M L : ℕ} (ha : 5 ≤ a) (hab : a < b) (hbc : b < c)
    (hp : p.Prime) (hq : q.Prime) (h7 : 7 ≤ p) (h4 : p % 4 = 3)
    (hq4 : q % 4 = 3) (hg : p+4 ≤ q)
    (hd : (a+b)*c + a*b + 1 = M+(a+b+c))
    (hL : a+b+c ≤ L+2 ∧ L ≤ a+b+c+2)
    (hM : M ≤ D+6 ∧ D ≤ M+6)
    (de : D = (q+p-1)*q^j)
    (hs : S (p*q^(j+1)) = p*q^(j+1) + D + 2*L)
    (h8 : ¬8 ∣ S (p*q^(j+1))) : False := by
  have hc := ((Nat.coprime_primes hp hq).mpr (by omega)).pow_right (j+1)
  rw [smul' hc,prime_sum hp] at hs h8
  have hp11 : 11 ≤ p := by
    have hh : ¬8 ∣ p+1 := fun d => h8 (dvd_mul_of_dvd_left d _)
    omega
  have hq19 : 19 ≤ q := by
    have : q ≠ 15 := by rintro rfl; exact (by decide : ¬Nat.Prime 15) hq
    omega
  have hh : 2*(q-1)*L + (p+1) = (2*(q-1)+(p+1))*q^j := by
    have e1 := congrArg (· * (q-1)) hs
    have e2 := congrArg ((p+1) * ·) (sg hq (j+1))
    rw [de,pow_succ] at e1
    rw [pow_succ] at e2
    have eq : q-1+1 = q := by omega
    have ez : q+p-1 = (q-1)+p := by omega
    rw [ez] at e1
    -- Replace q by x+1 in the product terms, keeping the power fixed.
    generalize q^j = t at e1 e2 ⊢
    generalize q-1 = x at e1 e2 eq ⊢
    rw [← eq] at e1 e2
    nlinarith only [e1,e2]
  rw [de] at hM
  by_cases hj : 3 ≤ j
  · exact gap ha hab hbc h4 hq4 (by omega)
      hq19 (Nat.pow_le_pow_right hq.pos hj) hh hd hL hM
  have hj' : j ≤ 2 := by omega
  interval_cases j
  · rw [pow_zero,mul_one] at hh
    nlinarith only [hh,Nat.mul_le_mul_left (q-1) (show 2 ≤ L by omega),
      show 1 ≤ q-1 by omega]
  · rw [pow_one] at hh hM
    have hA : 2*L ≤ 3*q := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < q-1 by omega)
      nlinarith only [hh,Nat.mul_le_mul_left (q-1) (show p+1 ≤ q by omega),
        congrArg ((p+1) * ·) (Nat.sub_add_cancel hq.one_le)]
    have hB : q^2 ≤ (a+b)*c + a*b := by
      nlinarith only [hd,hM.2,Nat.mul_le_mul_right q (show q ≤ q+p-1 by omega),
        show 8 ≤ a+b+c by omega]
    have hA' : 2*(a+b+c) ≤ 3*q+4 := by omega
    nlinarith only [Nat.mul_le_mul hA' hA',hB,Nat.mul_le_mul_left q hq19,hq19,sq_nonneg ((a:ℤ)-b),
      sq_nonneg ((a:ℤ)-c),sq_nonneg ((b:ℤ)-c),Nat.mul_le_mul hq19 hq19]
  · have hq2 := sigma2 (m := q^(2+1)) (by
      rw [show q^(2+1) = q*q*q by ring,Nat.mul_mod,Nat.mul_mod q q,hq4])
    exact h8 (mul_dvd_mul (by omega : 4 ∣ p+1) hq2)

/-- The partner of an odd squarefree triple cannot have the two-base shape. -/
private lemma two_impossible {a b c T D M L : ℕ} (ha : 5 ≤ a) (hab : a < b) (hbc : b < c)
    (hd : (a+b)*c + a*b + 1 = M+(a+b+c))
    (hL : a+b+c ≤ L+2 ∧ L ≤ a+b+c+2)
    (hM : M ≤ D+6 ∧ D ≤ M+6)
    (hp : P T + D = T) (hs : S T = T + D + 2*L)
    (h8 : ¬8 ∣ S T) (hf : 4*P T*S T + D^2 ≤ 4*T^2)
    (hr : Rough T) (ht : TwoBases T) : False := by
  obtain ⟨p,q,i,j,pP,qP,pg,p4,q4,rfl⟩ : ∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧
      p < q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ T = p^(i+1)*q^(j+1) := by
    obtain ⟨p,q,i,j,pP,qP,pq,p4,q4,he⟩ := ht
    rcases lt_or_gt_of_ne pq with h|h
    · exact ⟨p,q,i,j,pP,qP,h,p4,q4,he⟩
    · exact ⟨q,p,j,i,qP,pP,h,q4,p4,he.trans (mul_comm _ _)⟩
  have h5 := (base_rough (hr.of_dvd (Nat.dvd_mul_right _ _)) (rfl : p^(i+1) = _)).five pP.one_lt
  have h7 : 7 ≤ p := by omega
  have hg : p+4 ≤ q := by omega
  obtain ⟨hi,de⟩ := sorted_loss pP qP h7 hg hp hf
  subst i
  rw [pow_one] at hs h8
  exact last_shape ha hab hbc pP qP h7 p4 q4 hg hd hL hM de hs h8

private def Close (m T : ℕ) :=
  (P T = P m + 12 ∧ ((T = m+6 ∧ S T = S m+4) ∨ (T = m+12 ∧ S T = S m+12))) ∨
  (P m = P T + 12 ∧ ((m = T+6 ∧ S m = S T+4) ∨ (m = T+12 ∧ S m = S T+12)))

private lemma move_defects {m T M A : ℕ} (h : Close m T)
    (hd : P m + M = m) (hs : S m = m + M + 2*A) :
    ∃ D L : ℕ, P T + D = T ∧ S T = T + D + 2*L ∧
      (M ≤ D+6 ∧ D ≤ M+6) ∧ (A ≤ L+2 ∧ L ≤ A+2) := by
  have := Nat.totient_le T
  have := (bounds T).1
  unfold Close at h
  refine ⟨T - P T, (S T + P T - 2*T)/2, ?_⟩
  omega

set_option maxHeartbeats 1000000 in
private lemma triple {m T a b c : ℕ} (hm : Rough m) (ht : Rough T)
    (ht1 : 1 < T) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a < b) (hbc : b < c) (h : m = a*b*c)
    (jump : Close m T) : False := by
  have ha5 := (hm.of_dvd (show a ∣ m by rw [h]; exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _)).five ha.one_lt
  have hb' := hb.eq_two_or_odd
  have hc' := hc.eq_two_or_odd
  have ha' := ha.eq_two_or_odd
  have hb7 : 7 ≤ b := by omega
  have hc11 : 11 ≤ c := by
    have : c ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hc
    omega
  have cab := (Nat.coprime_primes ha hb).mpr hab.ne
  have cac := (Nat.coprime_primes ha hc).mpr (hab.trans hbc).ne
  have cbc := (Nat.coprime_primes hb hc).mpr hbc.ne
  let r := a-1
  let s := b-1
  let w := c-1
  let M := r*s+r*w+s*w+r+s+w+1
  have ra : a = r+1 := by unfold r; omega
  have sb : b = s+1 := by unfold s; omega
  have wc : c = w+1 := by unfold w; omega
  have pm : P m = r*s*w := by
    rw [h,Nat.totient_mul (cac.mul_left cbc),Nat.totient_mul cab,Nat.totient_prime ha,
      Nat.totient_prime hb,Nat.totient_prime hc]
  have sm : S m = (a+1)*(b+1)*(c+1) := by
    rw [h,smul' (cac.mul_left cbc),smul' cab,prime_sum ha,prime_sum hb,prime_sum hc]
  have hm8 : 8 ∣ P m := by
    rw [pm]
    exact mul_dvd_mul (mul_dvd_mul (by omega : 2 ∣ r) (by omega : 2 ∣ s)) (by omega : 2 ∣ w)
  have sm8 : 8 ∣ S m := by
    rw [sm]
    exact mul_dvd_mul (mul_dvd_mul (by omega : 2 ∣ a+1) (by omega : 2 ∣ b+1)) (by omega : 2 ∣ c+1)
  have pm240 : 240 ≤ P m := by
    rw [pm]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : 4 ≤ r) (by omega : 6 ≤ s)) (by omega : 10 ≤ w)
  have hd : (a+b)*c + a*b + 1 = M+(a+b+c) := by
    unfold M
    rw [ra,sb,wc]; ring
  have d : P m + M = m := by
    rw [pm,h,ra,sb,wc]
    unfold M
    ring
  have e : S m = m + M + 2*(a+b+c) := by
    rw [sm,h,ra,sb,wc]
    unfold M
    ring
  have cs : 3*P m*(a+b+c+3) ≤ M^2 ∧ 6*(a+b+c) ≤ M := by
    rw [pm,show a+b+c = r+s+w+3 by omega,show r+s+w+3+3 = r+s+w+6 by omega]
    exact cauchy (by omega) (by omega) (by omega)
  obtain ⟨D,L,pt,st,dd,dl⟩ := move_defects jump d e
  unfold Close at jump
  have loss := transfer (by omega : P T ≤ P m + 12) pm240 cs.1 (by omega) cs.2 dd.1 dl.2 pt st
  have d4 : 4 < D := by omega
  have np : ¬Power T := by
    rintro ⟨p,i,hp,rfl⟩
    obtain ⟨pd,pf⟩ := power_id hp i
    nlinarith only [loss,pf,pd,pt,d4,Nat.mul_lt_mul_of_pos_left d4 (by omega : 0 < D)]
  have tb : TwoBases T := by
    obtain ⟨x,y,hx,hy,co,eq⟩ := (split_num ht1).resolve_left np
    exact two_bases ht ⟨x,y,hx,hy,co,eq⟩ (by omega)
  exact two_impossible ha5 hab hbc hd dl dd pt st (by omega) loss ht tb

/-- Neither member of an odd solution pair can be a product of three distinct
primes, listed in increasing order. There is no assumption on the partner. -/
theorem no_squarefree_triple {n : ℕ} (hn : 3 < n) (ho : ¬2 ∣ n)
    (hp : Nat.totient (n+12) = Nat.totient n + 12)
    (hs : ArithmeticFunction.sigma 1 (n+12) = ArithmeticFunction.sigma 1 n + 12)
    (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a < b) (hbc : b < c) :
    n ≠ a*b*c ∧ n+12 ≠ a*b*c := by
  obtain ⟨h,h'⟩ := not_three hn hp hs
  have rn : Rough n := ⟨ho,h⟩
  have rs : Rough (n+12) := ⟨by omega,h'⟩
  constructor
  · intro eq
    exact triple rn rs (by omega) ha hb hc hab hbc eq (.inl ⟨hp,.inr ⟨rfl,hs⟩⟩)
  · intro eq
    exact triple rs rn (by omega) ha hb hc hab hbc eq (.inr ⟨hp,.inr ⟨rfl,hs⟩⟩)


/-- The same obstruction applies after stripping the factor two from
both members of an even pair. -/
theorem no_even_core_triple {n : ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (hp : Nat.totient (n+12) = Nat.totient n + 12)
    (hs : ArithmeticFunction.sigma 1 (n+12) = ArithmeticFunction.sigma 1 n + 12)
    (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a < b) (hbc : b < c) :
    n ≠ 2*(a*b*c) ∧ n+12 ≠ 2*(a*b*c) := by
  have hm := (even_restriction hn he hp hs).1
  obtain ⟨u,rfl⟩ := he
  let v := u+6
  have ev : v = u+6 := rfl
  have e : 2*u+12 = 2*v := by omega
  have ru : Rough u := ⟨by omega,by omega⟩
  have rv : Rough v := ⟨by omega,by omega⟩
  rw [e,Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr ru.1),
    Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr rv.1),Nat.totient_two] at hp
  rw [e,smul' (Nat.prime_two.coprime_iff_not_dvd.mpr ru.1),
    smul' (Nat.prime_two.coprime_iff_not_dvd.mpr rv.1),show S 2 = 3 by decide] at hs
  have hu : 1 < u := by have := Nat.totient_le v; omega
  constructor
  · intro eq
    exact triple ru rv (by omega) ha hb hc hab hbc (by omega)
      (.inl ⟨by omega,.inl ⟨ev,by omega⟩⟩)
  · intro eq
    exact triple rv ru hu ha hb hc hab hbc (by omega)
      (.inr ⟨by omega,.inl ⟨ev,by omega⟩⟩)


private lemma repeated_sigma {u p q : ℕ} (e : u = p*q^2) (hu : ¬2 ∣ u)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    S u % 4 = (u+1) % 4 := by
  subst u
  have op : ¬2 ∣ p := fun d => hu (dvd_mul_of_dvd_left d _)
  have oq : ¬2 ∣ q := fun d => hu (dvd_mul_of_dvd_right (by rw [pow_two]; exact dvd_mul_of_dvd_left d _) _)
  have qm : q^2 % 4 = 1 := by
    rw [pow_two,Nat.mul_mod]
    rcases (by omega : q%4 = 1 ∨ q%4 = 3) with e|e <;> rw [e]
  have sq : S (q^2) = q^2 + q + 1 := by
    have e := Nat.sub_add_cancel hq.one_le
    have h : S (q^2) * (q-1) = (q^2 + q + 1) * (q-1) := by
      nlinarith only [sg hq 2,e,congrArg (q * ·) e,congrArg (q^2 * ·) e]
    exact Nat.eq_of_mul_eq_mul_right (by have := hq.two_le; omega : 0 < q-1) h
  rw [smul' (((Nat.coprime_primes hp hq).mpr hne).pow_right 2),prime_sum hp,sq,
    Nat.mul_mod,Nat.add_mod (p*q^2) 1 4,Nat.mul_mod p (q^2) 4,qm]
  rcases (by omega : (p+1)%4 = 0 ∨ (p+1)%4 = 2) with e|e <;> rw [e] <;> omega

/-- After excluding squarefree triples, the only possible odd cores of
multiplicity three have shape pq². They cannot occur on both sides. -/
theorem not_two_repeated_triples {n : ℕ} (hn : 0 < n)
    (hp : Nat.totient (n+12) = Nat.totient n + 12)
    (hs : ArithmeticFunction.sigma 1 (n+12) = ArithmeticFunction.sigma 1 n + 12)
    {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (h : p ≠ q) (g : r ≠ s)
    (e : n = 2*(p*q^2)) (f : n+12 = 2*(r*s^2)) : False := by
  have h4 : ¬4 ∣ n := no_four hn hp hs
  have ou : ¬2 ∣ p*q^2 := by omega
  have ov : ¬2 ∣ r*s^2 := by omega
  have a := repeated_sigma rfl ou pp pq h
  have b := repeated_sigma rfl ov pr ps g
  rw [f,e,smul' (Nat.prime_two.coprime_iff_not_dvd.mpr ou),
    smul' (Nat.prime_two.coprime_iff_not_dvd.mpr ov),show S 2 = 3 by decide] at hs
  omega

end McCranieTwelve
