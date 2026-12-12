import Conjectures.BalancedArrays.Disk

/-! Locating negative zeros using alternating sums, then exhausting a disk
by back-substitution. Coefficient ratios here have zero-based indices. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {p : ℝ[X]} {s : ℕ} {u : ℕ → ℝ} {T L : ℝ}

def R (p : ℝ[X]) (i : ℕ) := p.coeff (i+1) / p.coeff i

structure Regular (p : ℝ[X]) : Prop where
  pos : ∀ i, i ≤ p.natDegree → 0 < p.coeff i
  anti : Antitone (R p)

theorem Regular.nn (h : Regular p) (i : ℕ) : 0 ≤ p.coeff i := by
  rcases le_or_gt i p.natDegree with hi|hi
  · exact (h.pos _ hi).le
  rw [coeff_eq_zero_of_natDegree_lt hi]

theorem Regular.rnn (h : Regular p) (i : ℕ) : 0 ≤ R p i := div_nonneg (h.nn _) (h.nn _)

theorem Regular.rpos (h : Regular p) {i : ℕ} (hi : i < p.natDegree) : 0 < R p i :=
  div_pos (h.pos _ hi) (h.pos _ hi.le)

theorem Regular.coeff_next (h : Regular p) (i : ℕ) : p.coeff (i+1) = R p i * p.coeff i := by
  unfold R
  rcases le_or_gt i p.natDegree with hi|hi
  · exact (div_mul_cancel₀ _ (h.pos _ hi).ne').symm
  simp [coeff_eq_zero_of_natDegree_lt hi, coeff_eq_zero_of_natDegree_lt (p:=p) (n:=i+1) (by omega)]

theorem Regular.tail (h : Regular p) (hs : s ≤ p.natDegree) : Disk.Tail p s (R p s) where
  pos := h.pos _ hs
  nn := fun _ _ => h.nn _
  step := fun i hi => by rw [h.coeff_next i]; exact mul_le_mul_of_nonneg_right (h.anti hi) (h.nn _)
  bnn := h.rnn _
  last := fun hi => by simp [R, coeff_eq_zero_of_natDegree_lt (p:=p) (n:=s+1) (by omega)]

def w (p : ℝ[X]) (t : ℝ) (i : ℕ) := p.coeff i * t^i

theorem Regular.w_step (h : Regular p) (t : ℝ) (i : ℕ) :
    w p t (i+1) = (R p i * t) * w p t i := by
  unfold w
  rw [h.coeff_next i, pow_succ]
  ring

theorem Regular.w_nn (h : Regular p) {t : ℝ} (ht : 0 < t) (i : ℕ) : 0 ≤ w p t i :=
  mul_nonneg (h.nn _) (by positivity)

theorem Regular.w_pos (h : Regular p) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i ≤ p.natDegree) :
    0 < w p t i := mul_pos (h.pos _ hi) (by positivity)

def alt (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, (-1:ℝ)^i * a i

theorem eval_alt (p : ℝ[X]) (t : ℝ) :
    p.eval (-t) = alt (w p t) (p.natDegree + 1) := by
  rw [eval_eq_sum_range]
  apply sum_congr rfl
  intro i _
  unfold w
  rw [neg_pow]
  ring

theorem alt_succ (a : ℕ → ℝ) (n : ℕ) :
    (-1:ℝ)^(n+1)*alt a (n+1) = -((-1:ℝ)^n*alt a n) - a n := by
  have hh : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; simp
  unfold alt
  rw [sum_range_succ, pow_succ]
  linear_combination -a n * hh

theorem alt_left (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (n : ℕ)
    (h : ∀ i, i+1 < n → a i ≤ a (i+1)) :
    (-1:ℝ)^n * alt a n ≤ 0 ∧
    (∀ i, n = i+1 → -a i ≤ (-1:ℝ)^n * alt a n) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt_succ]
    have ⟨hl,hu⟩ := ih (fun i hi => h i (by omega))
    constructor
    · cases n with
      | zero => simpa [alt] using ha 0
      | succ k => linarith [hu k rfl, h k (by omega)]
    intro i he
    have := Nat.succ.inj he
    subst i
    linarith

theorem alt_right (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (k n : ℕ)
    (h : ∀ i, k ≤ i → a (i+1) ≤ a i) :
    let S := (-1:ℝ)^k * (alt a (k+n) - alt a k)
    0 ≤ S ∧ S ≤ a k := by
  induction n generalizing k with
  | zero => simp [ha]
  | succ n ih =>
    have H := ih (k+1) (fun i hi => h i (by omega))
    have he : (-1:ℝ)^k * (alt a (k+(n+1)) - alt a k) =
        a k - (-1:ℝ)^(k+1) * (alt a (k+1+n) - alt a (k+1)) := by
      rw [show k+(n+1)=k+1+n by omega]
      linear_combination (-1) * alt_succ a k
    dsimp only
    rw [he]
    dsimp only at H
    constructor <;> linarith [h k le_rfl]

theorem alt_center (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (m D : ℕ) (hm : m ≤ D)
    (b : ℝ) (hb : 0 ≤ b) (hprev : ∀ i, m = i+1 → a i ≤ b)
    (hl : ∀ i, i+1 < m → a i ≤ a (i+1)) (hr : ∀ i, m+1 ≤ i → a (i+1) ≤ a i) :
    a m - b - a (m+1) ≤ (-1:ℝ)^m * alt a (D+1) := by
  have H : -b ≤ (-1:ℝ)^m * alt a m := by
    cases m with
    | zero => simpa [alt] using hb
    | succ i => exact (neg_le_neg (hprev i rfl)).trans ((alt_left a ha _ hl).2 i rfl)
  have J := (alt_right a ha (m+1) (D-m) hr).2
  rw [show m+1+(D-m)=D+1 by omega, pow_succ] at J
  have K := alt_succ a m
  rw [pow_succ] at K
  linarith

theorem Regular.center (h : Regular p) {t b c : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hbc : b+c < 1) {m : ℕ} (hm : m ≤ p.natDegree)
    (hl : ∀ i, m = i+1 → 1 ≤ b * (R p i * t)) (hr : R p m * t ≤ c) :
    0 < (-1:ℝ)^m * p.eval (-t) := by
  have hw := h.w_pos ht hm
  have H : ∀ i, i < m → 1 ≤ b * (R p i * t) := by
    intro i hi
    have := hl (m-1) (by omega)
    exact this.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h.anti (by omega)) ht.le) hb)
  rw [eval_alt]
  refine lt_of_lt_of_le ?_ (alt_center _ (h.w_nn ht) m _ hm (b*w p t m)
    (by positivity) ?_ ?_ ?_)
  · rw [h.w_step]
    nlinarith [mul_lt_mul_of_pos_right hbc hw, mul_le_mul_of_nonneg_right hr hw.le]
  · intro i he
    rw [he,h.w_step,← mul_assoc]
    exact le_mul_of_one_le_left (h.w_nn ht _) (hl i he)
  · intro i hi
    rw [h.w_step]
    apply le_mul_of_one_le_left (h.w_nn ht _)
    have hn := mul_nonneg (h.rnn i) ht.le
    nlinarith [H i (by omega)]
  intro i hi
  rw [h.w_step]
  apply mul_le_of_le_one_left (h.w_nn ht _)
  exact (mul_le_mul_of_nonneg_right (h.anti (show m ≤ i by omega)) ht.le).trans (by linarith)

structure Test (T L : ℝ) : Prop where
  low : 1 < L
  high : L ≤ 3/2
  gap : 5 ≤ T
  cost : L^2 < (L-1)*T

def Spaced (p : ℝ[X]) (s : ℕ) (T : ℝ) : Prop :=
  ∀ i < s, T * R p (i+1) ≤ R p i

structure Window (p : ℝ[X]) (s : ℕ) (L : ℝ) (u : ℕ → ℝ) : Prop where
  lo : ∀ i < s, 1 < L * (u i * R p i)
  hi : ∀ i < s, u i * R p i < L

theorem Test.signs (h : Test T L) (hp : Regular p) (hs : s ≤ p.natDegree)
    (hg : Spaced p s T) (i : ℕ) (hi : i < s) :
    0 < (-1:ℝ)^i * p.eval (-(1/(L*R p i))) ∧
    0 < (-1:ℝ)^(i+1) * p.eval (-(L/R p i)) := by
  have hr := hp.rpos (hi.trans_le hs)
  have hl : 0 < L := by linarith [h.low]
  have ht : 0 < T := by linarith [h.gap]
  have hc : L/T + 1/L < 1 := by
    field_simp
    linarith [h.cost]
  constructor
  · apply hp.center (by positivity) (show 0 ≤ L/T by positivity) (by positivity) hc
      (hi.le.trans hs)
    · intro j he
      subst i
      field_simp
      linarith [hg j (by omega)]
    field_simp
    exact le_rfl
  · apply hp.center (by positivity) (show 0 ≤ 1/L by positivity) (show 0 ≤ L/T by positivity)
      (by linarith) (hi.trans_le hs)
    · intro j he
      have := Nat.succ.inj he
      subst j
      field_simp
      exact le_rfl
    field_simp
    linarith [hg i hi]

theorem root_between {i : ℕ} {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < (-1:ℝ)^i * p.eval (-a))
    (hb : 0 < (-1:ℝ)^(i+1) * p.eval (-b)) :
    ∃ t, a < t ∧ t < b ∧ p.eval (-t) = 0 := by
  have hcont : Continuous fun t : ℝ => (-1:ℝ)^i * p.eval (-t) :=
    continuous_const.mul (p.continuous.comp continuous_neg)
  have hneg : (-1:ℝ)^i * p.eval (-b) < 0 := by rw [pow_succ] at hb; linarith
  obtain ⟨t,⟨hat,htb⟩,he⟩ := intermediate_value_Ioo' hab hcont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨hneg,ha⟩)
  exact ⟨t,hat,htb,(mul_eq_zero.mp he).resolve_left (by simp)⟩

theorem Test.root (h : Test T L) (hp : Regular p) (hs : s ≤ p.natDegree)
    (hg : Spaced p s T) (i : ℕ) (hi : i < s) :
    ∃ t, p.eval (-t) = 0 ∧ 1 < L * (t * R p i) ∧ t * R p i < L := by
  have hr := hp.rpos (hi.trans_le hs)
  have hl : 0 < L := by linarith [h.low]
  have hf : 1/(L*R p i) ≤ L/R p i := by
    field_simp
    nlinarith [h.low]
  have hh := h.signs hp hs hg i hi
  obtain ⟨t,ht,ht',he⟩ := root_between hf hh.1 hh.2
  exact ⟨t, he, by linarith [(div_lt_iff₀ (by positivity : 0 < L*R p i)).mp ht],
    (lt_div_iff₀ hr).mp ht'⟩

theorem Window.lt {q : ℝ[X]} {s' : ℕ} {v : ℕ → ℝ} (hu : Window p s L u)
    (hv : Window q s' L v) (hp : Regular p) (hq : Regular q)
    (hl : 1 < L) {i j : ℕ} (hi : i < s) (hj : j < s')
    (h : L^2 * R q j ≤ R p i) : u i < v j := by
  have h₁ := hu.hi i hi
  have h₂ := hv.lo j hj
  have ht : 0 < L := by linarith
  have hx : 0 < v j * R q j := pos_of_mul_pos_right (by linarith : 0 < L*(v j * R q j)) ht.le
  have hy := pos_of_mul_pos_left hx (hq.rnn _)
  apply lt_of_mul_lt_mul_right _ (hp.rnn i)
  linarith [mul_lt_mul_of_pos_left h₂ ht, mul_le_mul_of_nonneg_left h hy.le]

theorem Test.finish (h : Test T L) (hp : Regular p) (hs : s ≤ p.natDegree)
    (hg : Spaced p s T) (hr : ∀ i < s, p.eval (-u i) = 0)
    (hw : Window p s L u) : Initial p s u := by
  have hpos (i) (hi : i < s) : 0 < u i := by
    have H := hw.lo i hi
    have hl : 0 < L := by linarith [h.low]
    exact pos_of_mul_pos_left (pos_of_mul_pos_right (by linarith : 0 < L*(u i*R p i))
      hl.le) (hp.rnn _)
  have hi (i j) (hij : i < j) (hjs : j < s) : u i < u j := by
    apply hw.lt hw hp hp h.low (hij.trans hjs) hjs
    exact (mul_le_mul (show L^2 ≤ T by nlinarith [h.gap,h.high,h.low])
      (hp.anti hij) (hp.rnn _) (by linarith [h.gap])).trans (hg i (by omega))
  apply Disk.initial (hp.tail hs) hpos hi hr
  suffices hh : ∀ k ≤ s, (∑ i ∈ range k, u i)*R p k ≤ 3/8 from hh s le_rfl
  intro k hk
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ]
    have hb : 5 * R p (k+1) ≤ R p k :=
      (mul_le_mul_of_nonneg_right h.gap (hp.rnn _)).trans (hg k hk)
    have ht : 0 ≤ ∑ i ∈ range k, u i :=
      sum_nonneg fun i h => (hpos i (by simp at h; omega)).le
    linarith [mul_le_mul_of_nonneg_left hb ht,
      mul_le_mul_of_nonneg_left hb (hpos k hk).le,
      ih (by omega), hw.hi k hk, h.high]

theorem Test.locate (h : Test T L) (hp : Regular p) (hs : s ≤ p.natDegree)
    (hg : Spaced p s T) : ∃ u, Initial p s u ∧ Window p s L u := by
  choose! u hu using h.root hp hs hg
  have hw : Window p s L u :=
    ⟨fun i hi => (hu i hi).2.1, fun i hi => (hu i hi).2.2⟩
  exact ⟨u, h.finish hp hs hg (fun i hi => (hu i hi).1) hw, hw⟩

end
end BalancedArrays
