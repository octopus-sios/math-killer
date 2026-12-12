import Conjectures.BalancedArrays.Signs

/-!
Comparison at the first two roots without any table of signed differences.
Use x=d/(n+1), the decreasing empty-row probabilities g, and subtract g₁
times the new polynomial at its second root. The cubic error costs at most
(11/8) min(3,1/x)/(81/16) of the main term; the constant term at most
(11/8)²/(16(1-x)). Their sum is strictly below one.
-/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {n d r m : ℕ} {p q : ℝ[X]} {x t : ℝ} {i : ℕ}

theorem Loss.share_nonneg (h : Loss p q x) (hp : Regular p) (hq : Regular q)
    {j : ℕ} (hj : j ≤ q.natDegree) : 0 ≤ share p q j := by
  have he := hp.nn j
  rw [h.id] at he
  exact nonneg_of_mul_nonneg_left he (hq.pos j hj)

theorem Loss.mono (h : Loss p q x) (hp : Regular p) (hq : Regular q)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ q.natDegree) : share p q k ≤ share p q j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hj ih =>
    have hn := h.share_nonneg hp hq hk
    by_cases hlt : k < p.natDegree
    · exact le_trans ((le_mul_of_one_le_left hn (by linarith [h.nn] : 1 ≤ 1+x)).trans
        (h.drop k hlt)) (ih (by omega))
    have he := coeff_eq_zero_of_natDegree_lt (p:=p) (n:=k+1) (by omega)
    rw [h.id] at he
    rw [(mul_eq_zero.mp he).resolve_right (hq.pos _ hk).ne']
    exact h.share_nonneg hp hq (by omega)

def fall (p q : ℝ[X]) (t : ℝ) (i j : ℕ) := (share p q i - share p q j) * w q t j

theorem Loss.root_alt (h : Loss p q x) (ht : q.eval (-t) = 0) (i : ℕ) :
    p.eval (-t) = -alt (fall p q t i) (q.natDegree+1) := by
  rw [h.at_root ht i, alt, alt, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  unfold fall diff
  ring

theorem Loss.fall_nn (h : Loss p q x) (hp : Regular p) (hq : Regular q) (ht : 0 < t)
    {j : ℕ} (hj : i ≤ j) : 0 ≤ fall p q t i j := by
  by_cases hk : j ≤ q.natDegree
  · exact mul_nonneg (sub_nonneg.mpr (h.mono hp hq hj hk)) (hq.w_nn ht _)
  simp [fall,w,coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]

/-- A uniform decrease bound at the two low indices. -/
theorem Loss.main (h : Loss p q x) (hi : i < p.natDegree) (hi' : i ≤ 1)
    (hx : x ≤ 1/2) :
    x*(1-x) ≤ (1+x)*(share p q i - share p q (i+1)) ∧
    x ≤ 3*(share p q i - share p q (i+1)) := by
  have h₀ : 1-x ≤ share p q i := by
    have := h.low i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> norm_num at this <;> linarith [h.nn]
  have h₁ := mul_le_mul_of_nonneg_left h₀ h.nn
  have h₂ : x*(1-x) ≤ (1+x)*(share p q i - share p q (i+1)) := by
    linarith [h.drop i hi]
  refine ⟨h₂, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 1+x by linarith [h.nn])
  nlinarith [h.nn]

theorem Loss.fall_anti (h : Loss p q x) (hp : Regular p) (hq : Regular q) (ht : 0 < t)
    (hi : i < p.natDegree) (hi' : i ≤ 1) (hx : x ≤ 1/2)
    {j : ℕ} (hj : i < j) (hstep : 3*((j:ℝ)+1)*(R q j*t) ≤ 1) :
    fall p q t i (j+1) ≤ fall p q t i j := by
  by_cases hk : j+1 ≤ q.natDegree
  · have hm := (h.main hi hi' hx).2
    have hn : 0 ≤ share p q i - share p q (i+1) := by linarith [h.nn]
    have hu := h.low (j+1)
    push_cast at hu
    have hb : share p q i - share p q (j+1) ≤ 3*((j:ℝ)+1)*(share p q i - share p q (i+1)) := by
      linarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (j:ℝ)+1), h.high i]
    unfold fall
    rw [hq.w_step,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hq.w_nn ht _)
    linarith [h.mono hp hq (j:=i+1) (k:=j) hj (by omega),
      mul_le_mul_of_nonneg_right hb (mul_nonneg (hq.rnn j) ht.le),
      mul_le_mul_of_nonneg_right hstep hn]
  have hn := h.fall_nn hp hq ht hj.le
  simpa [fall,w,coeff_eq_zero_of_natDegree_lt (not_le.mp hk)] using hn

theorem later_tail (A : ℕ → ℝ) (k N : ℕ) (hk : k ≤ N)
    (h : ∀ i ≥ k, 0 ≤ A i) (hd : ∀ i ≥ k, A (i+1) ≤ A i) :
    0 ≤ (-1:ℝ)^k * (alt A N - alt A k) := by
  let B := fun i => A (k+i)
  have he (n) : alt B n = (-1:ℝ)^k * (alt A (k+n) - alt A k) := by
    unfold alt
    rw [sum_range_add,add_sub_cancel_left,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold B
    rw [pow_add,← mul_assoc,← mul_assoc,← mul_pow]
    simp
  have H := (alt_right B (fun i => h (k+i) (by omega)) 0 (N-k)
    (fun i _ => hd (k+i) (by omega))).1
  have hh : 0 ≤ alt B (N-k) := by simpa [alt] using H
  rwa [he, show k+(N-k)=N by omega] at hh

theorem budget (hx : 0 < x) (hx' : x ≤ 1/2)
    {g z y w₀ w₂ w₃ : ℝ} (hg : 1-x ≤ g) (hg' : (1+x)*g ≤ 1)
    (hz : (1+x)*z ≤ g) (hy : 0 ≤ y) (hy' : 1-x*3 ≤ y)
    (hw₀ : 0 ≤ w₀) (hw₀' : 16*(1+x)*w₀ ≤ (11/8)^2*w₂)
    (hw₂ : 0 < w₂) (hw₃ : 0 ≤ w₃)
    (hw₃' : (81/16)*(1+x)*w₃ ≤ (11/8)*w₂) :
    (1-g)*w₀ + (g-y)*w₃ < (g-z)*w₂ := by
  have hg₀ : 0 < g := by linarith
  have H : x*g ≤ (1+x)*(g-z) := by linarith
  have hz₀ : 0 < g-z := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) H) (by positivity)
  have h₁ : (1-x) * (1-g) ≤ (1+x)*(g-z) := by nlinarith
  have h₃ : (g-y) ≤ 3*(1+x)*(g-z) := by
    rcases le_total x (1/3) with h|h
    · have hgne : g ≤ 1 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hgne (show 0 ≤ 1-3*x by linarith)]
    nlinarith
  have h₄ : x*(g-y) ≤ (1+x)*(g-z) := by nlinarith
  let M := (g-z)*w₂
  have hm : 0 < M := by unfold M; positivity
  have c₀ : (1-x)*((1-g)*w₀) ≤ 121/1024*M := by
    unfold M
    linarith [mul_le_mul_of_nonneg_right h₁ hw₀, mul_le_mul_of_nonneg_left hw₀' hz₀.le]
  have c₃ : (g-y)*w₃ ≤ 22/27*M := by
    unfold M
    linarith [mul_le_mul_of_nonneg_right h₃ hw₃, mul_le_mul_of_nonneg_left hw₃' hz₀.le]
  have c₄ : x*((g-y)*w₃) ≤ 22/81*M := by
    unfold M
    linarith [mul_le_mul_of_nonneg_right h₄ hw₃, mul_le_mul_of_nonneg_left hw₃' hz₀.le]
  change _ < M
  rcases le_total x (1/3) with h|h
  · have hn := mul_nonneg (show 0 ≤ 1-g by nlinarith [mul_pos hx hg₀]) hw₀
    linarith [mul_le_mul_of_nonneg_right h hn]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ x*(1-x) by nlinarith)
  have hh : 121/1024*x + 22/81*(1-x) < x*(1-x) := by
    nlinarith [mul_nonneg (show 0 ≤ x-1/3 by linarith) (show 0 ≤ 1/2-x by linarith)]
  linarith [mul_le_mul_of_nonneg_left c₀ hx.le,
    mul_le_mul_of_nonneg_left c₄ (show 0 ≤ 1-x by linarith),
    mul_lt_mul_of_pos_right hh hm]

end
end BalancedArrays
