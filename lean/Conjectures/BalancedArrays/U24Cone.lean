import Conjectures.BalancedArrays.U24Fourier

/-! Oriented complex moments and a local test using only distances,
not the saddle's phase or an ordering of phase strips. -/
namespace BalancedArrays.U24
noncomputable section
open Finset Complex
open scoped ComplexConjugate

/-- A two-sided disk test at the middle moment. -/
structure Disks (s a b c : ℂ) : Prop where
  up : ‖c-s*b‖ < s.im * ‖b‖
  down : ‖s‖ * ‖b-s*a‖ < s.im * ‖b‖

theorem Disks.negative {s a b c : ℂ} (h : Disks s a b c) (hb : b.re = 0) :
    a.re * c.re < 0 := by
  have hn : ‖b‖ = |b.im| := by
    have H := normSq_eq_norm_sq b
    rw [normSq_apply,hb] at H
    nlinarith [sq_abs b.im,norm_nonneg b,abs_nonneg b.im]
  have hu := (abs_re_le_norm (c-s*b)).trans_lt h.up
  have hd := abs_re_le_norm (conj s * (b-s*a))
  rw [norm_mul,norm_conj] at hd
  have hl := hd.trans_lt h.down
  simp only [sub_re,mul_re,mul_im,sub_im,conj_re,conj_im,hb,hn] at hu hl
  have hs : 0 ≤ s.re^2+s.im^2 := by positivity
  rcases le_total 0 b.im with he|he
  · rw [abs_of_nonneg he] at hu hl
    have hc : c.re < 0 := by linarith [(abs_lt.mp hu).2]
    have ha : 0 < (s.re^2+s.im^2)*a.re := by linarith [(abs_lt.mp hl).2]
    exact mul_neg_of_pos_of_neg (pos_of_mul_pos_right ha hs) hc
  rw [abs_of_nonpos he] at hu hl
  have hc : 0 < c.re := by linarith [(abs_lt.mp hu).1]
  have ha : (s.re^2+s.im^2)*a.re < 0 := by linarith [(abs_lt.mp hl).1]
  exact mul_neg_of_neg_of_pos (neg_of_mul_neg_right ha hs) hc

/-- Orient any subset of the samples by conjugation. This preserves
the real part of each moment exactly. -/
def orient (flip : ℂ → ℂ → ℂ → Bool) (r u v w : ℂ) : ℂ :=
  if flip u v w then conj (signal r u v w) else signal r u v w

def moment (N : ℕ) (ω r : ℂ) (flip : ℂ → ℂ → ℂ → Bool) (h : ℕ) :=
  quad N ω (fun u v w => orient flip r u v w ^ h)

theorem moment_re {N h : ℕ} {ω r : ℂ} {x : ℝ} (ho : IsPrimitiveRoot ω N)
    (hN : 2*h < N) (hr : r^4 = -(x:ℂ)) (flip : ℂ → ℂ → ℂ → Bool) :
    (moment N ω r flip h).re = (N:ℝ)^3 * val h x := by
  have H := congrArg Complex.re (quadrature ho hN hr)
  have he : (N:ℂ)^3 * (val h x:ℂ) = ((↑((N:ℝ)^3 * val h x)):ℂ) := by push_cast; rfl
  rw [he,ofReal_re] at H
  rw [← H]
  have aux (u v w : ℂ) : (orient flip r u v w ^ h).re = (signal r u v w ^ h).re := by
    unfold orient
    split <;> simp [← map_pow]
  simp only [moment,quad,re_sum,aux]

theorem turan_of_disks {n N : ℕ} {ω r s : ℂ} {x : ℝ}
    (ho : IsPrimitiveRoot ω N) (hN : 2*(n+1) < N) (hr : r^4 = -(x:ℂ))
    (flip : ℂ → ℂ → ℂ → Bool) (hz : val n x = 0)
    (h : Disks s (moment N ω r flip (n-1)) (moment N ω r flip n)
      (moment N ω r flip (n+1))) : Turan n x := by
  have he : ∀ i ≤ n+1, (moment N ω r flip i).re = (N:ℝ)^3 * val i x :=
    fun i hi => moment_re ho (by omega) hr flip
  have hh := h.negative (by rw [he n (by omega),hz,mul_zero])
  rw [he (n-1) (by omega),he (n+1) le_rfl] at hh
  unfold Turan
  rw [hz,zero_pow (by decide : 2 ≠ 0)]
  apply neg_of_mul_neg_right (a:=(N:ℝ)^6) _ (by positivity)
  convert hh using 1
  ring

end
end BalancedArrays.U24
