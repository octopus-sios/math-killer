import Conjectures.BalancedArrays.U24Even

/-! Pairwise radial damping. Each level gives an affine charge
in the square of the angular variable. -/
namespace BalancedArrays.U24.Shell
noncomputable section
open Real Finset

def slow (y : ℝ) := 1-y/40
def fast (r : ℝ) := 1-122/1000*r-75/10000*r^2

theorem fast_nonneg {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 46/10) :
    0 ≤ fast b := by unfold fast; nlinarith
theorem slow_nonneg {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 46/10) :
    0 ≤ slow (b^2) := by unfold slow; nlinarith

theorem shell_decay {z w : ℂ} {n : ℕ} {a b r s d t : ℝ}
    (hn : 81 ≤ n) (ha : 0 ≤ a) (har : a ≤ r) (hr : r ≤ b) (hb : b ≤ 46/10)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : ‖z+w‖^2 ≤ 1-2*(d+s*t)) (hw : ‖z-w‖^2 ≤ 1-2*(d-s*t))
    (hd : slow (r^2)*r^2 ≤ n*d) (ht : fast r*r^2 ≤ n*(d-|t|)) :
    ‖z+w‖ ≤ 1 ∧ ‖z-w‖ ≤ 1 ∧ ‖z‖^n ≤ mass a b ∧
    ‖z+w‖^(n-1)+‖z-w‖^(n-1) ≤ 2*(mass a b+s^2/2*wing a b) := by
  have hn' : (81:ℝ) ≤ n := by exact_mod_cast hn
  have hi : (79:ℝ)/80*n ≤ (↑(n-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one];linarith
  have hr₀ := ha.trans har
  have hb₀ := hr₀.trans hr
  have h₁ : slow (b^2)*a^2 ≤ n*d := by
    apply le_trans _ hd
    exact mul_le_mul (by unfold slow; nlinarith) (pow_le_pow_left₀ ha har _) (sq_nonneg _)
      (slow_nonneg hr₀ (hr.trans hb))
  have h₂ : fast b*a^2 ≤ n*(d-|t|) := by
    apply le_trans _ ht
    exact mul_le_mul (by unfold fast; nlinarith) (pow_le_pow_left₀ ha har _) (sq_nonneg _)
      (fast_nonneg hr₀ (hr.trans hb))
  have hdt : 0 ≤ d-|t| := by
    apply nonneg_of_mul_nonneg_right _ (by linarith : (0:ℝ)<n)
    exact (mul_nonneg (fast_nonneg hb₀ hb) (sq_nonneg a)).trans h₂
  have hst : |s*t| ≤ d := by
    rw [abs_mul,abs_of_nonneg hs]
    linarith [mul_le_mul_of_nonneg_right hs' (abs_nonneg t)]
  have he : exp (-((↑(n-1:ℕ):ℝ)*d)) ≤ mass a b := by
    rw [mass,exp_le_exp]
    unfold slow at h₁
    linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ d by linarith [abs_nonneg t])]
  have hwg : exp (|((↑(n-1:ℕ):ℝ)*t)|-(↑(n-1:ℕ):ℝ)*d) ≤ wing a b := by
    rw [wing,exp_le_exp,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    unfold fast at h₂
    linarith [mul_le_mul_of_nonneg_right hi hdt]
  have z₁ : ‖z+w‖ ≤ 1 := by nlinarith [(abs_le.mp hst).1]
  have z₂ : ‖z-w‖ ≤ 1 := by nlinarith [(abs_le.mp hst).2]
  have z₃ : ‖z‖^2 ≤ 1-2*d := by
    have H : ‖z+w‖^2+‖z-w‖^2 = 2*(‖z‖^2+‖w‖^2) := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]; ring
    nlinarith [sq_nonneg ‖w‖]
  refine ⟨z₁,z₂,?_,?_⟩
  · apply (norm_step z₃).trans
    apply le_trans _ he
    rw [exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1)
      (by linarith [abs_nonneg t])
  apply le_trans (add_le_add (norm_step hz) (norm_step hw))
  have H := attenuation hs hs' he hwg
  rw [mul_add,mul_sub,mul_left_comm _ s]
  linarith only [H]

end
end BalancedArrays.U24.Shell

namespace BalancedArrays.U24.Shell
noncomputable section
open Real Finset

/-! Bounds at the endpoint of angular extrapolation.
Here x is the Euclidean length of the vector of angles. -/
def minor (x : ℝ) := 1-122/1000*(38/10*x)-75/10000*(29/2*x^2)

def mono (q : ℝ) := (1-q/6)^2

variable {x r : ℝ}

theorem minor_le (hx : 0 ≤ x) (hr : 0 ≤ r) (hy : 29/2*x^2 ≤ r^2) :
    fast r ≤ minor x := by
  have hh : 38/10*x ≤ r := by nlinarith
  unfold minor fast
  linarith

theorem single_bound (hx : 0 ≤ x) :
    minor x ≤ 1-x^2/4+(x^2)^2/32-385/1000*x*(1-x^2/10) := by
  have h : 0 ≤ 786/10000-14125/100000*x+385/10000*x^2+x^3/32 := by
    linarith only [hx,mul_nonneg hx (sq_nonneg (x-85/100)),sq_nonneg (x-9/10)]
  unfold minor
  linarith only [mul_nonneg hx h]

theorem cross_bound (hx : 0 ≤ x) :
    minor x ≤ 6/7*((1-x^2/4-385/1000*x)/2*(1-2*x^2/3)+2/3*mono (x^2)) := by
  have h : 0 ≤ 2986/10000+(75/10000*(29/2)-7/12)*x+11/100*x^2+11/126*x^3 := by
    linarith only [hx,mul_nonneg hx (sq_nonneg (x-1)),sq_nonneg (x-1)]
  unfold minor mono
  linarith only [mul_nonneg hx h]

theorem double_bound (hx : 0 ≤ x) (hh : x^2 ≤ 3/2) :
    minor x ≤ mono (x^2)*(1-x^2*mono (x^2)/3) := by
  have h : 0 ≤ 4636/10000+(75/10000*(29/2)-2/3)*x+16/100*x^3 := by
    linarith only [hx,mul_nonneg hx (sq_nonneg (x-1)),sq_nonneg (x-113/100)]
  have he : 0 ≤ 9/100 - x^2/18 + x^4/162 - x^6/3888 := by
    linarith only [hh,sq_nonneg (x^2),pow_le_pow_left₀ (sq_nonneg x) hh 3]
  unfold minor mono
  linarith only [mul_nonneg hx h,mul_nonneg (pow_nonneg hx 4) he]

end
end BalancedArrays.U24.Shell
