import Conjectures.BalancedArrays.Compare
import Conjectures.BalancedArrays.Locate

/-! The balanced-array polynomial and its coefficient ratios. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {d n r k : ℕ}

def D (n d r : ℕ) := n*r/d

def P (n d r : ℕ) : ℝ[X] :=
  ∑ i ∈ range (D n d r+1), Polynomial.C (a n d r i : ℝ) * X^i

def factor (d : ℕ) (x : ℝ) := (1+1/x)^d

theorem factor_one (d : ℕ) {x : ℝ} (hx : 0 < x) : 1 ≤ factor d x :=
  one_le_pow₀ (by simp [hx.le])

theorem factor_anti (d : ℕ) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    factor d y ≤ factor d x :=
  pow_le_pow_left₀ (by have := hx.trans_le h; positivity)
    (add_le_add_right (one_div_le_one_div_of_le hx h) _) _

structure Params (d r : ℕ) : Prop where
  dim : 0 < d
  cap : r ≤ d

namespace Params

variable (h : Params d r)
include h

theorem d_le (n : ℕ) : D n d r ≤ n :=
  le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left n h.cap)) h.dim

theorem d_succ (n : ℕ) : D n d r ≤ D (n+1) d r ∧ D (n+1) d r ≤ D n d r + 1 := by
  unfold D
  refine ⟨Nat.div_le_div_right (Nat.mul_le_mul_right r n.le_succ),?_⟩
  have hh : n*r < (n*r/d+1)*d :=
    (Nat.lt_mul_div_succ _ h.dim).trans_eq (mul_comm _ _)
  have he := Nat.div_mul_le_self ((n+1)*r) d
  by_contra! hlt
  have := Nat.mul_le_mul_right d hlt
  nlinarith [h.cap]

theorem coeff (n i : ℕ) : (P n d r).coeff i = a n d r i := by
  rw [P, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]
  split
  · rfl
  · rename_i hn
    have hz : a n d r i = 0 := Nat.eq_zero_of_not_pos
      (fun hh => hn ((a_pos h.dim h.cap n i).mp hh))
    simp [hz]

theorem support (n i : ℕ) : 0 < (P n d r).coeff i ↔ i ≤ D n d r := by
  rw [h.coeff]
  exact_mod_cast a_pos h.dim h.cap n i

theorem off (n : ℕ) (hi : D n d r < k) : (P n d r).coeff k = 0 := by
  have := (h.support n k).not.mpr (not_le.mpr hi)
  rw [h.coeff] at this ⊢
  exact le_antisymm (not_lt.mp this) (by positivity)

theorem deg (n : ℕ) : (P n d r).natDegree = D n d r := by
  apply le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun _ => h.off n)
  exact le_natDegree_of_ne_zero ((h.support n _).mpr le_rfl).ne'

theorem rnn (n i : ℕ) : 0 ≤ R (P n d r) i := by
  simp only [R,h.coeff]
  positivity

theorem rpos (n : ℕ) (hk : k < D n d r) : 0 < R (P n d r) k :=
  div_pos ((h.support n _).mpr hk) ((h.support n _).mpr hk.le)

theorem roff (n : ℕ) (hk : D n d r ≤ k) : R (P n d r) k = 0 := by
  rw [R, h.off n (show D n d r < k+1 by omega),zero_div]

theorem miss (n : ℕ) (hk : k < D n d r) :
    factor d (n-(k:ℝ)) * R (P n d r) k ≤ R (P (n+1) d r) k := by
  have h₁ := (h.support n k).mpr hk.le
  have h₂ := (h.support (n+1) k).mpr (hk.le.trans (h.d_succ n).1)
  have h₃ := hk.trans_le (h.d_le n)
  have hx : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast h₃)
  have hu : ((n:ℝ)+1-k)^d * a (n+1) d r k * a n d r (k+1) ≤
      ((n:ℝ)-k)^d * a (n+1) d r (k+1) * a n d r k := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (sharp_miss h.dim h.cap n k hk)
    push_cast [Nat.cast_sub h₃.le, Nat.cast_sub (show k ≤ n+1 by omega)] at hh
    exact hh
  unfold factor R
  rw [show 1+1/((n:ℝ)-k) = ((n:ℝ)+1-k)/(n-k) by field_simp; ring, div_pow]
  field_simp
  simp only [h.coeff]
  linarith

theorem hit (n k : ℕ) :
    factor d (k+1) * R (P (n+1) d r) (k+1) ≤ R (P n d r) k := by
  by_cases hk : k+1 < D (n+1) d r
  · have h₁ := (h.support (n+1) (k+1)).mpr hk.le
    have h₂ := (h.support n k).mpr (by have := (h.d_succ n).2; omega)
    have hu : ((k:ℝ)+2)^d * a (n+1) d r (k+2) * a n d r k ≤
        ((k:ℝ)+1)^d * a (n+1) d r (k+1) * a n d r (k+1) := by
      exact_mod_cast sharp_hit h.dim h.cap n k hk
    unfold factor R
    rw [show 1+1/((k:ℝ)+1) = ((k:ℝ)+2)/(k+1) by field_simp; ring, div_pow]
    field_simp
    simp only [h.coeff]
    linarith
  rw [h.roff _ (not_lt.mp hk),mul_zero]
  exact h.rnn _ _

theorem curve (n : ℕ) (hk : k+1 < D n d r) :
    (factor d (k+1) * factor d ((n:ℝ)-(k+1))) * R (P n d r) (k+1) ≤ R (P n d r) k := by
  rw [mul_assoc]
  have hm := h.miss n hk
  push_cast at hm
  exact (mul_le_mul_of_nonneg_left hm (by unfold factor; positivity)).trans (h.hit n k)

theorem gap (n k : ℕ) :
    factor d (k+1) * R (P n d r) (k+1) ≤ R (P n d r) k := by
  by_cases hk : k+1 < D n d r
  · have hn : (k:ℝ)+1 < n := by exact_mod_cast hk.trans_le (h.d_le n)
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by unfold factor; positivity) (factor_one d (sub_pos.mpr hn)))
      (h.rnn n (k+1))).trans (h.curve n hk)
  rw [h.roff _ (not_lt.mp hk),mul_zero]
  exact h.rnn _ _

theorem regular (n : ℕ) : Regular (P n d r) where
  pos := fun i hi => (h.support n i).mpr (by rwa [h.deg] at hi)
  anti := antitone_nat_of_succ_le fun i =>
    (le_mul_of_one_le_left (h.rnn n (i+1)) (factor_one d (by positivity : 0 < (i:ℝ)+1))).trans
      (h.gap n i)

end Params

/-- Prefix lengths are clipped to the available degrees. When m is at
least the new degree this specifies full strict interlacing. -/
def Alternates (n d r m : ℕ) : Prop :=
  let s := min m (D n d r)
  let t := min m (D (n+1) d r)
  ∃ α β, Initial (P n d r) s α ∧ Initial (P (n+1) d r) t β ∧
    (∀ i < s, β i < α i) ∧ (∀ i, i+1 < t → α i < β (i+1))

end
end BalancedArrays
