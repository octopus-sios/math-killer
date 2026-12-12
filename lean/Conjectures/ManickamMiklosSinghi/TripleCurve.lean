import Conjectures.ManickamMiklosSinghi.TriplePoly
import Conjectures.ManickamMiklosSinghi.TripleHinge

/-!
Cost and payoff curves on the standardized residual. We store a knot
t in units 1/U and use the argument y = U z in the integer sweep.
-/
namespace ManickamMiklosSinghi.Triple
open Bernoulli Finset

def U : ℤ := 36864

structure Curve where
  base : Poly
  events : List Event

namespace Curve

def plus (c d : Curve) : Curve := ⟨c.base.add d.base,c.events ++ d.events⟩
def drift (m v g : ℤ) : Curve := ⟨⟨v,m*U,(g-v)*U*U⟩,[]⟩
def step (t g : ℤ) : Curve := ⟨⟨0,0,0⟩,[(t,⟨0,0,g*U*U⟩)]⟩
def slab (t k m : ℤ) : Poly := ⟨m*k,-m*k*t,-m*k*U*U⟩
def line (t m : ℤ) : Poly := ⟨0,m*U*U,-m*t*U*U⟩
def right (t k m : ℤ) : Curve :=
  ⟨⟨0,0,0⟩,[(t,(line t m).neg),(t+k,(slab (t+k) k m).add (line t m))]⟩
def left (t k m : ℤ) : Curve :=
  ⟨slab (t-k) k m,[(t-k,(line t m).add (slab (t-k) k m).neg),(t,(line t m).neg)]⟩

noncomputable section

def ev (c : Curve) (z : ℝ) :=
  (c.base.val (U*z) + jumps (U*z) c.events) / (U:ℝ)^2

def pt (t : ℤ) : ℝ := (t:ℝ)/U
theorem posU : 0 < (U:ℝ) := by norm_num [U]
theorem pt_mono {t s : ℤ} (h : t ≤ s) : pt t ≤ pt s :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) posU.le

theorem ev_plus (c d : Curve) (z : ℝ) : (plus c d).ev z = c.ev z + d.ev z := by
  simp only [plus,ev,Poly.val_add,jumps_append]; ring

theorem ev_drift (m v g : ℤ) (z : ℝ) :
    (drift m v g).ev z = (m:ℝ)*z + v*(z^2-1) + g := by
  simp [ev,drift,Poly.val,jumps,U]
 ; ring

theorem ev_step (t g : ℤ) (z : ℝ) :
    (step t g).ev z = (g:ℝ)*ind (pt t < z) := by
  have he : pt t < z ↔ (t:ℝ) < U*z := by rw [pt,div_lt_iff₀ posU,mul_comm z]
  unfold ind
  simp only [step,ev,jumps,Poly.val,he]
  split_ifs <;> simp [U]; ring

theorem ev_right (t k m : ℤ) (hk : 0 ≤ k) (z : ℝ) :
    (right t k m).ev z = (m:ℝ)*U*rightCost (pt k) (pt t) z := by
  have hh : 0 ≤ pt k := div_nonneg (by exact_mod_cast hk) posU.le
  have h1 : (t:ℝ) < U*z ↔ pt t < z := by rw [pt,div_lt_iff₀ posU,mul_comm z]
  have h2 : ((t+k:ℤ):ℝ) < U*z ↔ pt k < z-pt t := by
    rw [lt_sub_iff_add_lt,pt,pt,← add_div,div_lt_iff₀ posU,Int.cast_add,add_comm,mul_comm z]
  simp only [ev,right,jumps,h1,h2,Poly.val_add,Poly.val_neg,rightCost,hinge,ramp]
  rcases le_or_gt z (pt t) with h|h
  · rw [ite_eq_right h.not_gt,ite_eq_right (by linarith : ¬pt k < z-pt t),
      max_eq_left (by linarith : z-pt t-pt k ≤ 0),max_eq_left (sub_nonpos.mpr h),min_eq_right hh]
    simp [Poly.val]
  rw [ite_eq_left h,max_eq_right (sub_nonneg.mpr h.le)]
  rcases le_or_gt (z-pt t) (pt k) with g|g
  · rw [ite_eq_right g.not_gt,max_eq_left (sub_nonpos.mpr g),min_eq_right g]
    simp [Poly.val,line,pt,U]; ring
  rw [ite_eq_left g,max_eq_right (sub_nonneg.mpr g.le),min_eq_left g.le]
  simp [Poly.val,line,slab,pt,U]; ring

theorem ev_left (t k m : ℤ) (hk : 0 ≤ k) (z : ℝ) :
    (left t k m).ev z = (m:ℝ)*U*leftCost (pt k) (pt t) z := by
  have hh : 0 ≤ pt k := div_nonneg (by exact_mod_cast hk) posU.le
  have h1 : (t:ℝ) < U*z ↔ pt t < z := by rw [pt,div_lt_iff₀ posU,mul_comm z]
  have h2 : ((t-k:ℤ):ℝ) < U*z ↔ pt t-z < pt k := by
    rw [sub_lt_comm,pt,pt,← sub_div,div_lt_iff₀ posU,Int.cast_sub,mul_comm z]
  simp only [ev,left,jumps,h1,h2,Poly.val_add,Poly.val_neg,leftCost,hinge,ramp]
  rcases le_or_gt (pt k) (pt t-z) with g|g
  · rw [ite_eq_right g.not_gt,ite_eq_right (by linarith : ¬pt t < z),max_eq_right (sub_nonneg.mpr g),
      max_eq_right (hh.trans g),min_eq_left g]
    simp [Poly.val,slab,pt,U]; ring
  rw [ite_eq_left g,max_eq_left (sub_nonpos.mpr g.le)]
  rcases le_or_gt z (pt t) with h|h
  · rw [ite_eq_right h.not_gt,max_eq_right (sub_nonneg.mpr h),min_eq_right g.le]
    simp [Poly.val,line,slab,pt,U]; ring
  rw [ite_eq_left h,max_eq_left (sub_nonpos.mpr h.le),min_eq_right hh]
  ring

variable {p c : ℝ} {n : ℕ} {w : Fin n → ℝ}

theorem sweep_expect (hp : 0 < p) (hu : p < 1) (w : Fin n → ℝ)
    {s : Curve} (hs : check s.base s.events) :
    0 < E p (fun v => s.ev (Z w p v)) := by
  apply sum_pos _ univ_nonempty
  intro v _
  apply mul_pos
  · apply prod_pos
    intro i _
    split <;> linarith
  exact div_pos (check_pos hs _) (pow_pos posU 2)

end
end Curve

/-- Each pair (knot, multiplier) uses the common width k.
Negative multipliers select the left reflected cost with weight |m|. -/
def costs (j k : ℤ) : List (ℤ × ℤ) → Curve
  | [] => Curve.drift 0 0 0
  | (t,m)::l => Curve.plus
    (if 0 ≤ m then Curve.right t j m else Curve.left t k (-m)) (costs j k l)

open Curve

theorem costs_expect {n : ℕ} {w : Fin n → ℝ} {p c : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ c) (hv : p*(1-p)*W w 2 = 1)
    {j k : ℤ} (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hj' : (1-p)*c ≤ pt j) (hk' : p*c ≤ pt k) (l : List (ℤ × ℤ)) :
    E p (fun v => (costs j k l).ev (Z w p v)) ≤ 0 := by
  induction l with
  | nil => simp [costs,ev_drift,E_const]
  | cons a l ih =>
    obtain ⟨t,m⟩ := a
    simp only [costs,ev_plus,E_add]
    apply add_nonpos _ ih
    split
    next h =>
      simp only [ev_right _ _ _ hj,E_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by exact_mod_cast h) posU.le)
        (right_cost hp hu hw hv hj' _)
    next h =>
      simp only [ev_left _ _ _ hk,E_mul]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by exact_mod_cast (show 0 ≤ -m by omega)) posU.le) (left_cost hp hu hw hv hk' _)

end ManickamMiklosSinghi.Triple
