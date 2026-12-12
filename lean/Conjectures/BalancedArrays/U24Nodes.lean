import Conjectures.BalancedArrays.U24Table

namespace BalancedArrays.U24.Low
noncomputable section
open Finset

def seq (mode : Kind) (n k : ℕ) : ℝ := data mode n k

theorem seq_eq (mode : Kind) (n k : ℕ) :
    seq mode n k = match mode with
      | .mid => (a (n+1) 4 2 k:ℝ)
      | .left => (a (n+1) 4 2 k:ℝ)-a n 4 2 k
      | .right => (a (n+2) 4 2 k:ℝ)-a (n+1) 4 2 k := by
  cases mode <;> simp only [seq,data,(rows_ok n).1.2,(rows_ok n).2.2,(rows_ok (n+1)).1.2,Int.cast_natCast,Int.cast_sub]

theorem seq_deg (mode : Kind) (k : ℕ) : Deg (4*k) (fun n => seq mode n k) := by
  cases mode <;> simp only [seq_eq]
  · exact (entry_deg k).shift 1
  · exact ((entry_deg k).shift 1).sub (entry_deg k)
  exact ((entry_deg k).shift 2).sub ((entry_deg k).shift 1)

def den (c : Cell) (n : ℕ) : ℝ := 16*((n:ℝ)+1)-c.s

theorem den_deg (c : Cell) : Deg 1 (den c) := by
  intro i
  simp only [diff,delta,den]
  push_cast
  ring

def arg (c : Cell) (z : ℝ) : ℝ := -((c.l:ℝ)^4 + z*c.u^4)

def factorAt (c : Cell) (z : ℝ) (n : ℕ) := (den c n)^4*(1+z)

def approx (c : Cell) (mode : Kind) (z : ℝ) (n k : ℕ) := value z (num c mode n k).1

theorem at_zero (c : Cell) (mode : Kind) (z : ℝ) (n : ℕ) :
    approx c mode z n 0 = (sgn c:ℝ)*seq mode n 0 := by
  simp [approx,num,value,seq]

theorem at_next (c : Cell) (mode : Kind) (z : ℝ) (n k : ℕ) :
    approx c mode z n (k+1) =
      factorAt c z n * approx c mode z n k +
        seq mode n (k+1) * (arg c z ^ (k+1)*(sgn c:ℝ)) := by
  have H (j) : value z (num c mode n j).2 = arg c z ^ j*(sgn c:ℝ) := by
    induction j with
    | zero => simp [num,value]
    | succ j ih =>
      rw [num]
      dsimp only
      rw [lin_value,ih,pow_succ]
      unfold arg
      push_cast
      ring
  unfold approx
  rw [num]
  dsimp only
  rw [plus_value,lin_value,scale_value,lin_value,H,pow_succ]
  unfold factorAt den seq arg
  push_cast
  ring

theorem approx_deg (c : Cell) (mode : Kind) (z : ℝ) (k : ℕ) :
    Deg (4*k) (fun n => approx c mode z n k) := by
  induction k with
  | zero =>
    simp only [at_zero]
    simpa using (deg_const (sgn c:ℝ) 0).mul (seq_deg mode 0)
  | succ k ih =>
    simp only [at_next]
    apply Deg.add
    · have h : Deg 4 (factorAt c z) := ((den_deg c).pow 4).mul (deg_const (1+z) 0)
      rw [show 4*(k+1)=4+4*k by omega]
      exact h.mul ih
    simpa using (seq_deg mode (k+1)).mul (deg_const (arg c z ^ (k+1)*(sgn c:ℝ)) 0)

def trunc (mode : Kind) (n : ℕ) (x : ℝ) := alt (fun i => seq mode n i*x^i)

theorem at_eval (c : Cell) (mode : Kind) (x z : ℝ) (n : ℕ)
    (he : arg c z = -x * factorAt c z n) (k : ℕ) :
    approx c mode z n k = factorAt c z n ^ k * ((sgn c:ℝ)*trunc mode n x (k+1)) := by
  induction k with
  | zero => simp [at_zero,trunc,alt]
  | succ k ih =>
    rw [at_next,ih]
    unfold trunc alt
    rw [sum_range_succ _ (k+1),he,mul_pow,neg_pow x]
    ring

theorem trunc_pos {c : Cell} {mode : Kind} (hc : cert c mode = true)
    (n : ℕ) (hn : 80 ≤ n) {x : ℝ} (hd : 0 < den c n)
    (hl : (c.l:ℝ)^4 ≤ x*den c n^4) (hu : x*den c n^4 < (c.u:ℝ)^4) :
    0 < (sgn c:ℝ)*trunc mode n x (c.m+1) := by
  let z := (x*den c n^4-(c.l:ℝ)^4)/((c.u:ℝ)^4-x*den c n^4)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have he : arg c z = -x * factorAt c z n := by
    have H := div_mul_cancel₀ (x*den c n^4-(c.l:ℝ)^4) (sub_pos.mpr hu).ne'
    unfold z arg factorAt
    linarith
  have H : 0 < approx c mode z n c.m := cert_pos hc hz (approx_deg c mode z c.m) n hn
  rw [at_eval _ _ x z n he] at H
  exact pos_of_mul_pos_right H (by unfold factorAt; positivity)

end
end BalancedArrays.U24.Low
