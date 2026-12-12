import Conjectures.BalancedArrays.U24Nodes
namespace BalancedArrays.U24.Low
noncomputable section
open Finset Polynomial

private theorem ratio (n i : ℕ) :
    ((i:ℝ)+1)^4*R (P n 4 2) i ≤ (n:ℝ)^4 := by
  induction i with
  | zero =>
    simp [R,params.coeff,a_zero,show (a n 4 2 1:ℝ) = (n:ℝ)^4-4*n^2+3*n by exact_mod_cast quota_one n]
    cases n with
    | zero => norm_num
    | succ n => push_cast; nlinarith
  | succ i ih =>
    have H := params.gap n i
    unfold factor at H
    rw [show 1+1/((i:ℝ)+1)=(i+1+1)/(i+1) by field_simp,div_pow,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)] at H
    push_cast
    linarith

private theorem coef (n i : ℕ) :
    ((i:ℝ)+1)^4*a n 4 2 (i+1) ≤ (n:ℝ)^4*a n 4 2 i := by
  simp only [← params.coeff]
  rw [(params.regular _).coeff_next i,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ratio n i) ((params.regular n).nn i)

private theorem loss_bounds (n k : ℕ) :
    (k:ℝ)*a (n+1) 4 2 k ≤ ((n:ℝ)+1)*((a (n+1) 4 2 k:ℝ)-a n 4 2 k) ∧
    ((n:ℝ)+1)*((a (n+1) 4 2 k:ℝ)-a n 4 2 k) ≤ 4*k*a (n+1) 4 2 k := by
  have H := used_bounds n 4 2 k (by decide)
  constructor
  · exact_mod_cast H.1
  exact_mod_cast H.2

private def jump (n i : ℕ) := (a (n+1) 4 2 i:ℝ)-a n 4 2 i

private theorem jump_nn (n i : ℕ) : 0 ≤ jump n i := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<n+1 by positivity)
  exact (show (0:ℝ) ≤ i*a (n+1) 4 2 i by positivity).trans (loss_bounds n i).1

private theorem jump_tail (n i : ℕ) :
    i*((i:ℝ)+1)^3*jump n (i+1) ≤ 4*((n:ℝ)+1)^4 * jump n i := by
  have H := (loss_bounds n (i+1)).2
  have G := coef (n+1) i
  push_cast at H G
  unfold jump
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n+1 by positivity)
  linarith [mul_le_mul_of_nonneg_left H (show (0:ℝ) ≤ i*((i:ℝ)+1)^3 by positivity),
    mul_le_mul_of_nonneg_left G (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_left (loss_bounds n i).1 (show (0:ℝ) ≤ ((n:ℝ)+1)^4 by positivity)]

theorem seq_tail (mode : Kind) (n i : ℕ) :
    0 ≤ seq mode n i ∧ i*((i:ℝ)+1)^3*seq mode n (i+1) ≤ 4*((n:ℝ)+2)^4 * seq mode n i := by
  cases mode <;> simp only [seq_eq]
  · have H := coef (n+1) i
    push_cast at H
    constructor
    · positivity
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) (show (n:ℝ)+1 ≤ n+2 by linarith) 4,
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1) (show (n:ℝ)+1 ≤ n+2 by linarith) 4)
        (Nat.cast_nonneg (α:=ℝ) (a (n+1) 4 2 i)),
      show (0:ℝ) ≤ ((i:ℝ)+1)^3 * a (n+1) 4 2 (i+1) by positivity,
      show (0:ℝ) ≤ ((n:ℝ)+2)^4 * a (n+1) 4 2 i by positivity]
  · exact ⟨jump_nn n i,(jump_tail n i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by norm_num))
      (jump_nn n i))⟩
  have H := jump_tail (n+1) i
  rw [Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring] at H
  exact ⟨jump_nn _ _,H⟩

def dest (mode : Kind) (n : ℕ) (x : ℝ) :=
  match mode with
  | .mid => val (n+1) x
  | .left => val (n+1) x - val n x
  | .right => val (n+2) x - val (n+1) x

private theorem eval_full (h k : ℕ) (hk : h ≤ k) (x : ℝ) :
    val h x = ∑ i ∈ range (k+1), (-1:ℝ)^i * (a h 4 2 i * x^i) := by
  rw [val,eval_alt]
  unfold alt
  refine (sum_subset (range_mono (Nat.succ_le_succ (show (P h 4 2).natDegree ≤ k by
      rw [degree];omega))) (f:=fun i => (-1:ℝ)^i * w (P h 4 2) x i) ?_).trans ?_
  · intro j _ hj
    simp only [mem_range] at hj
    simp [w,coeff_eq_zero_of_natDegree_lt (p:=P h 4 2) (n:=j) (by omega)]
  simp [w,params.coeff]

theorem trunc_eq (mode : Kind) (n k : ℕ) (hk : n+2 ≤ k) (x : ℝ) :
    trunc mode n x (k+1) = dest mode n x := by
  cases mode <;> simp only [trunc,alt,dest,seq_eq,
    eval_full n k (by omega),eval_full (n+1) k (by omega),eval_full (n+2) k hk,
    sub_mul,mul_sub,sum_sub_distrib]

structure Good (c : Cell) : Prop where
  shift : c.s < 16*81
  length : 0 < c.m
  small : 4*(82*c.u)^4 ≤ c.m*(c.m+1)^3*(16*81-c.s)^4
  parity : c.pos = (c.m % 2 == 1)

theorem Good.sign {c : Cell} {mode : Kind} (h : Good c) (hc : cert c mode = true)
    (n : ℕ) (hn : 80 ≤ n) {x : ℝ} (hx : 0 < x)
    (hl : (c.l:ℝ)^4 ≤ x*den c n^4) (hu : x*den c n^4 < (c.u:ℝ)^4) :
    0 < (sgn c:ℝ)*dest mode n x := by
  have Hs : (c.s:ℝ) < 16*81 := by exact_mod_cast h.shift
  have Hn : (80:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < den c n := by unfold den; linarith
  have ha : 4*((n:ℝ)+2)^4*x ≤ c.m*((c.m:ℝ)+1)^3 := by
    have H : (4:ℝ)*(82*c.u)^4 ≤ c.m*((c.m:ℝ)+1)^3*(16*81-c.s)^4 := by
      have hh := Nat.cast_le (α:=ℝ) |>.mpr h.small
      push_cast [Nat.cast_sub h.shift.le] at hh
      norm_num; exact hh
    have H₁ : ((n:ℝ)+2)*(16*81-c.s) ≤ 82*den c n := by
      unfold den
      nlinarith [mul_le_mul_of_nonneg_right Hn (Nat.cast_nonneg (α:=ℝ) c.s)]
    apply le_of_mul_le_mul_right _ (show 0 < (16*81-(c.s:ℝ))^4 by exact pow_pos (by linarith) _)
    apply le_trans _ H
    have H₂ := pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr Hs.le)) H₁ 4
    linarith [mul_le_mul_of_nonneg_right H₂ hx.le]
  let W := fun i => seq mode n i*x^i
  have hw (i) : 0 ≤ W i := mul_nonneg (seq_tail mode n i).1 (by positivity)
  have he (i) (hi : c.m+1 ≤ i) : W (i+1) ≤ W i := by
    have h₀ : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have h₁ : 4*((n:ℝ)+2)^4*x ≤ i*((i:ℝ)+1)^3 := by
      apply ha.trans
      have h₂ : (c.m:ℝ) ≤ i := by exact_mod_cast (by omega : c.m ≤ i)
      gcongr
    have H := (seq_tail mode n i).2
    have H' := mul_le_mul_of_nonneg_right H hx.le
    have H'' := mul_le_mul_of_nonneg_right h₁ (seq_tail mode n i).1
    unfold W
    rw [pow_succ, mul_comm (x^i),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < i *((i:ℝ)+1)^3 by positivity)
    linarith
  have hg := (alt_right W hw (c.m+1) (n+2) he).1
  have hp : (sgn c:ℝ) = (-1:ℝ)^(c.m+1) := by
    unfold sgn
    rw [h.parity,show c.m+1=2*(c.m/2)+(c.m%2+1) by omega,pow_add,pow_mul]
    rcases (show c.m%2=0 ∨ c.m%2=1 by omega) with hh|hh <;> norm_num [hh]
  rw [← hp] at hg
  change 0 ≤ _ * (trunc mode n x _ - trunc mode n x _) at hg
  rw [show c.m+1+(n+2)=c.m+(n+2)+1 by omega,trunc_eq _ _ _ (by omega)] at hg
  linarith [trunc_pos hc n hn hd hl hu]

end
end BalancedArrays.U24.Low
