import Conjectures.BalancedArrays.Two
import Conjectures.BalancedArrays.Sturm

/-! In width two both caps lead to the same three-term recurrence with
different horizontal-step weights. -/
namespace BalancedArrays
noncomputable section
namespace Pair
open Finset
open scoped Classical
variable {n r : ℕ}

def shift (A : Matrix01 n 2) := column A 0 - column A 1

def accept (r : ℕ) (A : Matrix01 n 2) := ∀ j, weight (A j) ≤ r

def term (k : ℤ) (x : ℝ) (A : Matrix01 n 2) :=
  if accept r A ∧ shift A = k then x^(column A 1).toNat else 0

def M (n r : ℕ) (k : ℤ) (x : ℝ) :=
  ∑ A : Matrix01 n 2, term (r:=r) k x A

theorem col_nn (A : Matrix01 n 2) (i : Fin 2) : 0 ≤ column A i :=
  sum_nonneg fun _ _ => (bit_bounds _).1

theorem eval_eq (n r : ℕ) (x : ℝ) : (P n 2 r).eval x = M n r 0 x := by
  rw [P,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    a,C,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  by_cases h : accept r A ∧ shift A = 0
  · have hh : column A 0 = column A 1 := sub_eq_zero.mp h.2
    have he (k : ℕ) : valid r (fun _ => k) A ↔ k = (column A 1).toNat := by
      have ha : ∀ j, weight (A j) ≤ r := h.1
      rw [valid, and_iff_left ha, Fin.forall_fin_two]
      simp only [hh,and_self]
      have := col_nn A 1
      omega
    have hk : (column A 1).toNat ∈ range (D n 2 r+1) := by
      have hv := ((he _).mpr rfl).feasible.2
      simp only [Fin.sum_univ_two] at hv
      rw [mem_range,Nat.lt_succ_iff,D,Nat.le_div_iff_mul_le (by decide)]
      rw [mul_two]
      exact_mod_cast hv
    simp [he,term,h,hk]
  have hh (k : ℕ) : ¬valid r (fun _ => k) A := fun he =>
    h ⟨he.2, by rw [shift,he.1,he.1,sub_self]⟩
  simp [hh,term,h]

theorem term_cons (s : Row 2) (A : Matrix01 n 2) (k : ℤ) (x : ℝ) :
    term (r:=r) k x (Fin.cons s A) =
      if weight s ≤ r then
        x^(bits s 1).toNat * term (r:=r) (k-bits s 0+bits s 1) x A else 0 := by
  have hc (i) : column (Fin.cons s A) i = bits s i + column A i := by
    simp [column,Fin.sum_univ_succ]
  have ht : shift (Fin.cons s A) = k ↔ shift A = k-bits s 0+bits s 1 := by
    rw [shift,shift,hc,hc]
    omega
  have he : accept r (Fin.cons s A) ↔ weight s ≤ r ∧ accept r A := by
    simp [accept,Fin.forall_fin_succ]
  have hsum : (bits s 1 + column A 1).toNat = (bits s 1).toNat + (column A 1).toNat := by
    have : 0 ≤ bits s 1 := (bit_bounds _).1
    have := col_nn A 1
    omega
  simp only [term,he,ht,hc,hsum,pow_add]
  split_ifs <;> first | rfl | simp_all

def horiz (r : ℕ) (x : ℝ) := if 2 ≤ r then 1+x else 1

theorem step (hr : 1 ≤ r) (n : ℕ) (k : ℤ) (x : ℝ) :
    M (n+1) r k x = horiz r x * M n r k x + M n r (k-1) x + x*M n r (k+1) x := by
  let F (s : Row 2) := if weight s ≤ r then
    x^(bits s 1).toNat * M n r (k-bits s 0+bits s 1) x else 0
  have he : M (n+1) r k x = ∑ s, F s := by
    unfold M
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Row 2)), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro s _
    change (∑ A : Matrix01 n 2, term (r:=r) k x (Fin.cons s A)) = _
    by_cases h : weight s ≤ r <;> simp [term_cons,F,M,h,mul_sum]
  let e : Row 2 ≃ Bool × Bool :=
    { toFun := fun s => (s 0,s 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := by intro s; ext i; exact (Fin.forall_fin_two.mpr ⟨by simp,by simp⟩ : ∀ j : Fin 2, (if j = 0 then s 0 else s 1) = s j) i
      right_inv := by intro p; simp }
  rw [he,← Equiv.sum_comp e.symm, Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_bool,Fintype.sum_bool]
  have hw (s : Row 2) : weight s = bits s 0 + bits s 1 := Fin.sum_univ_two _
  by_cases h : 2 ≤ r <;>
    norm_num [e,F,hw,bits,bit,horiz,hr,h] <;> ring

theorem transport (hr : 1 ≤ r) (n : ℕ) (k : ℤ) (x : ℝ) :
    (k:ℝ)*M (n+1) r k x = (n+1:ℝ)*(M n r (k-1) x - x*M n r (k+1) x) := by
  have h0 (i : ℤ) : (i:ℝ)*M 0 r i x = 0 := by
    by_cases hi : i = 0
    · simp [hi]
    have he : ∀ A : Matrix01 0 2, shift A ≠ i := by simp [shift,column, Ne.symm hi]
    simp [M,term,he]
  induction n generalizing k with
  | zero =>
    rw [step hr]
    have h₁ := h0 (k-1)
    have h₂ := h0 (k+1)
    push_cast at h₁ h₂ ⊢
    linear_combination horiz r x * h0 k + h₁ + x * h₂
  | succ n ih =>
    rw [step hr (n+1),step hr n (k-1),step hr n (k+1)]
    have h₁ := ih (k-1)
    have h₂ := ih (k+1)
    rw [step hr] at h₁ h₂
    push_cast at h₁ h₂ ⊢
    simp only [sub_add_cancel, add_sub_cancel_right] at h₁ h₂ ⊢
    linear_combination horiz r x * ih k + h₁ + x * h₂

theorem recurrence (hr : 1 ≤ r) (n : ℕ) (x : ℝ) :
    (n+2:ℝ)*(P (n+2) 2 r).eval x =
      (2*n+3:ℝ)*horiz r x*(P (n+1) 2 r).eval x -
        (n+1:ℝ)*(horiz r x^2-4*x)*(P n 2 r).eval x := by
  simp only [eval_eq]
  have h₁ := step hr (n+1) 0 x
  have h₂ := step hr n 0 x
  have h₃ := step hr n (-1) x
  have h₄ := step hr n 1 x
  have h₅ := transport hr n (-1) x
  have h₆ := transport hr n 1 x
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆
  linear_combination (n+2:ℝ)*h₁ - (n+1:ℝ)*horiz r x*h₂ +
    (n+1:ℝ)*h₃ + (n+1:ℝ)*x*h₄ - h₅ + x*h₆


theorem adjacent (h : Params 2 r) (hr : 1 ≤ r) (n : ℕ) :
    ∃ u, Initial (P n 2 r) (P n 2 r).natDegree u ∧ Faces (P n 2 r) (P (n+1) 2 r) u := by
  induction n with
  | zero =>
    have hd : (P 0 2 r).natDegree = 0 := by rw [h.deg]; simp [D]
    refine ⟨fun _ => 1,(h.regular 0).ends.full (by simp) ?_ ?_,?_⟩
    · simp [hd]
    · simp [hd]
    simp [Faces,hd]
  | succ n ih =>
    obtain ⟨u,hu,hf⟩ := ih
    obtain ⟨v,hv,hs,_⟩ := next_roots (h.regular _).ends (h.regular _).ends hu
      (by rw [h.deg,h.deg]; exact (h.d_succ n).2) hf
    refine ⟨v,hv,?_⟩
    intro i hi
    have H := recurrence hr n (-v i)
    rw [hv.root i hi,mul_zero,zero_sub] at H
    have hn : 0 < (n+1:ℝ)*(horiz r (-v i)^2-4*(-v i)) :=
      mul_pos (by positivity) (by nlinarith [hv.pos i hi])
    apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ n+2 by positivity)
    rw [pow_succ]
    linarith [congrArg (fun z => (-1:ℝ)^i * z) H, mul_pos hn (hs i hi)]

end Pair

/-- All heights and both caps in two columns. -/
theorem two_columns (n r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 2) :
    Alternates n 2 r (D (n+1) 2 r) := by
  have h : Params 2 r := ⟨by decide,hr'⟩
  obtain ⟨u,hu,hf⟩ := Pair.adjacent h hr n
  obtain ⟨v,hv,_,hg⟩ := next_roots (h.regular _).ends (h.regular _).ends hu
    (by rw [h.deg,h.deg]; exact (h.d_succ n).2) hf
  unfold Alternates
  dsimp only
  rw [min_eq_right (h.d_succ n).1, min_self, ← h.deg, ← h.deg]
  have hh : (P n 2 r).natDegree ≤ (P (n+1) 2 r).natDegree := by rw [h.deg,h.deg]; exact (h.d_succ n).1
  exact ⟨u,v,hu,hv,fun i hi => (hg i (hi.trans_le hh)).2 i le_rfl hi,
    fun i hi => (hg (i+1) hi).1 i (by omega)⟩

end
end BalancedArrays
