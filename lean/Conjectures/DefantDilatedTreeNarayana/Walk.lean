import Conjectures.DefantDilatedTreeNarayana.Link

/-! # Step kernels and last crossing decomposition -/
noncomputable section
namespace TreeNarayana
open Polynomial Finset

def A : Bi := X + C X
def B : Bi := X * C X

def adv (u v : Bi) (f : ℕ → Bi) (h : ℕ) : Bi :=
  A * f h + v * f (h+1) + if h = 0 then 0 else u * f (h-1)

def walk : ℕ → Kernel
  | 0 => fun h j => if h = j then 1 else 0
  | n+1 => fun h j => adv 1 B (fun i => walk n i j) h

@[simp] theorem walk0 (h j) : walk 0 h j = if h = j then 1 else 0 := by rw [walk]
theorem walkL (n h j) : walk (n+1) h j = adv 1 B (fun i => walk n i j) h := by rw [walk]

theorem walkR (n h j) : walk (n+1) h j = adv B 1 (walk n h) j := by
  induction n generalizing h j with
  | zero =>
    rw [walkL]
    cases h <;> cases j <;> simp [adv] <;>
      split_ifs <;> first | omega | ring
  | succ n ih =>
    rw [walkL]
    have hl (k) : walk (n+1) h k = adv 1 B (fun i => walk n i k) h := walkL _ _ _
    conv_lhs => arg 3; ext i; rw [ih]
    conv_rhs => arg 3; change (fun k => walk (n+1) h k); ext k; rw [hl]
    unfold adv
    split_ifs <;> ring

theorem walk_far (n h j : ℕ) (hz : n+j < h ∨ n+h < j) : walk n h j = 0 := by
  induction n generalizing h with
  | zero => rw [walk0,ite_eq_right (by omega)]
  | succ n ih =>
    rw [walkL, adv, ih h (by omega), ih (h+1) (by omega), ih (h-1) (by omega)]
    simp

theorem adv_sum (u v : Bi) (c : ℕ → Bi) (f : ℕ → ℕ → Bi) (n i : ℕ) :
    (∑ k ∈ range n, adv u v (f k) i * c k) =
    adv u v (fun j => ∑ k ∈ range n, f k j * c k) i := by
  by_cases hi : i = 0 <;> simp [adv,hi,mul_sum,add_mul,sum_add_distrib,mul_assoc]

theorem walk_mul (n r h j L : ℕ) (hl : r + j ≤ L) :
    (∑ i ∈ range (L+1), walk n h i * walk r i j) = walk (n+r) h j := by
  induction n generalizing h with
  | zero =>
    rw [zero_add]
    by_cases hz : h ≤ L
    · simp [ite_mul,hz]
    simp [ite_mul,hz,walk_far r h j (by omega)]
  | succ n ih =>
    rw [Nat.succ_add,walkL (n+r)]
    simp only [walkL n]
    rw [adv_sum 1 B (fun i => walk r i j) (fun i k => walk n k i)]
    simp only [ih]

theorem walk_mul' (n r h j L : ℕ) (hl : r + h ≤ L) :
    (∑ i ∈ range (L+1), walk n i j * walk r h i) = walk (n+r) h j := by
  rw [add_comm n r, ← walk_mul r n h j (L+n+j) (by omega)]
  simp_rw [mul_comm (walk n _ j)]
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  rw [walk_far r h i (by simp at hi; omega),zero_mul]

/-- Restrict to heights strictly above h. The first step into that
region after the last visit to h is the inhomogeneous term. -/
theorem crossing (W : ℕ → Kernel) (u v : Bi)
    (init : ∀ i j, W 0 i j = if i = j then 1 else 0)
    (act : ∀ n i j, W (n+1) i j = adv u v (fun k => W n k j) i)
    (m h j : ℕ) (hj : j ≤ h+1) (i : ℕ) :
    W m (h+i+1) j = u * (∑ k ∈ range m, W k i 0 * W (m-1-k) h j)
      + (if j = h+1 then W m i 0 else 0) := by
  induction m generalizing i with
  | zero =>
    simp [init]
    split_ifs <;> first | rfl | omega
  | succ m ih =>
    rw [sum_range_succ', Nat.add_sub_cancel]
    have E (k : ℕ) : m - (k+1) = m-1-k := by omega
    have S : (∑ k ∈ range m, W (k+1) i 0 * W (m-(k+1)) h j) =
        ∑ k ∈ range m, adv u v (fun a => W k a 0) i * W (m-1-k) h j := by
      exact sum_congr rfl fun k _ => by rw [act,E]
    rw [act m (h+i+1) j, act m i 0, S, init i 0]
    rw [adv_sum u v (fun k => W (m-1-k) h j) (fun k a => W k a 0)]
    cases i with
    | zero =>
      simp only [adv, add_zero, Nat.sub_zero, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte,
        ih 0, ih 1]
      split_ifs <;> ring
    | succ i =>
      simp only [adv,Nat.add_sub_cancel,Nat.succ_ne_zero,↓reduceIte,
        Nat.sub_zero]
      rw [ih (i+1), show h + (i+1) + 1 + 1 = h + (i+1+1) + 1 by omega, ih (i+1+1),
        show h + (i+1) = h + i + 1 by omega, ih i]
      split_ifs <;> ring

end TreeNarayana
