import Conjectures.DefantDilatedTreeNarayana.Support
import Mathlib.Data.Nat.Choose.Basic

/-! # The ballot formula for the tridiagonal walk -/
noncomputable section
namespace TreeNarayana

def bin (n a : ℕ) : ℝ := n.choose a
def prev (n a : ℕ) : ℝ := if a = 0 then 0 else bin n (a-1)
def ballot (n a b : ℕ) := bin n a * bin n b - prev n a * prev n b

@[simp] theorem prev_zero (n) : prev n 0 = 0 := by simp [prev]
@[simp] theorem prev_succ (n a) : prev n (a+1) = bin n a := by simp [prev]

theorem pascal (n a) : bin (n+1) a = bin n a + prev n a := by
  cases a <;> simp [bin, Nat.choose_succ_succ,add_comm]
theorem bin_sym {n a b} (h : n = a+b) : bin n a = bin n b := by
  rw [bin,bin,Nat.choose_symm_of_eq_add h]

theorem ballot_rec (n a b) :
    ballot (n+1) a b =
      ((if a = 0 then 0 else ballot n (a-1) b) +
      (if b = 0 then 0 else ballot n a (b-1)) +
      (if a = 0 ∨ b = 0 then 0 else ballot n (a-1) (b-1))) +
      ballot n a b := by
  cases a <;> cases b <;> simp [ballot,pascal] <;> ring

theorem ballot_vanish {n a b} (h : a+b = n+1) : ballot n a b = 0 := by
  cases a with
  | zero =>
    have : b = n+1 := by omega
    simp [ballot,this,bin]
  | succ a =>
    cases b with
    | zero =>
      have : a = n := by omega
      simp [ballot,this,bin]
    | succ b =>
      rw [ballot,prev_succ,prev_succ,bin_sym (show n=a+1+b by omega),
          bin_sym (show n=b+1+a by omega),mul_comm,sub_self]

theorem walk_ballot (n h a b : ℕ) (he : a+b+h = n) :
    cf (walk n h 0) a b = ballot n a b := by
  induction n generalizing h a b with
  | zero =>
    obtain ⟨rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ h=0 := by omega
    simp [ballot,bin]
  | succ n ih =>
    rw [cf_walk_succ,ballot_rec]
    have x : (if a=0 then (0:ℝ) else cf (walk n h 0) (a-1) b) =
        if a=0 then 0 else ballot n (a-1) b := by split; rfl; apply ih; omega
    have y : (if b=0 then (0:ℝ) else cf (walk n h 0) a (b-1)) =
        if b=0 then 0 else ballot n a (b-1) := by split; rfl; apply ih; omega
    have z : (if a=0 ∨ b=0 then (0:ℝ) else cf (walk n (h+1) 0) (a-1) (b-1)) =
        if a=0 ∨ b=0 then 0 else ballot n (a-1) (b-1) := by split; rfl; apply ih; omega
    rw [x,y,z]
    apply congrArg₂ (· + ·)
    · rfl
    split
    · rw [ballot_vanish (show a+b=n+1 by omega)]
    rw [ih _ _ _ (by omega)]

def narCoeff (q j : ℕ) : ℝ := (q : ℝ)⁻¹ * q.choose j * q.choose (j-1)

theorem ballot_eq {n a b : ℕ} (h : n = a+b) :
    ballot n a b = narCoeff (n+1) (a+1) := by
  have E : (n+1 : ℝ) * bin n a = bin (n+1) (a+1) * ((a:ℝ)+1) := by
    unfold bin
    exact_mod_cast Nat.add_one_mul_choose_eq n a
  have D : (n+1 : ℝ) * bin n b = bin (n+1) (b+1) * ((b:ℝ)+1) := by
    unfold bin
    exact_mod_cast Nat.add_one_mul_choose_eq n b
  have ha := pascal n a
  have hb := pascal n b
  have hn : (n:ℝ) = a + (b:ℝ) := by exact_mod_cast h
  have sa := bin_sym (show n+1 = a+(b+1) by omega)
  have sb := bin_sym (show n+1 = b+(a+1) by omega)
  rw [← sa, ← bin_sym h] at D
  rw [sb, ← bin_sym h] at hb
  have he : ((n:ℝ)+1)*ballot n a b = bin (n+1) (a+1) * bin (n+1) a := by
    rw [ballot,← bin_sym h,show prev n a = bin (n+1) a - bin n a by linarith,
      show prev n b = bin (n+1) (a+1) - bin n a by linarith]
    linear_combination bin (n+1) a * E + bin (n+1) (a+1) * D -
      bin (n+1) a * bin (n+1) (a+1) * hn
  rw [narCoeff,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_assoc]
  have hn' : (n:ℝ)+1 ≠ 0 := by positivity
  change _ = _ * (bin (n+1) (a+1) * bin (n+1) a)
  rw [← he, inv_mul_cancel_left₀ hn']

end TreeNarayana
