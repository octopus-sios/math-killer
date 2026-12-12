import Conjectures.DefantDilatedTreeNarayana.Walk
noncomputable section
namespace TreeNarayana
open Polynomial Finset

@[simp] theorem cf_zero (a b) : cf 0 a b = 0 := by simp [cf]
@[simp] theorem cf_one (a b) : cf 1 a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  by_cases ha : a = 0 <;> simp [cf,coeff_one,ha]
@[simp] theorem cf_add (p q : Bi) (a b) :
    cf (p+q) a b = cf p a b + cf q a b := by simp [cf]
theorem cf_A (p : Bi) (a b : ℕ) :
    cf (A*p) a b = (if a = 0 then 0 else cf p (a-1) b) +
      (if b = 0 then 0 else cf p a (b-1)) := by
  cases a <;> cases b <;> simp [A,add_mul,cf]
theorem cf_B (p : Bi) (a b : ℕ) :
    cf (B*p) a b = if a = 0 ∨ b = 0 then 0 else cf p (a-1) (b-1) := by
  cases a <;> cases b <;> simp [B,mul_assoc,cf]

theorem cf_walk_succ (n h j a b) :
    cf (walk (n+1) h j) a b =
      ((if a = 0 then 0 else cf (walk n h j) (a-1) b) +
      (if b = 0 then 0 else cf (walk n h j) a (b-1)) +
      (if a = 0 ∨ b = 0 then 0 else cf (walk n (h+1) j) (a-1) (b-1))) +
      (if h = 0 then 0 else cf (walk n (h-1) j) a b) := by
  rw [walkL,adv,cf_add,cf_add,cf_A,cf_B]
  split_ifs <;> simp

theorem walk_nn (n h j a b) : 0 ≤ cf (walk n h j) a b := by
  induction n generalizing h a b with
  | zero => rw [walk0]; split <;> simp [cf_one]; split <;> norm_num
  | succ n ih =>
    rw [cf_walk_succ]
    repeat' first | apply add_nonneg | split | apply ih | exact le_rfl

theorem pos_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 < r+s ↔ 0 < r ∨ 0 < s := by constructor <;> intro h <;> grind

theorem walk_pos (n h j a b) :
    0 < cf (walk n h j) a b ↔ a+b+h = n+j ∧ a ≤ n ∧ b ≤ n := by
  induction n generalizing h a b with
  | zero =>
    rw [walk0]; split <;> simp [cf_one] <;> first | omega | (split_ifs <;> norm_num <;> omega)
  | succ n ih =>
    rw [cf_walk_succ]
    have hn (r s t : ℕ) (H : Prop) [Decidable H] :
        0 ≤ if H then 0 else cf (walk n r j) s t := by
      split; exact le_rfl; exact walk_nn _ _ _ _ _
    rw [pos_add (add_nonneg (add_nonneg (hn ..) (hn ..)) (hn ..)) (hn ..),
      pos_add (add_nonneg (hn ..) (hn ..)) (hn ..),pos_add (hn ..) (hn ..)]
    have cut (r : ℝ) (H : Prop) [Decidable H] :
        0 < (if H then 0 else r) ↔ ¬H ∧ 0 < r := by by_cases h : H <;> simp [h]
    simp only [cut,ih]
    omega

def NN (p : Bi) := ∀ a b, 0 ≤ cf p a b
def Full (p : Bi) (d : ℕ) := ∀ a b, a+b=d → 0 < cf p a b

variable {p q : Bi} {d r : ℕ}

theorem NN.mul (hp : NN p) (hq : NN q) : NN (p*q) := by
  intro a b; rw [cf_mul]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hp ..) (hq ..)

theorem cf_pos_mul (hp : NN p) (hq : NN q) (a b) : 0 < cf (p*q) a b ↔
    ∃ i j, i ≤ a ∧ j ≤ b ∧ 0 < cf p (a-i) (b-j) ∧ 0 < cf q i j := by
  rw [cf_mul, sum_pos_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (hp ..) (hq ..))]
  simp only [sum_pos_iff_of_nonneg (fun _ _ => mul_nonneg (hp ..) (hq ..)),
    mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨i,j,hi,hj,pos_of_mul_pos_left h (hq ..),pos_of_mul_pos_right h (hp ..)⟩
  rintro ⟨i,j,hi,hj,ha,hb⟩; exact ⟨i,hi,j,hj,mul_pos ha hb⟩

theorem Full.mul (fp : Full p d) (fq : Full q r) (hp : NN p) (hq : NN q) : Full (p*q) (d+r) := by
  intro a b he
  rw [cf_pos_mul hp hq]
  exact ⟨min a r,r-min a r,by omega,by omega,fp _ _ (by omega),fq _ _ (by omega)⟩

end TreeNarayana
