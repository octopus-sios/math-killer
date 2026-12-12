import Conjectures.Schrijver.Tests
import Conjectures.Schrijver.Tests8
import Conjectures.Schrijver.Saving

/-! Interpretation of the integer certificates as deletion systems. -/
namespace SchrijverEulerianOrientations.Five
open Finset
noncomputable section

abbrev Large (d : ℕ) := d = 8 ∨ d = 10
def valid (d k : ℕ) (s : Pins) := size s + k = d

variable {d a b : ℕ} {s t : Pins}

theorem verified (h : Large d) (hs : valid d a s) (ht : valid d b t)
    (hp : 0 < b) (hl : b ≤ a) :
    dot (vals d a b t) (field s) ≤ (R d a b * price d b t)^a * price d a s := by
  unfold valid at hs ht
  have limits (i : ℕ) (h1 : 0 < i) (h2 : i ≤ d) :
      ∀ s ∈ all (d-i), dataBound d i s := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
    rcases h with rfl|rfl
    · exact limits8 ⟨i,by omega⟩
    exact limits10 ⟨i,by omega⟩
  apply sound (limits a (by omega) (by omega)) (limits b hp (by omega)) _
    (mem (by omega)) (mem (by omega))
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rcases h with rfl|rfl
  · exact rows8 ⟨a,by omega⟩ ⟨b,by omega⟩ (Nat.le_of_succ_le_succ hl)
  exact rows10 ⟨a,by omega⟩ ⟨b,by omega⟩ (Nat.le_of_succ_le_succ hl)

theorem real_pair (h : Large d) (hs : valid d a s) (ht : valid d b t)
    (hp : 0 < b) (hl : b ≤ a) :
    ∑ i : F, (get (field s) i:ℝ) * (price d (b-1) (add t i):ℝ)^a ≤
      (price d a s:ℝ) * (((R d a b:ℝ) / L d a b) * price d b t)^a := by
  have he : (∑ i : F, get (field s) i * (L d a b * price d (b-1) (add t i))^a)
      ≤ price d a s * (R d a b * price d b t)^a := by
    rw [mul_comm (price d a s)]
    apply le_trans _ (verified h hs ht hp hl)
    simp [F,Fin.sum_univ_succ,get,vals,dot,add_assoc,mul_comm]
  have hr : (∑ i : F, (get (field s) i:ℝ) *
      ((L d a b:ℝ) * price d (b-1) (add t i))^a) ≤
      (price d a s:ℝ) * ((R d a b:ℝ) * price d b t)^a := by exact_mod_cast he
  have hl' : (0:ℝ) < L d a b := by unfold L; split <;> norm_num
  rw [div_mul_eq_mul_div, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hl' _), sum_mul]
  simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using hr

def sys (h : Large d) : System F Pins where
  mat i j := mat i j
  sym := by intro x y; simp [mat,eq_comm,or_comm]
  val s i := get (field s) i
  nonneg _ _ := Nat.cast_nonneg _
  fixAt := add
  update := by intro s x y; rw [update,Nat.cast_mul]
  valid := valid d
  down := by
    intro k s hs hp x
    unfold valid at *
    rw [add_size]; omega
  price k s := price d k s
  nn _ _ := Nat.cast_nonneg _
  vanishes := by
    intro k s hs he x
    have hz : price d k s = 0 := by exact_mod_cast he
    cases k with
    | zero =>
      simp [price,size] at hz
      fin_cases x <;> simp [get,hz]
    | succ k =>
      unfold valid at hs
      exfalso
      rcases h with rfl|rfl
      · exact (limits8 ⟨k,by omega⟩ s (mem (by dsimp; omega))).1.ne' hz
      exact (limits10 ⟨k,by omega⟩ s (mem (by dsimp; omega))).1.ne' hz
  base := by
    intro s _
    simp [F,Fin.sum_univ_succ,get,price,size]
    ring
  pair := by
    intro a b s t hs ht hp hl
    apply (real_pair h hs ht hp hl).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_of_le_one_left (Nat.cast_nonneg _)
    unfold R L; split <;> norm_num

def save (h : Large d) : System.Saving (sys h) d (99 / 100) where
  pos := by norm_num
  le := by norm_num
  live := valid d
  down := (sys h).down
  pay := by
    intro b s t hs ht hp hl
    simpa only [sys,R,L,hl, eq_self,and_self, true_and, and_true, ite_true, Nat.cast_ofNat] using
      real_pair h hs ht hp hl.le

end
end SchrijverEulerianOrientations.Five
