import Conjectures.Alspach.Rect

/-! Scale separation. All constants here are absolute. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {X J : Type*} {A B : Finset X} {H S : Finset (Finset X)}


def errAt (d l : ℝ) (i : ℕ) := d / l^i

structure Far (d l : ℝ) : Prop where
  large : 10^40 ≤ l
  plenty : l^300 ≤ d

namespace Far

variable {d l : ℝ}

lemma one (q : Far d l) : 1 ≤ l := by linarith [q.large]

lemma pos (q : Far d l) : 0 < l := by linarith [q.one]

lemma dp (q : Far d l) : 1 ≤ d :=
  le_trans (one_le_pow₀ q.one) q.plenty

lemma ep (q : Far d l) (i : ℕ) : 0 < errAt d l i :=
  div_pos (by linarith [q.dp]) (pow_pos q.pos i)

lemma sep (q : Far d l) {i j : ℕ} (h : i < j) : 10^40 * errAt d l j ≤ errAt d l i := by
  have p := q.pos
  have hb : (10:ℝ)^40 * l^i ≤ l^j := calc
    _ ≤ l*l^i := by gcongr; exact q.large
    _ = l^(i+1) := by rw [pow_succ']
    _ ≤ l^j := pow_le_pow_right₀ q.one h
  have d0 : 0 ≤ d := by linarith [q.dp]
  unfold errAt
  field_simp
  <;> nlinarith [mul_le_mul_of_nonneg_right hb d0]

lemma big (q : Far d l) {i : ℕ} (hi : i < 300) : 10^40 ≤ errAt d l i := by
  have := q.sep hi
  have le : 1 ≤ errAt d l 300 := (one_le_div (pow_pos q.pos _)).mpr q.plenty
  linarith

lemma shift (q : Far d l) (i j : ℕ) :
    errAt d l (i+j) * l^i = errAt d l j := by
  have p := q.pos
  unfold errAt
  rw [pow_add]
  field_simp

lemma scaled (q : Far d l) (i j : ℕ) :
    errAt d l i * (1/l^j) = errAt d l (i+j) := by
  have p := q.pos
  unfold errAt
  rw [pow_add]
  field_simp

lemma vanish (q : Far d l) {i : ℕ} (hi : i ≤ 150) :
    d ≤ Real.exp (errAt d l i) := by
  have p := q.pos
  have a : l^i ≤ errAt d l i := by
    rw [errAt,le_div_iff₀ (by positivity),← pow_add]
    exact (pow_le_pow_right₀ q.one (by omega : i+i ≤ 300)).trans q.plenty
  have b : d ≤ errAt d l i * errAt d l i :=
    calc
      _ = errAt d l i * l^i := by unfold errAt; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left a (q.ep _).le
  have c := Real.add_one_le_exp (errAt d l i / 3)
  have e : Real.exp (errAt d l i) = Real.exp (errAt d l i / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num <;> ring
  rw [e]
  have low : 10^40 ≤ errAt d l i := q.big (by omega)
  have hi' : 10 ≤ Real.exp (errAt d l i / 3) := by linarith
  nlinarith [sq_nonneg (Real.exp (errAt d l i / 3)),pow_le_pow_left₀
    (by have := q.ep i; positivity) c 2,
    mul_le_mul_of_nonneg_right hi' (sq_nonneg (Real.exp (errAt d l i / 3)))]

end Far

end Alspach
