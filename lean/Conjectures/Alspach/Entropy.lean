import Conjectures.Alspach.Far

/-! Paying for all seed rectangles, using the generating function of
subsets. It is important that only the seed sets need to be counted. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop} {W : Finset V}
    {i : I} {x y : V} {E : Finset (I ⊕ V)}


lemma small_sets (V : Type*) [Fintype V] {l : ℝ} (pl : 1 ≤ l) (b : ℕ) :
    (#(smallSets V b):ℝ) ≤ Real.exp (b * (6*l) + Fintype.card V * (1/l^6)) := by
  let z := 1/l^6
  have lp : 0 < l := by linarith
  have zp : 0 < z := by unfold z; positivity
  have zl : z ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ pl)
  have size : (#(smallSets V b):ℝ) * z^b ≤ (1+z)^(Fintype.card V) := by
    calc
      _ = ∑ _M ∈ smallSets V b, z^b := by simp
      _ ≤ ∑ M ∈ smallSets V b, z^#M :=
        sum_le_sum fun M h => pow_le_pow_of_le_one zp.le zl (mem_filter.mp h).2
      _ ≤ ∑ M ∈ (univ : Finset V).powerset, z^#M :=
        sum_le_sum_of_subset_of_nonneg (fun _ _ => mem_powerset.mpr (subset_univ _))
          fun _ _ _ => by positivity
      _ = _ := by
        simpa using (prod_one_add (univ : Finset V) (f := fun _ => z)).symm
  have eq : z^b = 1/(l^6)^b := by simp [z]
  rw [eq,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at size
  have up : l^6 ≤ Real.exp (6*l) := by
    rw [← Real.exp_log (pow_pos lp 6),Real.exp_le_exp,Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos lp]
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,mul_comm]
  exact size.trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (show 1+z ≤ Real.exp z by linarith [Real.add_one_le_exp z]) _) (pow_le_pow_left₀
      (by positivity) up _) (by positivity) (by positivity))

namespace Far

variable {d l : ℝ}

lemma seed_cost (q : Far d l) (I V : Type*) [Fintype I] [Fintype V]
    (di : (Fintype.card I:ℝ) ≤ d) (nv : (Fintype.card V:ℝ) ≤ 4*d)
    {b : ℕ} (sb : (b:ℝ) ≤ errAt d l 8) :
    (#(seeds I V b):ℝ) ≤ Real.exp (errAt d l 5) := by
  have pl := q.pos
  have bi : b*l ≤ errAt d l 7 := by
    have := q.shift 1 7
    norm_num at this
    exact (mul_le_mul_of_nonneg_right sb pl.le).trans_eq this
  have vv := mul_le_mul_of_nonneg_right nv (show 0 ≤ 1/l^6 by positivity)
  have ii := mul_le_mul_of_nonneg_right di (show 0 ≤ 1/l^6 by positivity)
  have eq : d*(1/l^6) = errAt d l 6 := by simp [errAt,div_eq_mul_inv]
  rw [seeds,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  have v := small_sets V q.one b
  have i := small_sets I q.one b
  apply le_trans (mul_le_mul v (mul_le_mul i v (by positivity) (by positivity))
    (by positivity) (by positivity))
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [q.sep (by decide : 5 < 6),q.sep (by decide : 5 < 7),q.ep 5]

lemma poly (q : Far d l) {x y : ℝ} (h : errAt d l 87 / 100000 ≤ x*y) :
    1000*d*d*fee x y < 1 := by
  have v := q.vanish (by decide : 88 ≤ 150)
  have p := q.dp
  have sm : 1000*d*d ≤ Real.exp (errAt d l 88)^3 := by
    have a : 1000 ≤ Real.exp (errAt d l 88) := by
      linarith [q.big (by decide : 88 < 300),Real.add_one_le_exp (errAt d l 88)]
    rw [pow_succ,pow_two]
    have : 0 ≤ d := by linarith
    gcongr
  rw [fee,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul]
  apply sm.trans_lt
  rw [← Real.exp_nat_mul,Real.exp_lt_exp]
  push_cast
  linarith [q.sep (by decide : 87 < 88),q.ep 87]

lemma money (q : Far d l) {X Y M : ℕ}
    (xm : (X:ℝ) ≤ 3*d) (yc : (Y:ℝ) ≤ Real.exp (errAt d l 5))
    (mn : (M:ℝ) ≤ 8*d) :
    budget X Y ((1/l^44)/4096) (errAt d l 42) ((1/l^2)/4096) (errAt d l 2) M := by
  have dp := q.dp
  have pl := q.pos
  have eq := q.scaled 42 44
  have c := q.scaled 2 2
  change errAt d l 42 * (1/l^44) = errAt d l 86 at eq
  change errAt d l 2 * (1/l^2) = errAt d l 4 at c
  have small := q.poly (x := (1/l^44)/4096) (y := errAt d l 42/2)
    (by linarith [q.sep (by decide : 86 < 87), q.ep 86])
  let f := fee ((1/l^44)/4096) (errAt d l 42/2)
  have hf : 0 < f := Real.exp_pos _
  have low : (M+1:ℝ) * (((X+1:ℝ)*2 + 1)*f) ≤ (500*d*d)*f := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hf.le
    nlinarith
  have v := q.vanish (by decide : 5 ≤ 150)
  have md : 2*(M+1:ℝ) ≤ Real.exp (errAt d l 5)^2 := by
    have a := Real.add_one_le_exp (errAt d l 5)
    nlinarith [q.big (by decide : 5 < 300)]
  have high : 2*((M+1:ℝ) * (Y*fee ((1/l^2)/4096) (errAt d l 2))) < 1 := by
    rw [← mul_assoc,← mul_assoc,fee,Real.exp_neg,← div_eq_mul_inv,
      div_lt_iff₀ (Real.exp_pos _),one_mul]
    apply lt_of_le_of_lt (mul_le_mul md yc (by positivity) (by positivity))
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_lt_exp]
    push_cast
    linarith [q.sep (by decide : 4 < 5),q.ep 4]
  unfold budget
  rw [mul_add]
  unfold f at low
  linarith

end Far

end Alspach
