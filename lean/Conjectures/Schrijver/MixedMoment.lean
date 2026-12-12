import Conjectures.Schrijver.MixedGrid

namespace SchrijverEulerianOrientations.Mix
open Finset Five
open scoped Classical
noncomputable section

def start (k : ℕ) : C → ℝ
  | .inl x => if k=8 then 0 else Four.four.start k x
  | .inr _ => if k=8 then 1 else 0
theorem start_nn (k x) : 0 ≤ start k x := by
  cases x <;> simp only [start] <;> split <;> positivity

def factor (k : ℕ) : ℝ := if k=8 then (D:ℝ)^k*5 else 4
theorem factor_pos (k) : 0 < factor k := by unfold factor D; split <;> positivity

def amount (j k : ℕ) : ℝ :=
  if j+k=8 then (if z^j*t^k=1 then (D:ℝ)^(j+k)*5 else 0)
  else if j=k then 4 else 0

theorem avg (j k : ℕ) (h : EvenTo 8 (j+k)) :
    Graph.moment A B (start (j+k)) j k = (amount j k : ℂ) := by
  by_cases hh : j+k=8
  · let a := z^j*t^k
    have hv : a^5 = 1 := by
      unfold a
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm j,mul_comm k,pow_mul,pow_mul,psi.1,psi.2]; simp
    have he (i : F) : A (.inr i) ^ j * B (.inr i) ^ k =
        (D:ℂ)^(j+k) * a^i.val := by
      simp only [A,B,a]; ring
    simp only [Graph.moment,Fintype.sum_sum_type,start,he,ite_eq_left hh,Complex.ofReal_one,
      Complex.ofReal_zero,zero_mul,one_mul,sum_const_zero,zero_add,← mul_sum,amount]
    split
    · next ha => simp [a,ha,F]
    · next ha =>
      have hz : (∑ i : F, a^i.val) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => a^i)]
        apply mul_right_cancel₀ (sub_ne_zero.mpr (show a ≠ 1 from ha))
        rw [geom_sum_mul,hv,sub_self,zero_mul]
      simp [hz]
  · have ht : ∀ i l : Fin 7, EvenTo 6 (i.val+l.val) →
        Four.four.Check i.val l.val (if i.val=l.val then 4 else 0) := by decide +kernel
    have H := Grid.evaluate (T := Four.four) (z := Complex.I) (by simp [Four.four])
      (ht ⟨j,by omega⟩ ⟨k,by omega⟩ (by unfold EvenTo; dsimp; omega))
    change Graph.moment (Four.four.A Complex.I) (Four.four.B Complex.I)
      (fun i => Four.four.start (j+k) i) j k = ((if j=k then 4 else 0:ℕ):ℂ) at H
    simpa [apply_ite Complex.ofReal,Graph.moment,Fintype.sum_sum_type,start,hh,amount,A,B] using H

variable {V : Type*} [Fintype V] [LinearOrder V] {G : Graph V} {s : Finset V}

theorem majorize (h : ∀ i ∈ s, EvenTo 8 (G.deg s i)) :
    G.count s * (∏ i ∈ s, factor (G.deg s i)) ≤
      G.spin s (fun _ _ x y => M x y) (fun i => start (G.deg s i)) := by
  classical
  let L := G.spin s (fun _ _ => pair) (fun i => start (G.deg s i))
  have he : L = ∑ o : G.Dir s, ∏ i ∈ s, amount (Graph.outs o i) (Graph.ins o i) := by
    apply Complex.ofReal_injective
    unfold L
    rw [Graph.spin_moments (fun _ => A) (fun _ => B) (fun _ _ => edge),
      Complex.ofReal_sum]
    apply sum_congr rfl
    intro o _
    rw [Complex.ofReal_prod]
    apply prod_congr rfl
    intro i hi
    rw [← Graph.split_degree o hi]
    exact avg _ _ (by rw [Graph.split_degree o hi]; exact h i hi)
  apply le_trans (b := L)
  · rw [he,Graph.count,← sum_boole,sum_mul]
    apply sum_le_sum
    intro o _
    split
    · next ho =>
      rw [one_mul]
      apply le_of_eq
      apply prod_congr rfl
      intro i hi
      rw [← Graph.split_degree o hi,ho i hi,amount,← mul_pow,zt,one_pow]
      simp [factor]
    rw [zero_mul]
    apply prod_nonneg
    intro i _
    unfold amount
    split_ifs <;> positivity
  · unfold L Graph.spin
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro σ _
    unfold Graph.term
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => start_nn _ _)
    apply le_trans (le_abs_self _)
    rw [abs_prod]
    generalize G.edges s = es
    induction es using Finset.induction_on with
    | empty => simp
    | @insert e es hn ih =>
      rw [prod_insert hn,prod_insert hn]
      exact mul_le_mul (dominates _ _) ih (prod_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

end
end SchrijverEulerianOrientations.Mix
