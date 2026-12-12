import Mathlib.Tactic.Choose
import Conjectures.ManickamMiklosSinghi.TransferFixed

/-! Restricted MMS from the capped surplus criterion. -/
namespace ManickamMiklosSinghi
open Finset Sampling

/-- Bounded support, arbitrary nonnegative total. Only the capped strict
Bernoulli bound at the specified finite dimensions and biases is used. -/
theorem restricted_mms_of_surplus (M : ℕ) (ε : ℝ) (hε : 0 < ε)
    (sur : ∀ m ≤ M, Surplus m (1/(3+ε))) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 0 < k → (3+ε)*k ≤ n →
      ∀ x : Fin n → ℝ, 0 ≤ ∑ i,x i →
      (univ.filter fun i => 0 ≤ x i).card ≤ M →
      (∀ i j, x i < 0 → x j < 0 → x i = x j) →
      (n-1).choose (k-1) ≤ (nonnegKSubsets n k x).card := by
  let q := 1/(3+ε)
  have hq : q ≤ 1/3 := by
    exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_right hε.le)
  have aux (i : Fin (M+1)) := transfer_fixed q hq (sur i (by omega))
  choose N hN using aux
  refine ⟨(∑ i,N i)+1,?_⟩
  intro n k hn hk hb x hx hc he
  let i : Fin (M+1) := ⟨(univ.filter fun j => 0 ≤ x j).card,by omega⟩
  have ht := single_le_sum (s:=univ) (fun j _ => Nat.zero_le (N j)) (mem_univ i)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply hN i n k (by omega) hk _ x hx rfl he
  rw [div_le_div_iff₀ hn' (by linarith : 0 < 3+ε)]
  linarith

/-- Transfer to the exact zero-sum, large-n-and-k statement in SOURCE.tex. -/
theorem milojevicSudakovThree_of_surplus
    (sur : ∀ m q, q < 1/3 → Surplus m q) : milojevicSudakovConjectureThree := by
  intro ε C hε _
  obtain ⟨M,hM⟩ := exists_nat_gt C
  have hq : 1/(3+ε) < 1/3 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  obtain ⟨N,hN⟩ := restricted_mms_of_surplus M ε hε (fun m _ => sur _ _ hq)
  refine ⟨N,?_⟩
  intro n k hn _ hk hb x hx hc he
  exact hN n k hn hk hb x hx.ge (by exact_mod_cast hc.trans hM.le) he

end ManickamMiklosSinghi
