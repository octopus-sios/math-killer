import Conjectures.GesselZhuang.DownStep
import Conjectures.GesselZhuang.RunTransforms

/-!
# All seven normalized rows have fixed-index kernel expansions
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

private theorem run_induction {L : Bool} (U : ℕ → ℕ → ℝ → ℝ)
    (hz : ∀ m z, U 0 m z = 0)
    (hs : ∀ k, Expansion (k+1) L (fun m z => U k m z + U (k+1) m z))
    (k : ℕ) (hk : 1 ≤ k) : Expansion k L (U k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    apply (hs 0).factor zero_lt_one
    intro m _ z _
    simp [hz]
  | succ k hk ih =>
    apply Expansion.step hk (hs k) ih zero_lt_one
    intro m _ z _
    simp

private def U (L : Bool) (k m : ℕ) := normRow m (if L then .f else .e) k

private theorem consecutive (L : Bool) (k : ℕ) :
    Expansion (k+1) L (fun m z => U L k m z + U L (k+1) m z) := by
  let i := k/2
  rcases (show k = 2*i ∨ k = 2*i+1 by unfold i; omega) with he|he
  · have hh := peak_expansion false L i
    rw [show alphabetIndex false i = k+1 by simp [alphabetIndex, ← he]] at hh
    apply hh.factor zero_lt_one
    intro m _ z _
    simp only [one_mul]
    rw [he]
    exact odd_runs m L i z
  have hh := peak_expansion true L i
  rw [show alphabetIndex true i = k+1 by simp [alphabetIndex, ← he]] at hh
  apply hh.factor zero_lt_one
  intro m _ z hz
  simp only [one_mul]
  rw [he]
  exact even_runs m L i hz

theorem runs_expansion (L : Bool) (k : ℕ) (hk : 1 ≤ k) : Expansion k L (U L k) := by
  apply run_induction (U L) _ (consecutive L) k hk
  intro m z
  have hu (p : Perm m) : udr p ≠ 0 := by unfold udr; omega
  cases L <;> simp [U, normRow, row, stat, hu]

theorem birun_expansion (k : ℕ) (hk : 1 ≤ k) :
    Expansion k false (fun m => normRow m .g k) := by
  apply run_induction (fun j m => normRow m .g j) _ _ k hk
  · intro m z
    have hu (p : Perm m) : br p ≠ 0 := by unfold br; omega
    simp [normRow, row, stat, hu]
  intro j
  apply (runs_expansion false (j+1) (by omega)).factor (show (0:ℝ) < 2 by norm_num)
  intro m hm z _
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  exact (birun_norm m j z).symm

theorem all_expansions (fam : Family) (k : ℕ) (hk : 0 < index fam k) :
    Expansion (index fam k) (left fam) (fun m => normRow m fam k) := by
  cases fam
  · exact peak_expansion true false k
  · exact peak_expansion false true k
  · exact peak_expansion false false k
  · exact peak_expansion true true k
  · exact runs_expansion false k hk
  · exact runs_expansion true k hk
  · exact birun_expansion k hk

end
end GesselZhuang.Joint
