import Conjectures.NbKConcrete
import Conjectures.NbKSufficiency

/-! All-orders lower estimate for both nonbacktracking Kemeny constants. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

namespace Chain
variable {k : ℕ} (C : Chain V k)

theorem layout (hc : ∀ i < k, (C.cell (i+1)).card = 4) :
    ∃ P : Fin k → Tile V, C.net.Layout (C.cell 0) (C.cell (k+1)) (C.left 0) (C.right (k+1))
      univ P := by
  have he (i : Fin k) := C.tile i.val i.isLt (hc _ i.isLt)
  let P (i : Fin k) := (he i).choose
  have hp (i : Fin k) : (P i).body = C.cell (i.val+1) := (he i).choose_spec.2
  refine ⟨P, ⟨?_, ?_, ?_, fun i _ => (he i).choose_spec.1, ?_, ?_⟩⟩
  · rw [disjoint_left]
    intro x h1 h2
    rw [mem] at h1 h2
    omega
  · rw [mem]; exact C.ll _ (by omega)
  · rw [mem]; exact C.lr _ le_rfl
  · intro i _
    rw [hp, disjoint_left]
    intro x h1 h2
    simp only [mem_union, mem] at h1 h2
    omega
  · intro i _ j _ hij
    change Disjoint (P i).body (P j).body
    rw [hp, hp, disjoint_left]
    intro x h1 h2
    rw [mem] at h1 h2
    exact hij (Fin.ext (by omega))

theorem lower (a b k : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    ∃ G : Net (Nodes a b k), G.Admissible ∧
      ∀ K : ℝ, K = G.KE ∨ K = G.KV →
      let n := (a : ℝ) + b + 4*k
      n^3 / 297 - K ≤ 27*n^2 + n * (((a : ℝ)-n/3)^2 + ((b : ℝ)-n/3)^2 + 2*a + 2*b) := by
  let C := exampleChain ha hb k
  obtain ⟨hl, hr⟩ := end_size ha hb k
  have hc : ∀ i < k, (C.cell (i+1)).card = 4 := fun i hi => mid_size ha hb i hi
  have big (i : ℕ) (hi : i ≤ k+1) : 4 ≤ (C.cell i).card := by
    rcases i with _ | i
    · exact ha.trans hl.ge
    by_cases h : i = k
    · subst i
      exact hb.trans hr.ge
    exact (hc i (by omega)).ge
  obtain ⟨P,hP⟩ := C.layout hc
  have h := C.admissible big
  refine ⟨C.net, h, fun K hk => ?_⟩
  have he := sufficient h hP K hk
  have hn : (Fintype.card (Nodes a b k) : ℝ) = a + (b : ℝ) + 4*k := by
    simp [Nodes, Fintype.card_sum, Fintype.card_prod]
    <;> ring
  change (C.cell 0).card = a at hl
  change (C.cell (k+1)).card = b at hr
  simp only [C.loss_cell _ hP.memA, C.loss_cell _ hP.memB, card_univ, Fintype.card_fin,
    hn, hl, hr] at he
  dsimp only
  linarith only [he]

end Chain

/-- Uniform witnesses for the lower side. Both clocks are within the stated
one-sided bound on the same admissible graph of order exactly n. -/
theorem witnesses (n : ℕ) (hn : 12 ≤ n) :
    ∃ (a b k : ℕ) (G : Net (Chain.Nodes a b k)),
      Fintype.card (Chain.Nodes a b k) = n ∧ G.Admissible ∧
      ∀ K : ℝ, K = G.KE ∨ K = G.KV → (n : ℝ)^3/297 - 32*(n : ℝ)^2 ≤ K := by
  let k := n / 12
  let a := n / 3
  let b := n - 4*k - a
  have ha : 4 ≤ a := by unfold a; omega
  have hb : 4 ≤ b := by unfold b k a; omega
  have eq : a + b + 4*k = n := by unfold b k a; omega
  obtain ⟨G, h, he⟩ := Chain.lower a b k ha hb
  refine ⟨a, b, k, G, ?_, h, fun K hk => ?_⟩
  · simp [Chain.Nodes, Fintype.card_sum, Fintype.card_prod]; omega
  have eq' : (a : ℝ) + b + 4*k = n := by exact_mod_cast eq
  have na : 3*(a : ℝ) ≤ n := by exact_mod_cast (show 3*a ≤ n by unfold a; omega)
  have an : (n : ℝ) ≤ 3*a + 2 := by exact_mod_cast (show n ≤ 3*a+2 by unfold a; omega)
  have nb : (n : ℝ) ≤ 3*b := by exact_mod_cast (show n ≤ 3*b by unfold b a k; omega)
  have bn : 3*(b : ℝ) ≤ n + 13 := by exact_mod_cast (show 3*b ≤ n+13 by unfold b a k; omega)
  have sa : ((a : ℝ)-n/3)^2 ≤ 1 := by
    nlinarith only [na, an, mul_nonneg (sub_nonneg.mpr na) (sub_nonneg.mpr an)]
  have sb : ((b : ℝ)-n/3)^2 ≤ 19 := by
    nlinarith only [nb, bn, mul_nonneg (sub_nonneg.mpr nb) (sub_nonneg.mpr bn)]
  have nn : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have bound : ((a : ℝ)-n/3)^2 + ((b : ℝ)-n/3)^2 + 2*a + 2*b ≤ 5*n := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hK := he K hk
  simp only [eq'] at hK
  linarith only [hK, mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Net
end NbK

