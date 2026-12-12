import Conjectures.DefantDilatedTreeNarayana.Ops

/-! # Identifying two variables without binomial weights -/
noncomputable section
namespace TreeNarayana
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

set_option linter.unusedSectionVars false
variable {f : Arr I} {x y : I}

def move (p : I → ℕ) (x y : I) (i : ℕ) := p - Pi.single x i + Pi.single y i

def merge (f : Arr I) (x y : I) (k : ℕ) (p : I → ℕ) : ℝ :=
  if p y = 0 then ∑ i ∈ range (k+1), if i ≤ p x then f (move p x y i) else 0
  else 0

theorem dup_spl (x y : I) (p : I → ℕ) (k i : ℕ) :
    dup x (spl (some y) none (extend p) k i) =
      p + Pi.single y i + Pi.single x (k-i) := by
  funext j
  simp [dup,spl,extend,Pi.single_apply]

theorem unpad (f : Arr I) (hne : x ≠ y) (p : I → ℕ) {k i : ℕ} (hi : i ≤ k) :
    pad f (Pi.single x k) (p + Pi.single y i + Pi.single x (k-i)) =
      if i ≤ p x then f (move p x y i) else 0 := by
  by_cases h : i ≤ p x
  · have E : p + Pi.single y i + Pi.single x (k-i) = Pi.single x k + move p x y i := by
      funext j
      by_cases hj : j = x
      · subst j; simp [move,hne]; omega
      simp [move,hj]
    rw [E, pad_add, ite_eq_left h]
  · have hn : ¬ Pi.single x k ≤ p + Pi.single y i + Pi.single x (k-i) := by
      intro hx
      specialize hx x
      simp [hne] at hx
      omega
    rw [pad, ite_eq_right hn, ite_eq_right h]

/-- The parameter k is an optional cutoff on the y exponent
*before* identification. -/
theorem DL.merge_dl (hf : DL f) (hne : x ≠ y) (k : ℕ) : DL (merge f x y k) := by
  let a := fun p => pad f (Pi.single x k) (dup x p)
  let b := trunc a none k
  let c := trunc b (some y) k
  have hc : DL c := (((hf.pad_dl _).dup_dl x).trunc_dl none k).trunc_dl (some y) k
  have hcap : Cap c none k := by
    intro p hp
    have := trunc_cap b (some y) k p hp
    apply trunc_cap a none k p
    simpa [c,trunc,this,b] using hp
  obtain ⟨g,hg,h⟩ := hc.pair (by simp : some y ≠ none) (trunc_cap b _ _) hcap
  have E : merge f x y k = trunc (fun p => g (extend p)) y 0 := by
    funext p
    by_cases hp : p y = 0
    · simp only [merge,trunc,hp,le_refl,↓reduceIte]
      rw [h _ hp rfl]
      refine sum_congr rfl fun i hi => ?_
      have hk := Nat.le_of_lt_succ (mem_range.mp hi)
      have sy : spl (some y) none (extend p) k i (some y) ≤ k := by
        simp [spl,extend,hp,hk]
      have sn : spl (some y) none (extend p) k i none ≤ k := by
        simp [spl,extend]
      simp only [c,b,a,trunc,sy,sn,↓reduceIte,dup_spl,unpad f hne p hk]
    simp [merge,trunc,hp]
  rw [E]
  exact hg.drop.trunc_dl _ _

end TreeNarayana
