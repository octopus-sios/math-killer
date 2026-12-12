import Conjectures.StanleyJackPaths
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.NormNum

/-!
# Row coordinates and the exchange identity over ℚ(α)

A finite diagram is padded with empty rows, in bottom-first order.
Empty rows contribute positions 0,1,… . All pole exclusions and
injectivity in the exchange are proved here for arbitrary nonnegative
row lengths. The row monotonicity condition is needed for interpreting
the edges as diagram steps, not for the exchange itself.
-/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section

abbrev Q := RatFunc ℚ
def α : Q := RatFunc.X
abbrev Rows (N : ℕ) := Fin N → ℕ
variable {N : ℕ}

def lin (i j : ℕ) : Q := α*i+j

theorem lin_inj {i j k l : ℕ} (h : lin i j = lin k l) : i = k ∧ j = l := by
  have he : (Polynomial.X : Polynomial ℚ)*(i : Polynomial ℚ) + (j : Polynomial ℚ) =
      Polynomial.X*(k : Polynomial ℚ) + (l : Polynomial ℚ) := by
    apply RatFunc.algebraMap_injective
    simpa only [map_add, map_mul, map_natCast, RatFunc.algebraMap_X, lin, α] using h
  have e₀ := congrArg (Polynomial.eval (0:ℚ)) he
  have e₁ := congrArg (Polynomial.eval (1:ℚ)) he
  simp at e₀ e₁
  exact ⟨by simpa [e₀] using e₁, e₀⟩

theorem lin_ne (i j : ℕ) (h : 0 < i+j) : lin i j ≠ 0 := by
  intro he
  have := lin_inj (show lin i j = lin 0 0 from he.trans (by simp [lin]))
  omega

theorem alpha_generic : Generic α := by
  intro i j h
  have := lin_inj (show lin 0 i = lin 1 j by simp [lin, h, add_comm])
  omega

def pos (p : Rows N) (i : Fin N) := lin (p i) i.val

theorem pos_inj (p : Rows N) : Function.Injective (pos p) :=
  fun _ _ h => Fin.ext (lin_inj h).2

theorem pos_clean (p : Rows N) (s : Finset (Fin N)) :
    Clean α (-1) (s.image (pos p)) := by
  constructor
  · intro y hy z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    intro he
    have hh := lin_inj (show lin (p i) i.val = lin (p j+1) j.val by
      change pos p i = _
      rw [he]; unfold pos lin; push_cast; ring)
    have h : i = j := Fin.ext hh.2
    rw [h] at hh
    omega
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    intro he
    apply lin_ne (p i) (i.val+1) (by omega)
    rw [show lin (p i) (i.val+1) = pos p i + 1 by unfold pos lin; push_cast; ring, he]
    ring
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    intro he
    have := lin_inj (show lin (p i) (i.val+1) = lin 1 0 by
      rw [show lin (p i) (i.val+1) = pos p i + 1 by unfold pos lin; push_cast; ring, he]
      unfold lin; push_cast; ring)
    omega

/-- An empty tail of length n, also unchanged by the net displacement. -/
theorem row_exchange (p : Rows N) (A B : Finset (Fin N)) (h : Disjoint A B)
    (n : ℕ) (hn : n ≤ N)
    (hz : ∀ i : Fin N, i.val < n → p i = 0 ∧ i ∉ A ∪ B)
    (φ : ℕ → Q) (hc : Cut n φ) :
    peaks α (pos p) A B φ = valleys α (pos p) A B (contract α n φ) := by
  refine pieri_exchange α alpha_generic _ (pos_inj p) A B h n (pos_clean p _) ?_ φ hc
  intro z h'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
  have he := mem_range.mp hj
  let i : Fin N := ⟨j,by omega⟩
  have hx := hz i he
  exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hx.2⟩,by rw [pos, hx.1]; simp [lin,i]⟩

def addBoxes (p : Rows N) (s : Finset (Fin N)) : Rows N :=
  fun i => if i ∈ s then p i+1 else p i

theorem pos_add (p : Rows N) (s : Finset (Fin N)) :
    pos (addBoxes p s) = shift α (pos p) s := by
  funext i
  by_cases h : i ∈ s <;> simp [pos, lin, shift, addBoxes, h]
  ring

def U (p : Rows N) (s : Finset (Fin N)) := rise α (pos p) s
def D (p : Rows N) (s : Finset (Fin N)) := fall α (pos p) s

/-- A forbidden up step crosses an adjacent pair of equal lengths,
hence has a zero factor. -/
theorem up_legal (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hu : U p s ≠ 0) : Monotone (addBoxes p s) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ N =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have ht := hp (Fin.castSucc_le_succ i)
      by_cases hi : i.castSucc ∈ s <;> by_cases hj : i.succ ∈ s <;>
        simp only [addBoxes, hi, hj, ↓reduceIte]
      · omega
      · by_contra hn
        have he : p i.succ = p i.castSucc := by omega
        apply hu
        unfold U rise tri
        refine prod_eq_zero (mem_univ i.castSucc) (prod_eq_zero (mem_univ i.succ) ?_)
        have hx : pos p i.succ - pos p i.castSucc = 1 := by
          simp [pos, lin, he]
        simp [risePair, hi, hj, hx, f_one α alpha_generic]
      · omega
      · exact ht

end
end StanleyJackNearPieri.Exchange
