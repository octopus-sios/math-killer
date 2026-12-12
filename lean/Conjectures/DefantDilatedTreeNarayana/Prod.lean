import Conjectures.DefantDilatedTreeNarayana.Tensor
import Conjectures.DefantDilatedTreeNarayana.Merge

/-! # Denormalized Lorentzian product theorem

Independent elementary proof of Brändén–Huh, Corollary 3.8, in
coefficient form. Convolute one coordinate at a time, keeping
any variables not yet identified in separate blocks.
-/
noncomputable section
namespace TreeNarayana
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

open Sum
set_option linter.unusedSectionVars false

/-- Identify matching pairs in a list of coordinates, left to right
in the nested Cauchy sum. All variables not listed are disjoint.
The first exponent holds the combined powers; the second holds
the powers in the second block not being identified. -/
def conv (f g : Arr I) : List I → (I → ℕ) → (I → ℕ) → ℝ
  | [],p,q => f p * g q
  | i::l,p,q => ∑ j ∈ range (p i + 1), conv f g l (p - Pi.single i j) (q + Pi.single i j)

def combine (f g : Arr I) (l : List I) (a : I ⊕ I → ℕ) : ℝ :=
  if ∀ i ∈ l, a (inr i) = 0 then conv f g l (a ∘ inl) (a ∘ inr) else 0

variable {f g : Arr I} {d r : ℕ}

theorem conv_zero (hg : Pure g r) (l : List I) (p q : I → ℕ) (i : I) (hi : r < q i) :
    conv f g l p q = 0 := by
  induction l generalizing p q with
  | nil =>
    have h : g q = 0 := by
      by_contra hn
      have hh : q i ≤ mass q := single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [hg _ hn] at hh
      omega
    simp [conv,h]
  | cons j l ih =>
    rw [conv]
    exact sum_eq_zero fun k _ => ih _ _ (by simp; omega)

theorem combine_cons (hg : Pure g r) (i : I) (l : List I) (hi : i ∉ l) :
    combine f g (i::l) = merge (combine f g l) (inl i) (inr i) r := by
  funext a
  obtain ⟨p,q,rfl⟩ := join_surj a
  by_cases h : q i = 0
  · have E (j : ℕ) : move (join p q) (inl i) (inr i) j =
        join (p - Pi.single i j) (q + Pi.single i j) := by
      funext a; cases a <;> simp [move,Pi.single_apply]
    have U (j : ℕ) : (∀ k ∈ l, (q + (Pi.single i j : I → ℕ)) k = 0) ↔ ∀ k ∈ l, q k = 0 := by
      have hk (k) (hk : k ∈ l) : k ≠ i := fun e => hi (e ▸ hk)
      constructor <;> intro H k hkl <;> specialize H k hkl <;>
        simpa [hk k hkl] using H
    simp only [merge,joinR,h,↓reduceIte,E,combine,List.forall_mem_cons,joinL,U,true_and]
    by_cases hz : ∀ k ∈ l, q k = 0
    · simp only [ite_eq_left hz]
      change conv f g (i::l) p q =
        ∑ j ∈ range (r+1), if j ≤ p i then conv f g l (p - Pi.single i j)
          (q + Pi.single i j) else 0
      rw [conv]
      let u j := conv f g l (p - Pi.single i j) (q + Pi.single i j)
      have hu j (hj : r < j) : u j = 0 := conv_zero hg l _ _ i (by simp [h,hj])
      rw [← sum_filter]
      change (∑ j ∈ range (p i + 1), u j) =
        ∑ j ∈ (range (r+1)).filter (fun j => j ≤ p i), u j
      symm
      apply sum_subset
      · intro j hj
        exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hj).2)
      · intro j hj hj'
        apply hu
        simp at hj hj'
        omega
    simp only [ite_eq_right hz,ite_self,sum_const_zero]
  simp [combine,merge,h]

theorem DL.combine_dl (hf : DL f) (hg : DL g) (hd : Pure f d) (hr : Pure g r)
    {l : List I} (hl : l.Nodup) : DL (combine f g l) := by
  induction l with
  | nil =>
    have E : combine f g [] = tensor f g := by funext a; simp [combine,conv,tensor]
    rw [E]
    exact hf.tensor_dl hg hd
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [combine_cons hr i l hi]
    exact (ih hl).merge_dl (by simp) _

/-- Convolution in each of the listed coordinates; specialize to a
nodup enumeration of I for the ordinary polynomial product. -/
theorem DL.product (hf : DL f) (hg : DL g) (hd : Pure f d) (hr : Pure g r)
    {l : List I} (hl : l.Nodup) : DL (fun p => conv f g l p 0) := by
  have E : (fun p => conv f g l p 0) = fun p => combine f g l (join p 0) := by
    funext p; unfold combine
    rw [ite_eq_left (by simp)]; rfl
  rw [E]
  apply (hf.combine_dl hg hd hr hl).face inl
  · intro p i; rw [jl]
  · exact fun _ _ _ h => h
  · rintro p q (i|j) h
    · exact ⟨i,rfl,h⟩
    exact False.elim (lt_irrefl 0 h)

end TreeNarayana
