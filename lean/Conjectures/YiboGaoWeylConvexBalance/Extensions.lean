import Conjectures.YiboGaoWeylConvexBalance.Join

/-! # Exact multiplicities, conditioned on an individual walk -/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls Finset
noncomputable section
open Classical

namespace Fibre

variable {X Z : Type} [Fintype X] [Fintype Z] {E : Edges X} {G : Edges Z}
    {S : Walls} {q : ℕ} {c : Cap} (f : Fibre E G S q c)

theorem extensions (p : Walk S q) :
    (univ.filter fun I => (f.code I).1 = p).card = c.weight (p.atTime q) := by
  simpa [sum_boole,ite_mul] using f.regular_sum (fun w => if w = p then 1 else 0)

theorem extensionsWith (p : Walk S q) (z : Z) :
    (univ.filter fun I => (f.code I).1 = p ∧ (f.code I).2.val z = true).card =
      c.member (side G z true) (p.atTime q) := by
  have eq := f.split_sum (fun w J => if w = p ∧ J.val z = true then 1 else 0)
  simp only [sum_boole,Nat.cast_id] at eq
  rw [eq,Finset.sum_eq_single p]
  · simp only [true_and]
    rw [block_sum]
    simp [constant,Cap.member,side,Side,Nat.card_eq_fintype_card,Fintype.card_subtype]
  · intro w _ ne
    simp [ne]
  · simp

end Fibre

variable {X : Type} [LinearOrder X] [Fintype X] {L : X → ℕ} {E : Edges X}
  {d : Bool} {n q : ℕ} {x y : X}

namespace Seam

variable (s : Seam E L n d q x y)
include s

theorem attained_iff (k : ℕ) :
    (∃ z, side (tailE E L (q+1)) z true = k) ↔
      (terminal d n q (offset L q x)).HasCount k := by
  rw [s.peak.counts.2]
  have := s.kn
  have no : q+1 = n → d = true := by
    intro eq; exact (s.laws.tip x y (eq ▸ s.bad)).1
  cases d <;> simp [attained,terminal,Cap.HasCount] at *; omega

end Seam

end
end YiboGaoWeylConvexBalance.Peaks
