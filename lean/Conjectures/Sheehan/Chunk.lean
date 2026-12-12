import Conjectures.Sheehan.Issue

/-! # Splitting a finite verification across independent kernel reductions -/
namespace Sheehan.Sheet

variable {α : Type} {p : α → Offer → Bool} {l : List α}

def accepts (p : α → Offer → Bool) : List α → List Offer → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a::t, o::w => p a o && accepts p t w

def Solved (p : α → Offer → Bool) (l : List α) : Prop :=
  ∀ a ∈ l, ∃ o, p a o

theorem advance (w : List Offer) (h : accepts p l w = true)
    (tail : Solved p (l.drop w.length)) : Solved p l := by
  induction w generalizing l with
  | nil => exact tail
  | cons o w ih =>
    cases l with
    | nil => simp [Solved]
    | cons a t =>
      simp only [accepts,Bool.and_eq_true] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨o,h.1⟩
      exact ih h.2 (by simpa using tail) b hb

theorem finished (h : l.isEmpty = true) : Solved p l := by
  simp at h
  simp [h,Solved]

end Sheehan.Sheet
