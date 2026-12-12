import Conjectures.Sheehan.Angles

/-! # Splitting a finite verification across independent kernel reductions -/
namespace Sheehan.Sheet

variable {α : Type} {p : α → Route → Bool} {l : List α}

def verifyRoutes (p : α → Route → Bool) : List α → List Route → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a::t, o::w => p a o && verifyRoutes p t w

def Visited (p : α → Route → Bool) (l : List α) : Prop :=
  ∀ a ∈ l, ∃ o, p a o

theorem advanceRoute (w : List Route) (h : verifyRoutes p l w = true)
    (tail : Visited p (l.drop w.length)) : Visited p l := by
  induction w generalizing l with
  | nil => exact tail
  | cons o w ih =>
    cases l with
    | nil => simp [Visited]
    | cons a t =>
      simp only [verifyRoutes,Bool.and_eq_true] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨o,h.1⟩
      exact ih h.2 (by simpa using tail) b hb

theorem allVisited (h : l.isEmpty = true) : Visited p l := by
  simp at h
  simp [h,Visited]

end Sheehan.Sheet
