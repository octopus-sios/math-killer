import Conjectures.BinderVecchiRefinedHodgeRoots.Double
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exterior degree one of the ordinary Bergman Koszul complex,
in the monomial basis of the face ring. The two exterior generators
on the incoming side are indexed by *ordered* pairs: these span Λ²,
so repeating them with the opposite signs does not change the image. -/
namespace BinderVecchiRefinedHodgeRoots.Example
noncomputable section
open Classical Function Set
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E : Type} {r : ℕ} (M : Flats (Option E) r)
abbrev MS (E : Type) := Multiset (Set (Option E))

def OK (m : MS E) :=
  (∀ F ∈ m, M.flat F ∧ F ≠ ∅ ∧ F ≠ univ) ∧
  ∀ F ∈ m, ∀ G ∈ m, F ⊆ G ∨ G ⊆ F

def Mon (d : ℕ) := {m : MS E // m.card = d ∧ OK M m}

instance [Fintype E] (d : ℕ) : Fintype (Mon M d) :=
  Fintype.ofInjective (β := Sym (Set (Option E)) d) (fun m => (⟨m.val,m.property.1⟩ : Sym (Set (Option E)) d))
    (fun _ _ h => Subtype.ext (congrArg (fun z : Sym (Set (Option E)) d => z.val) h))

def ray (F : Set (Option E)) (a : E) : ℚ :=
  (if some a ∈ F then 1 else 0) - (if none ∈ F then 1 else 0)

variable [Fintype E]

/-- Entry of multiplication by the restriction of the character e_a* - e_o*.
Both source and target are standard monomials; the equality test already
excludes products in the nonface ideal. -/
def entry (m n : MS E) (a : E) : ℚ :=
  ∑ F : Set (Option E), if m = F ::ₘ n then ray F a else 0

theorem entry_cons (n : MS E) (F : Set (Option E)) (a : E) :
    entry (F ::ₘ n) n a = ray F a := by
  unfold entry
  rw [Finset.sum_eq_single F]
  · simp
  · intro G _ h
    exact if_neg (by simpa using Ne.symm h)
  simp

theorem entry_ne {m n : MS E} (a : E) (h : entry m n a ≠ 0) :
    ∃ F, m = F ::ₘ n ∧ ray F a ≠ 0 := by
  by_contra! e
  apply h
  exact Finset.sum_eq_zero (fun F _ => by split <;> first | rfl | apply e F; assumption)

def Q (d : ℕ) : Matrix (Mon M (d+1)) (Mon M d × E) ℚ :=
  Matrix.of (fun t w => entry t.val w.1.val w.2)
def P (d : ℕ) : Matrix (Mon M d × E) (Mon M (d-1) × E × E) ℚ :=
  Matrix.of (fun w u =>
    (if w.2 = u.2.2 then entry w.1.val u.1.val u.2.1 else 0) -
    (if w.2 = u.2.1 then entry w.1.val u.1.val u.2.2 else 0))

def betti (d : ℕ) := Fintype.card (Mon M d × E) - ((P M d).rank + (Q M d).rank)

private theorem comm {d} (t : Mon M (d+1)) (u : Mon M (d-1)) (a b : E) :
    ∑ w : Mon M d, entry t.val w.val b * entry w.val u.val a =
    ∑ w : Mon M d, entry t.val w.val a * entry w.val u.val b := by
  have two (x y : E) :
      ∑ w : Mon M d, entry t.val w.val y * entry w.val u.val x =
      ∑ F : Set (Option E), ∑ G : Set (Option E),
        if t.val = F ::ₘ G ::ₘ u.val then ray F y * ray G x else 0 := by
    unfold entry
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro F _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro G _
    by_cases h : t.val = F ::ₘ G ::ₘ u.val
    · have hcard := t.property.1
      have hok := t.property.2
      rw [h,Multiset.card_cons] at hcard
      rw [h] at hok
      let v : Mon M d := ⟨G ::ₘ u.val,Nat.succ.inj hcard,
        fun A l => hok.1 A (Multiset.mem_cons_of_mem l),
        fun A l B m => hok.2 A (Multiset.mem_cons_of_mem l) B (Multiset.mem_cons_of_mem m)⟩
      rw [Finset.sum_eq_single v]
      · simp [v,h]
      · intro w _ m
        rw [if_neg (show w.val ≠ G ::ₘ u.val from fun e => m (Subtype.ext e)),mul_zero]
      simp
    rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    by_cases e : w.val = G ::ₘ u.val
    · simp [e,h]
    simp [e]
  rw [two a b,two b a,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.sum_congr rfl
  intro G _
  rw [Multiset.cons_swap,mul_comm]

theorem complex (d : ℕ) : Q M d * P M d = 0 := by
  ext t u
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.zero_apply]
  simp only [P,Q,Matrix.of_apply,mul_sub,Finset.sum_sub_distrib,mul_ite,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact sub_eq_zero.mpr (comm M t u.1 u.2.1 u.2.2)

theorem bzero (hr : 1 < r) : betti M 0 = 0 := by
  let row : Mon M 0 × E → Mon M 1 := fun v =>
    ⟨{{some v.2}},by simp,by
      have h : {some v.2} ≠ (univ : Set (Option E)) := by
        intro e
        have g : none ∈ ({some v.2} : Set (Option E)) := by rw [e]; trivial
        simp at g
      have a : M.flat {some v.2} := ⟨1,M.point _⟩
      simp [OK,a,h]⟩
  let A : Matrix (Mon M 0 × E) (Mon M 1) ℚ :=
    Matrix.of (fun w t => if row w = t then 1 else 0)
  have e : A * Q M 0 = 1 := by
    ext ⟨v,x⟩ ⟨u,y⟩
    rw [Matrix.mul_apply,Matrix.one_apply]
    have hv := Multiset.card_eq_zero.mp v.property.1
    have hu := Multiset.card_eq_zero.mp u.property.1
    have eq : v = u := Subtype.ext (hv.trans hu.symm)
    rw [Finset.sum_eq_single (row (v,x))]
    · change (if row (v,x) = row (v,x) then (1:ℚ) else 0) *
        entry ({some x} ::ₘ 0) u.val y = _
      rw [if_pos rfl,one_mul,hu,entry_cons,eq]
      simp [ray,eq_comm]
    · intro w _ m
      simp [A,Ne.symm m]
    simp
  have h := Matrix.rank_mul_le_right A (Q M 0)
  rw [e,Matrix.rank_one] at h
  exact Nat.sub_eq_zero_of_le (h.trans (Nat.le_add_left _ _))

end
end BinderVecchiRefinedHodgeRoots.Example
