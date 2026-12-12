import Conjectures.YiboGaoWeylConvexBalance.Budget
import Conjectures.YiboGaoWeylConvexBalance.Forest

namespace YiboGaoWeylConvexBalance.Diagram

/-! Depth orientation on any embedded finite subdiagram. -/

open Finset Forest

variable {B : Type} {M : CoxeterMatrix B} {n : ℕ} {N : CoxeterMatrix (Fin n)}

lemma embedding_inj {e : Fin n → B} (m : ∀ i j, M (e i) (e j) = N i j) :
    Function.Injective e := by
  intro i j h
  by_contra no
  apply N.off_diagonal i j no
  rw [← m,h,M.diagonal]

lemma rooted (q : Budget M) (e : Fin n → B) (m : ∀ i j, M (e i) (e j) = N i j) :
    ∃ d, Rooted N d := by
  classical
  let w (i : Fin n) := q.x (e i)
  let A (i : Fin n) := univ.filter (fun j => w i < w j ∨ w i = w j ∧ j < i)
  let d (i : Fin n) := (A i).card
  have cmp (i j : Fin n) (h : w j < w i ∨ w j = w i ∧ i < j) : d i < d j := by
    apply card_lt_card
    constructor
    · intro k hk
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases (mem_filter.mp hk).2 with g|⟨g,l⟩ <;> rcases h with p|⟨p,t⟩
      · exact .inl (p.trans g)
      · exact .inl (p.trans_lt g)
      · exact .inl (p.trans_eq g)
      · exact .inr ⟨p.trans g,l.trans t⟩
    · intro sub
      have u : i ∈ A j := mem_filter.mpr ⟨mem_univ _,h⟩
      have := sub u
      simp [A] at this
  have down (i j : Fin n) (h : N i j ≠ 2) (l : d j < d i) :
      q.x (e i) ≤ q.fee (e i) (e j) := by
    have le : w i ≤ w j := le_of_not_gt fun g => l.not_ge (cmp i j (.inl g)).le
    exact le.trans (q.base ⟨(embedding_inj m).ne (fun eq => l.ne (congrArg d eq.symm)),
      by rwa [m]⟩)
  refine ⟨d,fun i j _ eq => ?_,fun i j k h g l t =>
    embedding_inj m (q.parent (down i j h l) (down i k g t))⟩
  rcases lt_trichotomy (w i) (w j) with l|u|l
  · exact False.elim ((cmp j i (.inl l)).ne eq.symm)
  · rcases lt_trichotomy i j with v|v|v
    · exact False.elim ((cmp i j (.inr ⟨u.symm,v⟩)).ne eq)
    · exact v
    · exact False.elim ((cmp j i (.inr ⟨u,v⟩)).ne eq.symm)
  · exact False.elim ((cmp i j (.inl l)).ne eq)

end YiboGaoWeylConvexBalance.Diagram
