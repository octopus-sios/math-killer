import Conjectures.YiboGaoWeylConvexBalance.HeapInterval
import Conjectures.YiboGaoWeylConvexBalance.PathSupport
import Conjectures.YiboGaoWeylConvexBalance.Blockers

/-!
# Full equality classification for type A Coxeter systems in all ranks

Split at any missing label, reindexing right-hand columns. Induct on
the width of the available support. The local argument in Blockers
applies between positions in the original word, even if other labels
are interleaved from different support components.
-/

namespace YiboGaoWeylConvexBalance.Path

open Ideals Strip Walls Finset

theorem path_classification (q : ℕ) {X : Type} [LinearOrder X] [Fintype X]
    {E : Edges X} {L : X → ℕ} (h : LinearHeap E L)
    (bounds : ∀ x, 0 < L x ∧ L x ≤ q) (hs : Sparse E)
    (ne : Nonempty X) : TemplateUnion E := by
  classical
  induction q using Nat.strong_induction_on generalizing X with
  | h q ih =>
    by_cases full : ∀ t, 0 < t → t ≤ q → (col L t).Nonempty
    · exact .rename (h.connected bounds full hs) .two
    simp only [not_forall] at full
    obtain ⟨t,pt,tq,empty⟩ := full
    have miss (x : X) : L x ≠ t := fun e => empty ⟨x,mem_col.mpr e⟩
    let P (x : X) := L x < t
    have side (x : {x // ¬P x}) : t < L x.val :=
      lt_of_le_of_ne (le_of_not_gt x.property) (miss x.val).symm
    have iso := split_edges (E := E) P (by
      intro x y he
      obtain ⟨_,a,b⟩ := (h.deps x y).mp he
      have := miss x
      have := miss y
      unfold P; omega)
    have gap := sparse_split (sparse_of_same iso hs)
    apply glue iso
    · apply ih (t-1) (by omega) (L := fun x => L x.val) _ _ gap.1
      · constructor
        · intro x y; exact h.deps x.val y.val
        intro x y lt eq
        obtain ⟨⟨a,xa,ay,ea⟩,⟨b,xb,by',eb⟩⟩ := h.both x.val y.val lt eq
        have := miss b
        have : L x.val < t := x.property
        exact ⟨⟨⟨a,show L a < t by omega⟩,xa,ay,ea⟩,
          ⟨⟨b,show L b < t by omega⟩,xb,by',eb⟩⟩
      · intro x
        have : L x.val < t := x.property
        exact ⟨(bounds _).1,by omega⟩
    · apply ih (q-t) (by omega) (L := fun x => L x.val - t) _ _ gap.2
      · constructor
        · intro x y
          change E x.val y.val = true ↔ x.val < y.val ∧ _
          rw [h.deps]
          apply and_congr_right; intro _
          have := side x
          have := side y
          omega
        intro x y lt eq
        have := side x
        have := side y
        obtain ⟨⟨a,xa,ay,ea⟩,⟨b,xb,by',eb⟩⟩ :=
          h.both x.val y.val lt (by omega)
        exact ⟨⟨⟨a,show ¬L a < t by omega⟩,xa,ay,show L a-t+1 = L x.val-t by omega⟩,
          ⟨⟨b,show ¬L b < t by omega⟩,xb,by',show L b-t = L x.val-t+1 by omega⟩⟩
      · intro x
        have := side x
        have := bounds x.val
        omega

end YiboGaoWeylConvexBalance.Path

namespace YiboGaoWeylConvexBalance.Cuts

open Path Ideals

variable {W : Type} [Group W] {n : ℕ} (sys : CoxeterSystem (CoxeterMatrix.A n) W)

/-- Taking the dual lets us put the word positions in increasing order. -/
theorem typeA_path {a : List (Fin n)} (ra : sys.IsReduced a)
    (fc : FullyCommutative sys (sys.wordProd a)) :
    LinearHeap (dual (heap (CoxeterMatrix.A n) a)) (fun x => (a.get x).val + 1) := by
  constructor
  · intro x y
    unfold dual heap
    rw [decide_eq_true_eq]
    apply and_congr_right; intro _
    simp only [CoxeterMatrix.A, Matrix.of_apply]
    split_ifs <;> omega
  · intro x y lt eq
    obtain ⟨⟨u,xu,uy,eu⟩,⟨v,xv,vy,ev⟩⟩ := typeA_alternates sys ra fc lt
      (Fin.ext (Nat.add_right_cancel eq))
    exact ⟨⟨u,xu,uy,by omega⟩,⟨v,xv,vy,by omega⟩⟩

/-- All rank, no connected-support hypothesis, and actual lengths in
the presented Coxeter system. The forward proof uses only copies of
the two-point template (and disjoint union, duality and relabelling). -/
theorem typeA_classification {a : List (Fin n)} (ra : sys.IsReduced a)
    (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap (CoxeterMatrix.A n) a) := by
  constructor
  · intro eq
    have he := (interval_oneThird_iff sys ra fc).mp eq
    obtain ⟨x,_⟩ := he.2.2
    exact .reverse (path_classification n (typeA_path sys ra fc)
      (fun i => ⟨Nat.zero_lt_succ _,(a.get i).isLt⟩)
      ((dual_iff _).mpr he).2.1 ⟨x⟩)
  · exact template_interval sys ra fc

end YiboGaoWeylConvexBalance.Cuts
