import Conjectures.YiboGaoWeylConvexBalance.Boundary
import Conjectures.YiboGaoWeylConvexBalance.HeapInterval

/-! # A one-third cut for a heap on a rooted forest

Root each tree of the dependence diagram, ignoring the diagonal.
If no cut is in the closed middle third, mark the maximal common
points and the minimal rare points. From a marked point there is an
opposite-colour neighbour going away from the root. Walking from there
until we meet a mark of the other colour cannot take us back through
the original label. This contradicts maximal depth of a mark.
-/

namespace YiboGaoWeylConvexBalance.Forest

open Cuts Ideals Path Strip Finset

variable {B X : Type} {M : CoxeterMatrix B} {d : B → ℕ} {L : X → B} {E : Edges X}

/-- Adjacent labels have different heights. A vertex has at most one
neighbour of smaller height. Heights need not be consecutive. -/
def Rooted (M : CoxeterMatrix B) (d : B → ℕ) :=
  (∀ i j, M i j ≠ 2 → d i = d j → i = j) ∧
  ∀ i j k, M i j ≠ 2 → M i k ≠ 2 → d j < d i → d k < d i → j = k

def Down (M : CoxeterMatrix B) (d : B → ℕ) (i j : B) :=
  M i j ≠ 2 ∧ d i < d j

abbrev Deeper (M : CoxeterMatrix B) (d : B → ℕ) :=
  Relation.TransGen (Down M d)

lemma farther {i j : B} (h : Deeper M d i j) : d i < d j := by
  induction h with
  | single e => exact e.2
  | tail _ e ih => exact ih.trans e.2

lemma stay (tree : Rooted M d) {i j k : B} (p : Deeper M d i j)
    (e : M j k ≠ 2) (ne : k ≠ i) : Deeper M d i k := by
  rcases lt_trichotomy (d j) (d k) with l|eq|g
  · exact p.tail ⟨e,l⟩
  · rwa [← tree.1 j k e eq]
  cases p with
  | single h =>
    exact False.elim (ne (tree.2 j k i e (by rw [M.symmetric j i]; exact h.1) g h.2))
  | tail path h =>
    rwa [tree.2 j k _ e (by rw [M.symmetric j _]; exact h.1) g h.2]

/-- Word order, or its reverse. -/
structure Layout (M : CoxeterMatrix B) (L : X → B) (E : Edges X) where
  t : X → ℤ
  inj : Function.Injective t
  edge : ∀ i j, E i j = true ↔ t i < t j ∧ M (L i) (L j) ≠ 2

namespace Layout

variable (a : Layout M L E)

def rev : Layout M L (dual E) where
  t i := -a.t i
  inj := fun _ _ e => a.inj (neg_inj.mp e)
  edge i j := by
    change E j i = true ↔ _
    rw [a.edge,neg_lt_neg_iff,M.symmetric (L i) (L j)]

variable [Fintype X] (tree : Rooted M d)
include a tree

private lemma branch {x : X} (m : Mark E x) :
    ∃ y, Near E x y ∧ Deeper M d (L x) (L y) ∧ Rare E y := by
  obtain ⟨y,z,hy,hz,ne⟩ := m.branches a.t (fun i j e => ((a.edge i j).mp e).1)
  have ey := ((a.edge _ _).mp hy.1).2
  have ez := ((a.edge _ _).mp hz.1).2
  by_cases dy : d (L x) < d (L y)
  · exact ⟨y,hy,.single ⟨ey,dy⟩,m.2 y hy.1⟩
  by_cases dz : d (L x) < d (L z)
  · exact ⟨z,hz,.single ⟨ez,dz⟩,m.2 z hz.1⟩
  have yz : M (L y) (L z) ≠ 2 := by
    rcases (le_of_not_gt dy).eq_or_lt with eq|lt
    · rw [← tree.1 _ _ ey eq.symm]; exact ez
    rcases (le_of_not_gt dz).eq_or_lt with eq|gt
    · rw [← tree.1 _ _ ez eq.symm,M.symmetric]; exact ey
    rw [tree.2 _ _ _ ey ez lt gt]
    simp
  rcases lt_trichotomy (a.t y) (a.t z) with lt|eq|gt
  · exact False.elim (hz.2 y hy.1 ((a.edge _ _).mpr ⟨lt,yz⟩))
  · exact False.elim (ne (a.inj eq))
  · exact False.elim (hy.2 z hz.1 ((a.edge _ _).mpr ⟨gt,by rw [M.symmetric]; exact yz⟩))

lemma next_mark (strict : Strict E) {x : X} (m : Mark E x) :
    ∃ z, Mark (dual E) z ∧ d (L x) < d (L z) := by
  classical
  obtain ⟨y,near,deep,ry⟩ := a.branch tree m
  let A := univ.filter fun z => a.t z ≤ a.t y ∧ Deeper M d (L x) (L z) ∧ Rare E z
  have ne : A.Nonempty := ⟨y,mem_filter.mpr ⟨mem_univ _,le_rfl,deep,ry⟩⟩
  obtain ⟨z,hz,first⟩ := exists_min_image A a.t ne
  obtain ⟨zy,dz,rz⟩ := (mem_filter.mp hz).2
  refine ⟨z,⟨(common_dual _ _).mpr rz,?_⟩,farther dz⟩
  intro u e
  rw [rare_dual]
  rcases strict u with ru|cu
  · obtain ⟨uz,edge⟩ := (a.edge u z).mp e
    have uy := uz.trans_le zy
    have diff : L u ≠ L x := by
      intro eq
      have ux : M (L u) (L x) ≠ 2 := by simp [eq]
      rcases lt_trichotomy (a.t u) (a.t x) with lt|same|gt
      · have le := monotone ((a.edge _ _).mpr ⟨lt,ux⟩)
        have := m.1
        unfold Rare Common at *
        omega
      · have hi := m.1
        rw [a.inj same] at ru
        unfold Rare Common at *
        omega
      · have xy := ((a.edge x y).mp near.1).2
        exact near.2 u ((a.edge _ _).mpr ⟨gt,by simp [eq]⟩)
          ((a.edge _ _).mpr ⟨uy,by rwa [eq]⟩)
    have du := stay tree dz (show M (L z) (L u) ≠ 2 by rw [M.symmetric]; exact edge) diff
    exact False.elim (uz.not_ge (first u (mem_filter.mpr ⟨mem_univ _,uy.le,du,ru⟩)))
  · exact cu

omit tree in
private lemma mark (strict : Strict E) (ex : ∃ x, Common E x) : ∃ x, Mark E x := by
  classical
  obtain ⟨u,hu⟩ := ex
  let A := univ.filter (Common E)
  obtain ⟨x,hx,last⟩ := exists_max_image A a.t ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  refine ⟨x,(mem_filter.mp hx).2,fun y e => (strict y).resolve_right (fun hy => ?_)⟩
  exact ((a.edge _ _).mp e).1.not_ge (last y (mem_filter.mpr ⟨mem_univ _,hy⟩))

theorem middle [Nonempty X] : ¬ Strict E := by
  classical
  intro strict
  have rev := strict.reverse
  let A := univ.filter fun x => Mark E x ∨ Mark (dual E) x
  have ne : A.Nonempty := by
    by_cases ex : ∃ x, Common E x
    · obtain ⟨x,h⟩ := a.mark strict ex
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,.inl h⟩⟩
    obtain ⟨u⟩ := ‹Nonempty X›
    obtain ⟨x,h⟩ := a.rev.mark rev ⟨u,(common_dual _ _).mpr
      ((strict u).resolve_right fun h => ex ⟨u,h⟩)⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,.inr h⟩⟩
  obtain ⟨x,hx,last⟩ := exists_max_image A (fun x => d (L x)) ne
  rcases (mem_filter.mp hx).2 with m|m
  · obtain ⟨z,h,lt⟩ := a.next_mark tree strict m
    exact lt.not_ge (last z (mem_filter.mpr ⟨mem_univ _,.inr h⟩))
  · obtain ⟨z,h,lt⟩ := a.rev.next_mark tree rev m
    exact lt.not_ge (last z (mem_filter.mpr ⟨mem_univ _,.inl h⟩))

end Layout

theorem third (tree : Rooted M d) (a : List B) [Nonempty (Fin a.length)]
    (hs : Sparse (heap M a)) : OneThird (heap M a) := by
  let f : Layout M a.get (heap M a) :=
    { t := fun i => -(i.val : ℤ)
      inj := fun i j e => Fin.ext (Int.ofNat_inj.mp (neg_inj.mp e))
      edge := by
        intro i j
        simp only [heap,decide_eq_true_eq,neg_lt_neg_iff,Int.ofNat_lt,Fin.lt_def]
        rw [M.symmetric (a.get i) (a.get j)] }
  refine ⟨total_pos _,hs,?_⟩
  by_contra no
  apply f.middle tree
  intro x
  have lt := lt_of_le_of_ne (hs x) (fun e => no ⟨x,e⟩)
  have := partition (heap M a) x
  unfold score at lt
  unfold Rare Common
  omega

end YiboGaoWeylConvexBalance.Forest
