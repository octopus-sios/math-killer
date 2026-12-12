import Conjectures.TuzaFive.Stability

/-! ## Bipartizing flat graphs with small packing number -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem balance_arith {n c e a b d t : ℕ} (size : a + b = n)
    (large : 100*(c+1) ≤ n) (low : n^2 ≤ 4*e + 4*(c+1)*n)
    (upper : e + t ≤ b*a) (eq : d+e = a*b+t) :
    n ≤ 4*a ∧ n ≤ 4*b ∧ d ≤ 2*(c+1)*n := by
  have sq : 4*(a*b) ≤ n^2 := by rw [← size]; nlinarith [sq_nonneg ((a : ℤ)-b)]
  have lt := Nat.mul_le_mul_right n large
  have first : n ≤ 4*a := by
    by_contra! h
    have := Nat.mul_le_mul_right n h.le
    rw [← size] at lt this low
    nlinarith
  have second : n ≤ 4*b := by
    by_contra! h
    have := Nat.mul_le_mul_right n h.le
    rw [← size] at lt this low
    nlinarith
  exact ⟨first,second,by nlinarith⟩

theorem residual_free (G : Ed V) (s : Simple G) :
    ∃ D ⊆ G, #D + 3*pk G = #G ∧ ∀ x, Indep D (nb D x) := by
  obtain ⟨P,hP⟩ := exists_maximumPacking (trianglesOn G)
  have ss : support P ⊆ G := by
    intro e he
    obtain ⟨T,ht,t⟩ := mem_support.mp he
    exact (mem_trianglesOn.mp (hP.1.1 ht)).2 t
  refine ⟨G \ support P,sdiff_subset,?_,?_⟩
  · have := hP.1.card_support_uniform (fun T hT => trianglesOn_card (hP.1.1 hT))
    have := (show #P = pk G from hP.card_eq)
    have := card_sdiff_add_card_eq_card ss
    omega
  intro x a ha b hb ab
  have xa := mem_nb.mp ha
  have xb := mem_nb.mp hb
  have ne {i j} (h : s(i,j) ∈ G \ support P) : i ≠ j := by
    exact s.ne (mem_sdiff.mp h).1
  have sub : triangleEdges x a b ⊆ G \ support P := by simp [triangleEdges,insert_subset_iff,xa,xb,ab]
  obtain ⟨e,he,h⟩ := packed_hits hP (mem_trianglesOn.mpr
    ⟨isTriangle_triangleEdges (ne xa) (ne xb) (ne ab),sub.trans sdiff_subset⟩)
  exact (mem_sdiff.mp (sub he)).2 h

theorem Flat.coarse (p : Flat G) (s : Simple G) (c : ℕ) (large : 100*(c+1) ≤ Fintype.card V)
    (low : (Fintype.card V)^2 ≤ 4*#G + 4*c*Fintype.card V)
    (small : 100 * pk G ≤ Fintype.card V) :
    ∃ S : Finset V, #S ≤ 64*(c+1) ∧ Two (J G (univ \ S)) := by
  let n := Fintype.card V
  have np : 100 ≤ n := by unfold n;omega
  obtain ⟨D,sub,sz,t⟩ := residual_free G s
  obtain ⟨v,hv,m⟩ := exists_max_image (univ : Finset V) (q D) (card_pos.mp (by rw [card_univ];omega))
  let X := nb D v
  let Y := univ \ X
  let M := cross X Y \ D
  have up : #D + #(inside D Y) ≤ #Y * #X := stability_count (s.mono sub) v (t v) (fun y => m y (mem_univ _))
  have eq : #M + #D = #X * #Y + #(inside D Y) := missing_count D X (t v)
  have size : #X + #Y = n := by
    have := card_sdiff_add_card_eq_card (subset_univ X)
    rw [card_univ] at this
    unfold Y n; omega
  have den : n^2 ≤ 4*#D + 4*(c+1)*n := by unfold n; nlinarith
  obtain ⟨lx,ly,missing⟩ := balance_arith size large den up eq
  have dj : Disjoint X Y := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have simpleM : Simple M := by
    intro i hi
    have h := mem_cross.mp (mem_sdiff.mp hi).1
    exact h.elim (fun p => disjoint_left.mp dj p.1 p.2) (fun p => disjoint_right.mp dj p.1 p.2)
  let S := univ.filter (fun x => n < 16*q M x)
  have cs : #S ≤ 64*(c+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    have h : ∑ _ ∈ S, n ≤ ∑ x ∈ S, 16*q M x :=
      sum_le_sum (fun x a => (mem_filter.mp a).2.le)
    rw [sum_const,smul_eq_mul,← mul_sum] at h
    have k : ∑ x ∈ S, q M x ≤ ∑ x, q M x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [total_deg simpleM] at k
    nlinarith
  have no (Z : Finset V) (l : n ≤ 4*#Z) (i j : V)
      (a : i ∉ S) (b : j ∉ S) (e : s(i,j) ∈ G)
      (hi : ∀ z ∈ Z, s(i,z) ∈ cross X Y) (hj : ∀ z ∈ Z, s(j,z) ∈ cross X Y) : False := by
    have u : 16*q M i ≤ n := le_of_not_gt fun h => a (mem_filter.mpr ⟨mem_univ _,h⟩)
    have w : 16*q M j ≤ n := le_of_not_gt fun h => b (mem_filter.mpr ⟨mem_univ _,h⟩)
    have ss : Z ⊆ nb M i ∪ nb M j ∪ (nb G i ∩ nb G j) := by
      intro z hz
      by_cases iz : s(i,z) ∈ D
      · by_cases jz : s(j,z) ∈ D
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_nb.mpr (sub iz),mem_nb.mpr (sub jz)⟩)
        exact mem_union_left _ (mem_union_right _ (mem_nb.mpr (mem_sdiff.mpr ⟨hj _ hz,jz⟩)))
      exact mem_union_left _ (mem_union_left _ (mem_nb.mpr (mem_sdiff.mpr ⟨hi _ hz,iz⟩)))
    have n' : #Z ≤ q M i + q M j + (6*pk G+2) :=
      (card_le_card ss).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (common_limit p s e)))
    change 100 * pk G ≤ n at small
    omega
  refine ⟨S,cs,fun x => decide (x ∈ X),?_⟩
  intro i j ij
  obtain ⟨e,a,b⟩ := mem_J.mp ij
  intro same
  have h : i ∈ X ↔ j ∈ X := by simpa using same
  by_cases k : i ∈ X
  · exact no Y ly _ _ (mem_sdiff.mp a).2 (mem_sdiff.mp b).2 e
      (fun z hz => mem_cross.mpr (.inl ⟨k,hz⟩))
      (fun z hz => mem_cross.mpr (.inl ⟨h.mp k,hz⟩))
  exact no X lx _ _ (mem_sdiff.mp a).2 (mem_sdiff.mp b).2 e
    (fun z hz => mem_cross.mpr (.inr ⟨by simp [Y,k],hz⟩))
    (fun z hz => mem_cross.mpr (.inr ⟨by simp [Y,not_iff_not.mpr h |>.mp k],hz⟩))

end
end TuzaFive
