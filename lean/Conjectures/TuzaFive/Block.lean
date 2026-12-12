import Conjectures.TuzaFive.Stability

/-! ## An independent block with many medium links -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

variable {U W M L : Finset V} {B : Ed V}

theorem links_sum (G : Ed V) (dj : Disjoint U W) :
    #(Links G U W) = ∑ i ∈ U, #(A G W i) := by
  unfold Links
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ fun _ _ e => Sym2.congr_right.mp e
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro e a b
  obtain ⟨x,hx,rfl⟩ := mem_image.mp a
  obtain ⟨y,hy,k⟩ := mem_image.mp b
  rcases Sym2.eq_iff.mp k with u|u
  · exact ne u.1.symm
  exact disjoint_left.mp dj hj (u.1.symm ▸ (mem_A.mp hx).2)

theorem links_swap (G : Ed V) (U W : Finset V) : Links G U W ⊆ Links G W U := by
  intro e k
  obtain ⟨i,hi,t⟩ := mem_biUnion.mp k
  obtain ⟨j,hj,rfl⟩ := mem_image.mp t
  obtain ⟨ij,jw⟩ := mem_A.mp hj
  exact rev (inLinks (rev ij) jw hi)

theorem links_many (s : Simple G) (U : Finset V) {r : ℕ} (h : ∀ i ∈ U, r ≤ q G i) :
    #U * r ≤ 2 * #(inside G U) + #(Links G (univ \ U) U) := by
  have dj : Disjoint U (univ \ U) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have k (i) (p : i ∈ U) : r ≤ q (inside G U) i + #(A G (univ \ U) i) := by
    have eq : nb (inside G U) i = nb G i ∩ U := by ext; simp [p]
    have eq' : A G (univ \ U) i = nb G i \ U := by ext; simp
    rw [q,eq,eq',card_inter_add_card_sdiff]
    exact h i p
  have a := sum_le_sum k
  rw [sum_const,smul_eq_mul,sum_add_distrib,← links_sum G dj] at a
  apply a.trans
  apply Nat.add_le_add _ (card_le_card (links_swap _ _ _))
  apply le_trans _ (total_deg (s.mono (inside_sub G U))).le
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem few_edges (G : Ed V) (U : Finset V) (r : ℕ) (h : ∀ i ∉ U, q G i ≤ r) :
    #G ≤ #(inside G U) + Fintype.card V * r := by
  have ss : G ⊆ inside G U ∪ (univ \ U).biUnion (hub G) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      by_cases i : a ∈ U
      · by_cases j : b ∈ U
        · exact mem_union_left _ (mem_inside.mpr ⟨he,i,j⟩)
        exact mem_union_right _ (mem_biUnion.mpr ⟨b,by simp [j],hub_iff.mpr ⟨he,.inr rfl⟩⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,by simp [i],hub_iff.mpr ⟨he,.inl rfl⟩⟩)
  apply (card_le_card ss).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_left ((card_biUnion_le_card_mul _ _ r
    (fun i a => by rw [hub_card];exact h i (mem_sdiff.mp a).2)).trans
    (Nat.mul_le_mul_right _ (card_le_univ _))) _

theorem block (G : Ed V) (U : Finset V) (z : ℕ)
    (n : Fintype.card V ≤ 200000000000000*z)
    (many : 5000000000000000*z^2 ≤ #(Links G (univ \ U) U)) (pos : 0 < z) :
    ∃ B, Disjoint U B ∧ #B = z ∧ 4*z^2 ≤ #(Links G B U) := by
  let D := (univ \ U).filter (fun i => 4*z ≤ #(A G U i))
  have sub : D ⊆ univ \ U := filter_subset _ _
  have t : z ≤ #D := by
    by_contra! h
    let R := (univ \ U) \ D
    have a : Links G (univ \ U) U ⊆ Links G D U ∪ Links G R U := by
      intro e he
      obtain ⟨i,hi,k⟩ := mem_biUnion.mp he
      by_cases p : i ∈ D
      · exact mem_union_left _ (mem_biUnion.mpr ⟨_,p,k⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hi,p⟩,k⟩)
    have one : #(Links G D U) ≤ z * Fintype.card V :=
      (links_size (fun _ _ => card_le_univ _)).trans (Nat.mul_le_mul_right _ h.le)
    have two : #(Links G R U) ≤ Fintype.card V * (4*z) := by
      refine (links_size (k := 4*z) ?_).trans (Nat.mul_le_mul_right _ (card_le_univ _))
      intro i k
      obtain ⟨i',miss⟩ := mem_sdiff.mp k
      exact le_of_not_ge (fun p => miss (mem_filter.mpr ⟨i',p⟩))
    have := (card_le_card a).trans ((card_union_le _ _).trans (Nat.add_le_add one two))
    nlinarith [Nat.mul_le_mul_left z n]
  obtain ⟨B,hb,c⟩ := le_card_iff_exists_subset_card.mp t
  have dj : Disjoint U B := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (sub (hb b))).2 a
  refine ⟨B,dj,c,?_⟩
  have m : ∑ _ ∈ B, 4*z ≤ ∑ i ∈ B, #(A G U i) :=
    sum_le_sum (fun i p => (mem_filter.mp (hb p)).2)
  rw [sum_const,smul_eq_mul,c,← links_sum G dj.symm] at m
  exact le_trans (by nlinarith) m

theorem large_saving (s : Simple G) (L : Ed V) {z : ℕ} (pos : 0 < z)
    (n : Fintype.card V ≤ 200000000000000*z) (many : 100000000000000000000000*z^2 ≤ #G)
    (single : ∀ U, #(inside G U) ≤ 2* #(inside L U) + z^2)
    (pair : ∀ U B, Disjoint U B → #(Links G B U) ≤ #(inside L U) + (#B)^2 + z^2)
    (thin : ∀ x U, U ⊆ nb L x → #(inside L U) ≤ z^2) : False := by
  let r := 100000000*z
  let U := univ.filter (fun i => r ≤ q G i)
  have f := few_edges G U r (by
    intro i k
    exact le_of_not_ge (fun p => k (mem_filter.mpr ⟨mem_univ _,p⟩)))
  have high : ∃ x, r ≤ q (inside L U) x := by
    by_contra! no
    have k := few_edges (inside L U) ∅ r (fun i _ => (no i).le)
    have eq : inside (inside L U) ∅ = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b => simp
    rw [eq,card_empty] at k
    have t := single U
    unfold r at *
    nlinarith [Nat.mul_le_mul_left z n]
  obtain ⟨x,hx⟩ := high
  let W := nb (inside L U) x
  have w : W ⊆ U := fun _ h => (mem_inside.mp (mem_nb.mp h)).2.2
  have l := thin x W (fun _ h => mem_nb.mpr (mem_inside.mp (mem_nb.mp h)).1)
  have a := links_many s W (r := r) (fun i hi => (mem_filter.mp (w hi)).2)
  have size : r*r ≤ #W*r := Nat.mul_le_mul_right r hx
  have big : 5000000000000000*z^2 ≤ #(Links G (univ \ W) W) := by
    unfold r at size a
    nlinarith [single W]
  obtain ⟨B,dj,sz,le⟩ := block G W z n big pos
  have := pair W B dj
  rw [sz] at this
  nlinarith

end Smooth
end TuzaFive
end
