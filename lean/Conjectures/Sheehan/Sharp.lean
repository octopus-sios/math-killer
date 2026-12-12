import Conjectures.Sheehan.Cycles

/-! # Exact multiplicities on the sharp example -/

namespace Sheehan
open Finset

abbrev Five := Fin 5

def K5 : Edges Five := {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}}

lemma K5_simple : Simple K5 := by
  intro e he
  simp only [K5,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma K5_complete (x y : Five) (h : x ≠ y) : ({x,y} : Finset Five) ∈ K5 := by
  revert x y
  decide +kernel

lemma K5_quartic : Regular K5 4 := by
  unfold Regular
  decide +kernel

lemma K5_width : WidthLE K5 4 := by
  refine ⟨Unit,⊥,fun _ => univ,.of_subsingleton,?_,?_,?_,?_⟩
  · simp [Five]
  · simp
  · exact fun _ _ => ⟨(),subset_univ _⟩
  · rintro x P ⟨⟩ ⟨⟩ _ _ h n
    exact (n h).elim

/-- Two disconnected components of a 2-factor would require at least six vertices. -/
private lemma K5_tour {H : Edges Five} (h : H ⊆ K5) : Tour H ↔ Regular H 2 := by
  refine ⟨And.left,fun d => ⟨d,?_⟩⟩
  intro f hf x y
  by_contra n
  let S := univ.filter (fun z => f z = f x)
  let T := univ.filter (fun z => f z ≠ f x)
  have simple : Simple H := fun e he => K5_simple e (h he)
  have hS : deg H x < S.card := by
    refine deg_le simple (by simp [S]) ?_
    intro e he xe z ze
    exact mem_filter.mpr ⟨mem_univ _,hf e he z ze x xe⟩
  have hT : deg H y < T.card := by
    refine deg_le simple (by simp [T,Ne.symm n]) ?_
    intro e he ye z ze
    exact mem_filter.mpr ⟨mem_univ _,by rw [hf e he z ze y ye]; exact Ne.symm n⟩
  have s : S.card + T.card = 5 := (card_filter_add_card_filter_not _).trans (by simp [Five])
  rw [d x] at hS
  rw [d y] at hT
  omega

private def two (H : Edges Five) : Bool :=
  (deg H 0 == 2) && (deg H 1 == 2) && (deg H 2 == 2) && (deg H 3 == 2) && (deg H 4 == 2)

private lemma two_spec (H : Edges Five) : two H ↔ Regular H 2 := by
  simp only [two,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ x
    fin_cases x <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
  · exact fun h => ⟨⟨⟨⟨h _,h _⟩,h _⟩,h _⟩,h _⟩

private def factors := K5.powerset.filter (fun H => two H)

private lemma factors_eq : cycles K5 = factors := by
  ext H
  simp only [mem_cycles,factors,mem_filter,mem_powerset,two_spec]
  exact and_congr_right K5_tour

set_option maxHeartbeats 1500000 in
private lemma count : factors.card = 12 ∧ ∀ e ∈ K5, (factors.filter (e ∈ ·)).card = 6 := by
  decide +kernel

theorem sharp : (cycles K5).card = 12 ∧ ∀ e ∈ K5,
    (uses K5 e).card = 6 ∧ (avoids K5 e).card = 6 := by
  have t : (cycles K5).card = 12 := by rw [factors_eq]; exact count.1
  refine ⟨t,?_⟩
  intro e he
  have sum : (uses K5 e).card + (avoids K5 e).card = (cycles K5).card :=
    card_filter_add_card_filter_not _
  have u : (uses K5 e).card = 6 := by rw [uses,factors_eq]; exact count.2 e he
  exact ⟨u,by omega⟩

end Sheehan
