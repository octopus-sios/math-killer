import Conjectures.FouliSylvesterMatroids.Base
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat

namespace FouliSylvesterMatroids

theorem through_comm : ∀ a b : Point, through a b = through b a := by decide +kernel

theorem line_left : ∀ a b : Point, outside (through a b) a = 0 := by decide +kernel

theorem line_right (a b : Point) : outside (through a b) b = 0 := by
  rw [through_comm]; exact line_left b a

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem pivot : ∀ a b c : Point, a ≠ b → a ≠ c →
    outside (through a b) c = 0 → through a c = through a b := by decide +kernel

private theorem line_unique {x y a b : Point} (hxy : x ≠ y) (hab : a ≠ b)
    (ha : outside (through x y) a = 0) (hb : outside (through x y) b = 0) :
    through a b = through x y := by
  by_cases hxa : x = a
  · subst a; exact pivot x y b hxy hab hb
  have h := pivot x y a hxy hxa ha
  rw [through_comm x a] at h
  exact (pivot a x b (Ne.symm hxa) hab (h ▸ hb)).trans h

/-- Sets of at most two points, and triples not contained in a line. -/
def Independent (s : Finset Point) : Prop :=
  s.card ≤ 2 ∨ s.card = 3 ∧ ∀ x y : Point, x ≠ y → ∃ a ∈ s, outside (through x y) a ≠ 0

private theorem triple_independent {a b c : Point} (hab : a ≠ b)
    (hc : outside (through a b) c ≠ 0) : Independent {c,a,b} := by
  have hca : c ≠ a := fun h => hc (h ▸ line_left a b)
  have hcb : c ≠ b := fun h => hc (h ▸ line_right a b)
  right
  refine ⟨by simp [hca, hcb, hab], ?_⟩
  intro x y hxy
  by_cases ha : outside (through x y) a = 0
  · by_cases hb : outside (through x y) b = 0
    · exact ⟨c, by simp, line_unique hxy hab ha hb ▸ hc⟩
    · exact ⟨b, by simp, hb⟩
  · exact ⟨a, by simp, ha⟩

private theorem triple_dependent {a b c : Point} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hc : outside (through a b) c = 0) : ¬ Independent {c,a,b} := by
  rintro (h | ⟨_, h⟩)
  · simp [hca, hcb, hab] at h
  · obtain ⟨x,hx,hnz⟩ := h a b hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hnz hc
    · exact hnz (line_left _ _)
    · exact hnz (line_right _ _)

private theorem independent_subset {s t} (ht : Independent t) (hst : s ⊆ t) : Independent s := by
  by_cases h : s = t
  · simpa [h]
  have hc := Finset.card_lt_card (lt_of_le_of_ne hst h)
  rcases ht with h' | ⟨h',_⟩ <;> exact Or.inl (by omega)

private theorem augment {s t} (_hs : Independent s) (ht : Independent t)
    (hlt : s.card < t.card) : ∃ c ∈ t, c ∉ s ∧ Independent (insert c s) := by
  by_cases hs : s.card ≤ 1
  · obtain ⟨c,hct,hcs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨c,hct,hcs,Or.inl (by rw [Finset.card_insert_of_notMem hcs]; omega)⟩
  rcases ht with ht | ⟨ht,ho⟩
  · omega
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
  obtain ⟨c,hct,hc⟩ := ho a b hab
  refine ⟨c,hct,?_,triple_independent hab hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl)
  · exact hc (line_left _ _)
  · exact hc (line_right _ _)

/-- The rank-three matroid of the affine secants and the direction line. -/
noncomputable def M : Matroid Point :=
  (IndepMatroid.ofFinset Set.univ Independent (Or.inl (by decide))
    (fun {_ _} h hs => independent_subset h hs) (fun {_ _} h h' hl => augment h h' hl)
    (fun {_} _ => Set.subset_univ _)).matroid

@[simp] theorem ground : M.E = Set.univ := rfl

theorem indep_finset (s : Finset Point) : M.Indep s ↔ Independent s := by
  change (∀ t : Finset Point, (t : Set Point) ⊆ s → Independent t) ↔ _
  exact ⟨fun h => h s (Set.Subset.rfl), fun hs _ h => independent_subset hs (Finset.coe_subset.mp h)⟩

/-- Pair independence includes singleton independence (take equal indices). -/
theorem simple (a b : Point) : M.Indep {a,b} := by
  have hi : Independent {a,b} := Or.inl (by by_cases h : a = b <;> simp [h])
  simpa using (indep_finset _).2 hi

theorem indep_three {a b c : Point} (hab : a ≠ b)
    (hc : outside (through a b) c ≠ 0) : M.Indep {c,a,b} := by
  simpa using (indep_finset _).2 (triple_independent hab hc)

theorem dep_three {a b c : Point} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hc : outside (through a b) c = 0) : M.Dep {c,a,b} := by
  rw [Matroid.dep_iff]
  exact ⟨fun h => triple_dependent hab hca hcb hc ((indep_finset {c,a,b}).1 (by simpa using h)), by simp⟩

/-- This identifies the computed row, as a point set, with the actual join of the two atoms. -/
theorem closure_pair {a b : Point} (hab : a ≠ b) :
    M.closure {a,b} = {c | outside (through a b) c = 0} := by
  ext c
  change c ∈ M.closure {a,b} ↔ outside _ c = 0
  rw [(simple a b).mem_closure_iff]
  by_cases hca : c = a
  · subst c; simp [line_left]
  by_cases hcb : c = b
  · subst c; simp [line_right]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hca, hcb, or_self, or_false]
  exact ⟨fun h => by by_contra hc; exact h.not_indep (indep_three hab hc),
    dep_three hab hca hcb⟩

private theorem third : ∀ a b : Point, a ≠ b →
    ∃ c : Point, c ≠ a ∧ c ≠ b ∧ outside (through a b) c = 0 := by decide +kernel

theorem sylvester (a b : Point) (hab : a ≠ b) :
    ∃ c : Point, c ≠ a ∧ c ≠ b ∧ M.IsCircuit {c,a,b} := by
  obtain ⟨c,hca,hcb,hc⟩ := third a b hab
  refine ⟨c,hca,hcb, Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
    ⟨dep_three hab hca hcb hc, ?_⟩⟩
  intro e he
  rcases he with rfl | rfl | he
  · exact (simple a b).subset (by grind)
  · exact (simple c b).subset (by grind)
  · obtain rfl : e = b := he
    exact (simple c a).subset (by grind)

theorem base_of_three {s : Finset Point} (hs : M.Indep s) (hc : s.card = 3) :
    M.IsBase s := by
  apply hs.isBase_of_forall_insert
  intro e he hi
  have hnot : e ∉ s := he.2
  have hind : Independent (insert e s) := (indep_finset _).1 (by simpa using hi)
  rcases hind with h | ⟨h,_⟩ <;> simp [Finset.card_insert_of_notMem hnot, hc] at h

theorem rank_three : M.eRank = 3 := by
  let s : Finset Point := {0,8,9}
  have hc : s.card = 3 := by decide +kernel
  have hi : Independent s := triple_independent (a := 8) (b := 9) (c := 0)
    (by decide) (by decide)
  rw [← (base_of_three ((indep_finset s).2 hi) hc).encard_eq_eRank]
  simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hc

theorem closure_singleton (a : Point) : M.closure {a} = {a} := by
  ext x
  have hs := simple a a
  simp only [Set.pair_eq_singleton] at hs
  rw [hs.mem_closure_iff']
  simp [simple]

theorem pair_eq_of_closure_eq {a b x y : Point} (hab : a ≠ b) (hxy : x ≠ y)
    (h : M.closure {a,b} = M.closure {x,y}) : through a b = through x y := by
  rw [closure_pair hab, closure_pair hxy] at h
  apply line_unique hxy hab
  · exact Set.ext_iff.mp h a |>.mp (line_left a b)
  · exact Set.ext_iff.mp h b |>.mp (line_right a b)

end FouliSylvesterMatroids
