import Conjectures.FouliSylvesterMatroids.Geometry
import Conjectures.FouliSylvesterMatroids.Poly

namespace FouliSylvesterMatroids
noncomputable section
open MvPolynomial

abbrev FlatIndex := ℕ × Set Point

/-- Value of a point monomial in the graded flat basis (ambient coordinates
are tagged by degree). Repetition or dependence gives zero; otherwise the
join of its atoms is their matroid closure. -/
def flatKey (N : Matroid Point) (m : Multiset Point) : Option FlatIndex := by
  classical
  exact if m.Nodup ∧ N.Indep (m.toFinset : Set Point)
    then some (m.card, N.closure m.toFinset) else none

def flatValue (N : Matroid Point) (m : Multiset Point) : FlatIndex →₀ ℚ :=
  match flatKey N m with
  | none => 0
  | some f => Finsupp.single f 1

/-- The map from the polynomial ring to the graded flat basis in §2.4. -/
def flatEvaluation (N : Matroid Point) :
    MvPolynomial Point ℚ →ₗ[ℚ] (FlatIndex →₀ ℚ) := onMon (flatValue N)

theorem key_nil : flatKey M 0 = some (0,M.closure ∅) := by simp [flatKey]

theorem key_one (a : Point) : flatKey M {a} = some (1,{a}) := by
  have hi : M.Indep {a} := by simpa using simple a a
  simp [flatKey, hi, closure_singleton]

theorem key_two (a b : Point) : flatKey M (↑[a,b] : Multiset Point) =
    if a = b then none else some (2,M.closure {a,b}) := by
  by_cases h : a = b <;> simp [flatKey, simple, h]

private theorem good_three (c a b : Point) :
    ((↑[c,a,b] : Multiset Point).Nodup ∧ M.Indep ({c,a,b} : Set Point)) ↔
      outside (through a b) c ≠ 0 := by
  simp only [Multiset.coe_nodup, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, List.nodup_nil, and_true, not_or, not_false_eq_true]
  constructor
  · rintro ⟨⟨⟨hca,hcb⟩,hab⟩,hi⟩ hc
    exact (dep_three hab hca hcb hc).not_indep hi
  · intro hc
    have hab : a ≠ b := by rintro rfl; simp [through,outside] at hc
    exact ⟨⟨⟨fun h => hc (h ▸ line_left a b), fun h => hc (h ▸ line_right a b)⟩, hab⟩,
      indep_three hab hc⟩

theorem key_three (c a b : Point) : flatKey M (↑[c,a,b] : Multiset Point) =
    if outside (through a b) c = 0 then none else some (3, Set.univ) := by
  classical
  have hset : (((↑[c,a,b] : Multiset Point).toFinset : Finset Point) : Set Point) = {c,a,b} := by
    ext; simp
  unfold flatKey
  rw [hset]
  by_cases h : outside (through a b) c = 0
  · rw [if_neg (fun hg => (good_three c a b).mp hg h), if_pos h]
  · have hg := (good_three c a b).mpr h
    have hi : M.Indep (({c,a,b} : Finset Point) : Set Point) := by simpa using hg.2
    have hc : ({c,a,b} : Finset Point).card = 3 := by
      simpa using List.toFinset_card_of_nodup (Multiset.coe_nodup.mp hg.1)
    have he : M.closure {c,a,b} = Set.univ := by simpa using (base_of_three hi hc).closure_eq
    rw [if_pos hg, if_neg h, he]
    rfl

theorem key_long (m : Multiset Point) (hm : 4 ≤ m.card) : flatKey M m = none := by
  classical
  unfold flatKey
  split
  next h =>
    have hc : m.toFinset.card = m.card := Multiset.toFinset_card_of_nodup h.1
    rcases (indep_finset _).1 h.2 with hs | ⟨hs,_⟩ <;> omega
  next => rfl

/-- No multiple of a square has a flat coordinate. -/
theorem key_square (m : Multiset Point) (a : Point) :
    flatKey M (m + (↑[a,a] : Multiset Point)) = none := by
  classical
  have h : ¬ (m + (↑[a,a] : Multiset Point)).Nodup := by
    simp [Multiset.nodup_add]
  simp [flatKey,h]

theorem key_move (m : Multiset Point) {a b x y : Point} (hab : a ≠ b) (hxy : x ≠ y)
    (h : through a b = through x y) :
    flatKey M (m + (↑[a,b] : Multiset Point)) = flatKey M (m + (↑[x,y] : Multiset Point)) := by
  induction m using Quotient.inductionOn with | _ l =>
  match l with
  | [] => simpa [key_two,hab,hxy,closure_pair hab,closure_pair hxy,h]
  | [c] => exact (key_three c a b).trans (h ▸ (key_three c x y).symm)
  | c :: d :: l => rw [key_long _ (by simp), key_long _ (by simp)]

end
end FouliSylvesterMatroids
