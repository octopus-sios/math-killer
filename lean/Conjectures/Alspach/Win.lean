import Conjectures.Alspach.Law

/-! A single score that tracks both hits already made on a test
rectangle and chances still left to hit it. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach


variable {X : Type*} {A : Finset X} {H S : Finset (Finset X)} {L M : ℝ}
    {P : Law (Finset X)}

structure Lottery (A : Finset X) (H : Finset (Finset X)) (L M : ℝ)
    (P : Law (Finset X)) : Prop where
  live : Live A H L
  small : (#A:ℝ) ≤ M
  pm : 0 < M
  pl : 0 < L
  plays : P.dom ⊆ Alspach.plays A H
  formula : ∀ f : Finset X → ℝ, f ∅ = 0 →
    P.avg f * (M*L) =
      (∑ x ∈ A, (L - (deg H x : ℝ)) * f {x}) + ∑ E ∈ H, f E

lemma Live.lottery (h : Live A H L) (mm : (#A : ℝ) ≤ M) (m : 0 < M) (l : 0 < L) :
    ∃ P, Lottery A H L M P := by
  obtain ⟨P,hP,hF⟩ := h.draw mm m l
  exact ⟨P,h,mm,m,l,hP,hF⟩

namespace Lottery

lemma haz (q : Lottery A H L M P) : Hazards P id A (1/M) (2/(M*L)) :=
  q.live.hazards q.pm q.pl q.plays q.formula

lemma hit (q : Lottery A H L M P) (s : S ⊆ H) :
    P.avg (fun E => yes (E ∈ S)) * (M*L) = #S := by
  have n : ∅ ∉ S := fun h => by simpa using q.live.size _ (s h)
  rw [q.formula _ (by simp [yes,n]),card_yes,sum_eq_zero,zero_add]
  · have eq : (H.filter fun E => E ∈ S) = S := by
      ext E
      rw [mem_filter,and_iff_right_of_imp (fun h => s h)]
    rw [eq]
  · intro x _
    have n : ({x} : Finset X) ∉ S := fun h => by simpa using q.live.size _ (s h)
    simp [yes,n]

lemma dummy (q : Lottery A H L M P) {b : ℝ} (hb : 0 ≤ b)
    (low : ∀ x ∈ A, L - (deg H x : ℝ) ≤ b * L) :
    P.avg (fun E => yes (#E = 1)) ≤ b := by
  apply le_of_mul_le_mul_right _ (mul_pos q.pm q.pl)
  rw [q.formula _ (by simp [yes]),sum_eq_zero (s := H),add_zero]
  · calc
      _ ≤ ∑ _x ∈ A, b * L := sum_le_sum fun x hx => by simpa [yes] using low x hx
      _ = (#A:ℝ)*(b*L) := by simp
      _ ≤ M*(b*L) := mul_le_mul_of_nonneg_right q.small (mul_nonneg hb q.pl.le)
      _ = _ := by ring
  · intro E he
    simp [yes,q.live.size E he]

lemma loss (q : Lottery A H L M P) (s : S ⊆ H) :
    P.avg (damage S id) * M ≤ (#S:ℝ) * 3 := by
  let z (E D : Finset X) := yes (¬ Disjoint E D)
  have bd (E : Finset X) (he : E ∈ S) : P.avg (z E) * M ≤ 3 := by
    have le (D : Finset X) (_hD : D ∈ P.dom) : z E D ≤ ∑ x ∈ E, yes (x ∈ D) := by
      rw [card_yes]
      by_cases nd : Disjoint E D
      · simp [z,yes,nd]
      obtain ⟨x,xe,xd⟩ := not_disjoint_iff.mp nd
      simp only [z,yes,not_false_eq_true,nd,ite_true]
      exact_mod_cast card_pos.mpr (show (E.filter fun x => x ∈ D).Nonempty from
        ⟨x,mem_filter.mpr ⟨xe,xd⟩⟩)
    have h := P.mono le
    rw [P.sums E (fun x D => yes (x ∈ D)),
      sum_congr rfl (fun x hx => (show P.avg (fun a => yes (x ∈ a)) = 1/M from q.haz.one x (q.live.sub E (s he) hx))),
      sum_const,nsmul_eq_mul,q.live.size E (s he)] at h
    apply (mul_le_mul_of_nonneg_right h q.pm.le).trans
    have := q.pm
    push_cast
    field_simp
    <;> linarith
  change P.avg (fun D => ∑ E ∈ S, z E D) * M ≤ _
  rw [P.sums,sum_mul]
  simpa using sum_le_sum (g := fun _ => (3:ℝ)) bd

lemma loss_step (q : Lottery A H L M P) (s : S ⊆ H) (E : Finset X) (he : E ∈ P.dom) :
    0 ≤ damage S id E ∧ damage S id E ≤ 3 * L := by
  let B (x : X) := S.filter fun D => x ∈ D
  have b (x : X) : (#(B x) : ℝ) ≤ L := by
    by_cases h : x ∈ A
    · have h' : #(B x) ≤ deg H x := card_le_card (filter_subset_filter _ s)
      exact (Nat.cast_le.mpr h').trans (q.live.high x h)
    · have : B x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro D hd
        obtain ⟨ds,xd⟩ := mem_filter.mp hd
        exact h (q.live.sub D (s ds) xd)
      rw [this,card_empty,Nat.cast_zero]
      exact q.pl.le
  have sub : (S.filter fun D => ¬ Disjoint (id D) E) ⊆ E.biUnion B := by
    intro D hd
    obtain ⟨ds,nd⟩ := mem_filter.mp hd
    obtain ⟨x,xd,xe⟩ := not_disjoint_iff.mp nd
    exact mem_biUnion.mpr ⟨x,xe,mem_filter.mpr ⟨ds,xd⟩⟩
  rw [damage,card_yes]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ((∑ x ∈ E, #(B x) : ℕ) : ℝ) := Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ x ∈ E, (#(B x) : ℝ) := Nat.cast_sum ..
    _ ≤ ∑ _x ∈ E, L := sum_le_sum fun x _ => b x
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast q.haz.moves E he) q.pl.le

/-- Badness increment = destroyed opportunities / scale minus new hits.
Since three times the degree cap is below scale, the mean is nonpositive. -/
lemma win (q : Lottery A H L M P) (s : S ⊆ H) {u : ℝ} (hu : 3*L ≤ u) :
    P.avg (fun E => (1/u) * damage S id E - yes (E ∈ S)) ≤ 0 := by
  have mu := q.pm
  have ll := q.pl
  have up : 0 < u := by linarith
  rw [P.sub,P.scale,sub_nonpos,one_div,inv_mul_le_iff₀ up]
  apply le_of_mul_le_mul_right _ (mul_pos mu ll)
  rw [mul_assoc u,q.hit s,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (q.loss s) ll.le).trans (by
    nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) #S)])

end Lottery
end Alspach
