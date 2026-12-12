import Conjectures.Alspach.Switch

/-! Finding small sets of seeds on both sides. Unions are computed
in the ambient graph, before removing unmatched endpoints. -/

open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {A B Z : Type*}

lemma count_flip (s : Finset A) (t : Finset B) (r : A → B → Prop) [∀ x y, Decidable (r x y)] :
    ∑ x ∈ s, #(t.filter (r x)) = ∑ y ∈ t, #(s.filter fun x => r x y) :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

lemma count_bound {s : Finset A} {f : A → ℕ} {k : ℕ} (h : ∀ i ∈ s, f i ≤ k) :
    ∑ i ∈ s, f i ≤ #s * k := by
  simpa using sum_le_sum (g := fun _ => k) h

lemma count_lower {s : Finset A} {f : A → ℕ} {k : ℕ} (h : ∀ i ∈ s, k ≤ f i) :
    #s * k ≤ ∑ i ∈ s, f i := by
  simpa using sum_le_sum (f := fun _ => k) h

lemma fiber_le {W : Finset Z} {p : Z → A} {T : Finset A} {n : ℕ}
    (h : ∀ a, #(W.filter fun z => p z = a) ≤ n) : #(area W p T) ≤ #T * n := by
  calc
    _ = ∑ t ∈ T, #((area W p T).filter fun z => p z = t) := by
      simpa using (sum_fiberwise_of_maps_to
        (s := area W p T) (t := T) (g := p) (fun _ hz => (mem_filter.mp hz).2)
        (fun _ => (1 : ℕ))).symm
    _ ≤ _ := count_bound fun i _ =>
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h i)

def Wide (W : Finset Z) (N : Z → Finset B) (t miss : ℕ) :=
  (∀ y, #(W.filter fun x => y ∈ N x) ≤ 4*t) ∧
  #(W.filter fun x => 4 * #(N x) < t) ≤ 2*miss

lemma Wide.seeds {W : Finset Z} {N : Z → Finset B} {t miss l : ℕ}
    (h : Wide W N t miss) (ht : 0 < t) (hm : miss ≤ t*l)
    {A : Finset Z} (ha : A ⊆ W) (ca : 256*t*l ≤ #A) :
    ∃ P ⊆ A, #P ≤ l ∧ t*l ≤ 16 * #(P.biUnion N) := by
  let S := A \ W.filter fun x => 4 * #(N x) < t
  have cs : 254 * t * l ≤ #S := by
    have d : #A ≤ #S + #(W.filter fun x => 4 * #(N x) < t) := card_le_card_sdiff_add_card
    linarith [h.2]
  have aux (i : ℕ) (hi : i ≤ l) : ∃ P ⊆ A, #P ≤ i ∧ t*i ≤ 16 * #(P.biUnion N) := by
    induction i with
    | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨P,hP,cP,gP⟩ := ih (by omega)
      let D := P.biUnion N
      by_cases done : t*(i+1) ≤ 16*#D
      · exact ⟨P,hP,cP.trans (Nat.le_succ i),done⟩
      have sm : 16*#D < t*l := lt_of_lt_of_le (lt_of_not_ge done) (Nat.mul_le_mul_left _ hi)
      have ex : ∃ x ∈ S, t ≤ 16 * #(N x \ D) := by
        by_contra! no
        have lower : #S * t ≤ ∑ x ∈ S, 16 * #(D.filter fun y => y ∈ N x) := by
          apply count_lower
          intro x hx
          obtain ⟨ax,hx'⟩ := mem_sdiff.mp hx
          have large := le_of_not_gt fun h' => hx' (mem_filter.mpr ⟨ha ax,h'⟩)
          have part : #(N x \ D) + #(D.filter fun y => y ∈ N x) = #(N x) := by
            rw [show (D.filter fun y => y ∈ N x) = N x ∩ D by ext; simp [and_comm]]
            exact card_sdiff_add_card_inter ..
          have := no x hx
          omega
        have upper : ∑ y ∈ D, #(S.filter fun x => y ∈ N x) ≤ #D * (4*t) :=
          count_bound fun y _ =>
            (card_le_card (filter_subset_filter _ (sdiff_subset.trans ha))).trans (h.1 y)
        rw [← mul_sum] at lower
        have mid := (count_flip S D (fun x y => y ∈ N x)).trans_le upper
        have high := lower.trans (Nat.mul_le_mul_left 16 mid)
        nlinarith [Nat.mul_lt_mul_of_pos_right sm ht, Nat.mul_le_mul_right t cs]
      obtain ⟨x,hx,cx⟩ := ex
      refine ⟨insert x P,insert_subset (mem_sdiff.mp hx).1 hP,
        (card_insert_le _ _).trans (Nat.succ_le_succ cP),?_⟩
      rw [biUnion_insert]
      have hd : #(N x ∪ D) = #(N x \ D) + #D := by
        rw [← card_union_of_disjoint sdiff_disjoint,sdiff_union_self_eq_union]
      unfold D at hd cx
      rw [hd,Nat.mul_succ]
      omega
  exact aux l le_rfl

end Alspach
