import Conjectures.StanleyJackSubsets

/-! Cancel the equal-position poles by pairing two colours at y.
Each surviving shifted pole deletes y and consumes one selection.
Its coefficient is invariant under reversal (c,b) ↔ (−c,b+c). -/

namespace StanleyJackNearPieri.Exchange
open Finset
variable {K : Type*} [Field K] [DecidableEq K]

structure Clean (c b : K) (s : Finset K) : Prop where
  diff : sep c s
  left : ∀ y ∈ s, y ≠ b
  right : ∀ y ∈ s, y ≠ b+c

omit [DecidableEq K] in
theorem Clean.sub {c b : K} {s t : Finset K} (h : Clean c b s) (ht : t ⊆ s) :
    Clean c b t where
  diff i hi j hj := h.diff i (ht hi) j (ht hj)
  left i hi := h.left i (ht hi)
  right i hi := h.right i (ht hi)

omit [DecidableEq K] in
theorem Clean.flip {c b : K} {s : Finset K} (h : Clean c b s) :
    Clean (-c) (b+c) s where
  diff i hi j hj he := h.diff j hj i hi (by rw [he]; ring)
  left := h.right
  right i hi := by rw [add_neg_cancel_right]; exact h.left i hi

def boundary (c d b : K) (s : Finset K) (φ : ℕ → K) :=
  ∑ r ∈ s.powerset, weight c d b r (s \ r) * bump φ r.card *
    block (-c) d (s \ r) b

def residue (c d b : K) (s : Finset K) (x y : K) :=
  pole (d/c) (y+c) x * base d b y * block (-c) d s y +
  pole (d/(-c)) (y+ -c) x * base d b (y+ -c) * block c d s y

omit [DecidableEq K] in
theorem residue_flip (c d b : K) (s : Finset K) (x y : K) :
    residue (-c) d (b+c) s x y = residue c d b s x y := by
  unfold residue base
  rw [neg_neg, show y-(b+c) = y+ -c-b by ring, show y+c-(b+c) = y-b by ring]
  exact add_comm ..

private def leftTerm (c d b : K) (s : Finset K) (φ : ℕ → K) (x : K) (r : Finset K) (y : K) :=
  weight c d b r (s \ r) * φ r.card *
    (pole (-(d/c)) y x * block c d (r.erase y) y +
     pole (d/c) (y+c) x * block c d (r.erase y) (y+c))

private def rightTerm (c d b : K) (s : Finset K) (φ : ℕ → K) (x : K) (r : Finset K) (y : K) :=
  weight c d b r (s \ r) * bump φ r.card *
    (pole (-(d/(-c))) y x * block (-c) d ((s \ r).erase y) y * base d b y +
     pole (d/(-c)) (y+ -c) x * block (-c) d ((s \ r).erase y) (y+ -c) * base d b (y+ -c))

private theorem cancel (c d b : K) (s : Finset K) (φ : ℕ → K) (x y : K) (hy : y ∈ s)
    (r : Finset K) (hr : r ⊆ s.erase y) :
    leftTerm c d b s φ x (insert y r) y + rightTerm c d b s φ x r y =
      residue c d b (s.erase y) x y *
        (weight c d b r (s.erase y \ r) * bump φ r.card) := by
  have hn : y ∉ r := fun h => notMem_erase y s (hr h)
  have he : (s \ r).erase y = s.erase y \ r := by
    ext z; simp; tauto
  have hi : s \ r = insert y (s.erase y \ r) := by
    rw [← he, insert_erase (mem_sdiff.mpr ⟨hy,hn⟩)]
  have he' : y ∉ s.erase y \ r := fun h => notMem_erase y s (mem_sdiff.mp h).1
  unfold leftTerm rightTerm residue
  rw [sdiff_insert, he, hi, weight_left _ _ _ _ _ _ hn, weight_right _ _ _ _ _ _ he',
    erase_insert hn, card_insert_of_notMem hn, block_shift, block_neg_shift,
    block_split (-c) d _ r hr, block_split c d _ r hr]
  unfold bump pole
  rw [div_neg_eq_neg_div]
  ring

private theorem residue_sum (c d b : K) (s : Finset K) (φ : ℕ → K) (x : K) :
    (∑ r ∈ s.powerset, ∑ y ∈ r, leftTerm c d b s φ x r y) +
    (∑ r ∈ s.powerset, ∑ y ∈ s \ r, rightTerm c d b s φ x r y) =
      ∑ y ∈ s, residue c d b (s.erase y) x y * Z c d b (s.erase y) (bump φ) := by
  rw [sum_chosen, sum_unchosen, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  unfold Z
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun r hr => cancel c d b s φ x y hy r (mem_powerset.mp hr)

private theorem separate (c d b : K) (s : Finset K) (φ : ℕ → K) (x : K)
    (hc : c ≠ 0) (hx : x ∉ s) (hs : Clean c b (insert x s))
    (r : Finset K) (hr : r ⊆ s) :
    weight c d b r (s \ r) *
        (φ r.card * block c d r x +
         bump φ r.card * (base d b x * block (-c) d (s \ r) x)) =
    weight c d b r (s \ r) * φ r.card + weight c d b r (s \ r) * bump φ r.card +
      pole d b x * (weight c d b r (s \ r) * bump φ r.card * block (-c) d (s \ r) b) +
      ((∑ y ∈ r, leftTerm c d b s φ x r y) +
       ∑ y ∈ s \ r, rightTerm c d b s φ x r y) := by
  have h₁ : r ⊆ insert x s := Subset.trans hr (subset_insert ..)
  have h₂ : s \ r ⊆ insert x s := Subset.trans sdiff_subset (subset_insert ..)
  have hp : avoid c r x := fun y hy =>
    ⟨by rintro rfl; exact hx (hr hy), hs.diff _ (mem_insert_self ..) y (h₁ hy)⟩
  have hq : avoid (-c) (s \ r) x := fun y hy =>
    ⟨by rintro rfl; exact hx (mem_sdiff.mp hy).1, hs.flip.diff _ (mem_insert_self ..) y (h₂ hy)⟩
  have hb : avoid (-c) (s \ r) b := fun y hy =>
    ⟨Ne.symm (hs.left y (h₂ hy)), fun h => hs.right y (h₂ hy) (by rw [h]; ring)⟩
  rw [block_expand c d hc r (hs.sub h₁).diff x hp,
    base_expand (-c) d (neg_ne_zero.mpr hc) _ (hs.flip.sub h₂).diff x b hq hb
      (hs.left _ (mem_insert_self ..))]
  unfold residueSum leftTerm rightTerm
  simp only [mul_one, ← mul_sum]
  ring

theorem recurrence (c d b : K) (s : Finset K) (φ : ℕ → K) (x : K)
    (hc : c ≠ 0) (hx : x ∉ s) (hs : Clean c b (insert x s)) :
    Z c d b (insert x s) φ =
      Z c d b s φ + Z c d b s (bump φ) + pole d b x * boundary c d b s φ +
        ∑ y ∈ s, residue c d b (s.erase y) x y * Z c d b (s.erase y) (bump φ) := by
  rw [Z_insert c d b s φ x hx, ← residue_sum]
  unfold Z boundary
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun r hr => separate c d b s φ x hc hx hs r (mem_powerset.mp hr)

end StanleyJackNearPieri.Exchange
