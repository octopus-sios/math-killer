import Conjectures.StanleyJackBoundary

/-! Vacuum coefficient of the Pieri exchange. Inserting a new
bottom row leaves every old contribution invariant; selecting the new
row forces all rows in the vacuum tail to be selected. -/

namespace StanleyJackNearPieri.Exchange
open Finset
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

omit [DecidableEq K] [CharZero K] in
theorem vacuum_ratio (a : K) (ha : Generic a) (i : ℕ) (h₁ : (i:K)+1 ≠ 0)
    (h₂ : (i:K)+2 ≠ 0) :
    base (a-1) (-1) ((i:K)+1) * f (-a) (a-1) ((i:K)+1-0) =
      base (a-1) (-1) i := by
  have h₃ : (i:K)+1+a ≠ 0 := by
    rw [add_comm]
    simpa using ha.ne_neg (i+1)
  unfold base f
  rw [sub_zero, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add,
    show (i:K)+1+1 = i+2 by ring]
  field_simp
  ring

omit [CharZero K] in
private theorem next_tail (n : ℕ) :
    tail K (n+1) = insert 0 ((tail K n).image (fun x => x+1)) := by
  ext x
  simp only [tail, mem_insert, mem_image, mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => exact Or.inl Nat.cast_zero
    | succ i => exact Or.inr ⟨i,⟨i,by omega,rfl⟩,(Nat.cast_succ i).symm⟩
  · rintro (rfl | ⟨x,⟨i,hi,rfl⟩,rfl⟩)
    · exact ⟨0,by omega,Nat.cast_zero⟩
    · exact ⟨i+1,by omega,Nat.cast_succ i⟩

private theorem no_zero (n : ℕ) : (0:K) ∉ (tail K n).image (fun x => x+1) := by
  intro h
  obtain ⟨x,hx,he⟩ := mem_image.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (show (i:K)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero i) he

private theorem shift_weight (a : K) (ha : Generic a) (n : ℕ) (r : Finset K)
    (hr : r ⊆ tail K n) :
    let up := fun x : K => x+1
    weight a (a-1) (-1) (r.image up) (tail K (n+1) \ r.image up) =
      weight a (a-1) (-1) r (tail K n \ r) := by
  let up := fun x : K => x+1
  have hin : Function.Injective up := fun _ _ he => add_right_cancel he
  have hn : (0:K) ∉ r.image up := fun hx => no_zero n (image_mono up hr hx)
  have ht : (0:K) ∉ (tail K n \ r).image up :=
    fun hx => no_zero n (image_mono up sdiff_subset hx)
  dsimp only
  rw [next_tail, insert_sdiff_of_notMem _ hn, ← image_sdiff _ _ hin]
  unfold weight
  rw [prod_image hin.injOn]
  refine prod_congr rfl fun y hy => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hr hy)
  unfold site block
  rw [prod_insert ht, prod_image hin.injOn, ← mul_assoc, vacuum_ratio a ha i
    (by exact_mod_cast Nat.succ_ne_zero i) (by exact_mod_cast (show i+2 ≠ 0 by omega))]
  congr 1
  refine prod_congr rfl fun z _ => ?_
  simp [up]

def vac (a : K) (j : ℕ) := ∏ i ∈ range j, base (a-1) (-1) (i:K)

private theorem fullWeight (a : K) (n : ℕ) :
    weight a (a-1) (-1) (tail K n) ∅ = vac a n := by
  unfold weight tail
  rw [prod_image Nat.cast_injective.injOn]
  simp [site,block,vac]

private theorem vacuum_succ (a : K) (ha : Generic a) (n : ℕ) (φ : ℕ → K) :
    Z a (a-1) (-1) (tail K (n+1)) φ =
      Z a (a-1) (-1) (tail K n) φ + vac a (n+1) * φ (n+1) := by
  let up := fun x : K => x+1
  let s := (tail K n).image up
  let F (r : Finset K) := weight a (a-1) (-1) r (tail K (n+1) \ r) * φ r.card
  have hn : (0:K) ∉ s := no_zero n
  have he : tail K (n+1) = insert 0 s := next_tail n
  have left : ∑ r ∈ s.powerset, F r = Z a (a-1) (-1) (tail K n) φ := by
    have hu : Function.Injective up := fun _ _ h => add_right_cancel h
    unfold s
    rw [powerset_image, sum_image]
    · refine sum_congr rfl fun r hr => ?_
      unfold F
      rw [shift_weight a ha n r (mem_powerset.mp hr), card_image_of_injective r hu]
    · intro r hr t ht h
      change r.image up = t.image up at h
      ext z
      constructor
      · intro hz
        have he' : up z ∈ t.image up := by rw [← h]; exact mem_image_of_mem up hz
        obtain ⟨w,hw,heq⟩ := mem_image.mp he'
        exact hu heq ▸ hw
      · intro hz
        have he' : up z ∈ r.image up := by rw [h]; exact mem_image_of_mem up hz
        obtain ⟨w,hw,heq⟩ := mem_image.mp he'
        exact hu heq ▸ hw
  have right : (∑ r ∈ s.powerset, F (insert 0 r)) = vac a (n+1) * φ (n+1) := by
    rw [sum_eq_single s]
    · unfold F
      rw [← he, sdiff_self, show (⊥ : Finset K) = ∅ by rfl, fullWeight, tail_card]
    · intro r hr hr'
      have h : ¬ tail K (n+1) ⊆ insert 0 r := by
        intro hs
        apply hr'
        refine Subset.antisymm (mem_powerset.mp hr) ?_
        intro y hy
        have h' : y ∈ tail K (n+1) := he.symm ▸ mem_insert_of_mem hy
        exact (mem_insert.mp (hs h')).resolve_left (by rintro rfl; exact hn hy)
      unfold F
      have hw : weight a (a-1) (-1) (insert 0 r) (tail K (n+1) \ insert 0 r) = 0 := by
        by_contra ht
        exact h (propagate a ha (Subset.refl _) (mem_insert_self ..) ht)
      rw [hw, zero_mul]
    · simp
  change (∑ r ∈ (tail K (n+1)).powerset, F r) = _
  rw [he, sum_insert_sets s 0 hn, sum_add_distrib, left, right]

theorem vacuum_up (a : K) (ha : Generic a) (n : ℕ) (φ : ℕ → K) :
    Z a (a-1) (-1) (tail K n) φ = ∑ j ∈ range (n+1), vac a j * φ j := by
  induction n with
  | zero => simp [tail, Z, weight, vac]
  | succ n ih => rw [vacuum_succ a ha n φ, ih, sum_range_succ _ (n+1)]

omit [CharZero K] in
private theorem down_zero (a : K) (ha : Generic a) (n : ℕ) (r : Finset K)
    (h : weight (-a) (a-1) (a-1) r (tail K n \ r) ≠ 0) :
    ∀ i : ℕ, i < n → (i:K) ∉ r := by
  intro i
  induction i with
  | zero =>
    intro _ hi
    apply h
    refine prod_eq_zero hi ?_
    unfold site
    rw [Nat.cast_zero, base_zero a ha, zero_mul]
  | succ i ih =>
    intro hi ht
    apply h
    refine prod_eq_zero ht ?_
    have hp : (i:K) ∈ tail K n \ r :=
      mem_sdiff.mpr ⟨in_tail n (by omega), ih (by omega)⟩
    have hg : f a (a-1) ((↑(i+1):K)-i) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, f_one a ha]
    unfold site
    rw [neg_neg, block_zero _ _ _ _ _ hp hg, mul_zero]

omit [CharZero K] in
theorem vacuum_down (a : K) (ha : Generic a) (n : ℕ) (φ : ℕ → K) :
    Z (-a) (a-1) (a-1) (tail K n) φ = φ 0 := by
  unfold Z
  rw [sum_eq_single ∅]
  · simp [weight]
  · intro r hr hne
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_powerset.mp hr hx)
    have hw : weight (-a) (a-1) (a-1) r (tail K n \ r) = 0 := by
      by_contra h
      exact down_zero a ha n r h i (mem_range.mp hi) hx
    rw [hw, zero_mul]
  · simp

end StanleyJackNearPieri.Exchange
