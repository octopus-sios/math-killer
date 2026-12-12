import Conjectures.StanleyJackRecurrence

/-! A consecutive tail of zero rows kills the boundary pole in each
orientation and all the pair residues strictly inside the tail. -/

namespace StanleyJackNearPieri.Exchange
open Finset
variable {K : Type*} [Field K]

def tail (K : Type*) [Field K] [DecidableEq K] (n : ℕ) :=
  (range n).image (fun i : ℕ => (i : K))

def Cut (n : ℕ) (φ : ℕ → K) := ∀ j, n < j → φ j = 0

def Generic (a : K) := ∀ i j : ℕ, (i:K) ≠ j+a

theorem Generic.nonzero {a : K} (ha : Generic a) : a ≠ 0 := by
  simpa using (ha 0 0).symm

theorem Generic.ne_one {a : K} (ha : Generic a) : a ≠ 1 := by
  simpa using (ha 1 0).symm

theorem Generic.ne_neg {a : K} (ha : Generic a) (n : ℕ) : a+(n:K) ≠ 0 := by
  simpa [add_comm] using (ha 0 n).symm

theorem f_one (a : K) (h : Generic a) : f a (a-1) 1 = 0 := by
  have hn := sub_ne_zero.mpr h.ne_one.symm
  unfold f
  rw [one_mul, show a-1 = -(1-a) by ring, neg_div, div_self hn]
  ring

theorem f_other (a : K) (h : Generic a) : f a (a-1) (a-1) = 0 := by
  rw [reflect_f, f_one a h]

theorem base_zero (a : K) (h : Generic a) : base (a-1) (a-1) 0 = 0 := by
  have hn := sub_ne_zero.mpr h.ne_one
  unfold base
  rw [zero_sub, div_neg_eq_neg_div, div_self hn]; ring

theorem block_zero (c d x y : K) (s : Finset K)
    (hy : y ∈ s) (h : f c d (x-y) = 0) : block c d s x = 0 :=
  prod_eq_zero hy h

variable [DecidableEq K] [CharZero K]

omit [CharZero K] in
theorem in_tail (n : ℕ) {i : ℕ} (hi : i < n) : (i:K) ∈ tail K n :=
  mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

theorem tail_clean (a : K) (ha : Generic a) (n : ℕ) : Clean a (-1) (tail K n) := by
  constructor
  · intro y hy z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact ha i j
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have hn : (i:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    exact fun h => hn (by rw [h]; ring)
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    intro he
    apply ha (i+1) 0
    push_cast
    rw [he]; ring

theorem tail_card (n : ℕ) : (tail K n).card = n := by
  unfold tail
  rw [card_image_of_injective _ Nat.cast_injective, card_range]

omit [CharZero K] in
theorem tail_mono {n m : ℕ} (h : m ≤ n) : tail K m ⊆ tail K n :=
  image_mono _ (range_mono h)

omit [CharZero K] in
theorem propagate (a : K) (ha : Generic a) {s r : Finset K} {n : ℕ}
    (ht : tail K n ⊆ s) (h₀ : (0:K) ∈ r)
    (hw : weight a (a-1) (-1) r (s \ r) ≠ 0) :
    tail K n ⊆ r := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h := mem_range.mp hi
  clear hi hx
  induction i with
  | zero => simpa using h₀
  | succ i ih =>
    by_contra hn
    have hm : (↑(i+1) : K) ∈ s \ r :=
      mem_sdiff.mpr ⟨ht (mem_image.mpr ⟨i+1,mem_range.mpr h,rfl⟩), hn⟩
    apply hw
    unfold weight
    refine prod_eq_zero (ih (by omega)) ?_
    unfold site
    have hz : f (-a) (a-1) ((i:K)-↑(i+1)) = 0 := by
      rw [show (i:K)-↑(i+1) = -1 by push_cast; ring, flip_f, f_one a ha]
    rw [block_zero _ _ _ _ _ hm hz, mul_zero]

theorem boundary_up (a : K) (ha : Generic a) (n : ℕ) (s : Finset K) (ht : tail K n ⊆ s)
    (φ : ℕ → K) (hφ : Cut n φ) :
    boundary a (a-1) (-1) s φ = 0 := by
  refine sum_eq_zero fun r _ => ?_
  by_cases hn : n ≤ r.card
  · rw [bump, hφ _ (by omega), mul_zero, zero_mul]
  have hs : (0:K) ∈ s := ht (by simpa using (in_tail (K := K) n (i := 0) (by omega)))
  by_cases h : (0:K) ∈ r
  · by_cases hw : weight a (a-1) (-1) r (s \ r) = 0
    · rw [hw, zero_mul, zero_mul]
    have hcard := card_le_card (propagate a ha ht h hw)
    rw [tail_card] at hcard
    exact (hn hcard).elim
  · have hm := mem_sdiff.mpr ⟨hs,h⟩
    have he : f (-a) (a-1) (-1-0) = 0 := by rw [sub_zero, flip_f, f_one a ha]
    rw [block_zero _ _ _ _ _ hm he, mul_zero]

omit [CharZero K] in
theorem boundary_down (a : K) (ha : Generic a) (n : ℕ) (s : Finset K) (ht : tail K n ⊆ s)
    (φ : ℕ → K) (hφ : Cut n φ) :
    boundary (-a) (a-1) (a-1) s φ = 0 := by
  unfold boundary
  rw [neg_neg]
  refine sum_eq_zero fun r _ => ?_
  by_cases hn : n ≤ r.card
  · rw [bump, hφ _ (by omega), mul_zero, zero_mul]
  have hs : (0:K) ∈ s := ht (by simpa using (in_tail (K := K) n (i := 0) (by omega)))
  by_cases h : (0:K) ∈ r
  · have hw : weight (-a) (a-1) (a-1) r (s \ r) = 0 := by
      refine prod_eq_zero h ?_
      unfold site
      rw [base_zero a ha, zero_mul]
    rw [hw, zero_mul, zero_mul]
  · have hm := mem_sdiff.mpr ⟨hs,h⟩
    have he : f a (a-1) (a-1-0) = 0 := by rw [sub_zero, f_other a ha]
    rw [block_zero _ _ _ _ _ hm he, mul_zero]

theorem internal (a : K) (ha : Generic a) (n : ℕ) (s : Finset K)
    (ht : tail K (n+1) ⊆ s) (x y : K) (hy : y ∈ tail K n) :
    residue a (a-1) (-1) (s.erase y) x y = 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have h := mem_range.mp hi
  have hs : (↑(i+1) : K) ∈ s.erase (i:K) :=
    mem_erase.mpr ⟨by exact_mod_cast (show i+1 ≠ i by omega), ht (in_tail _ (by omega))⟩
  have he : f (-a) (a-1) ((i:K)-↑(i+1)) = 0 := by
    rw [show (i:K)-↑(i+1) = -1 by push_cast; ring, flip_f, f_one a ha]
  unfold residue
  rw [block_zero _ _ _ _ _ hs he, mul_zero, zero_add]
  cases i with
  | zero =>
    rw [Nat.cast_zero, zero_add, show base (a-1) (-1) (-a) = base (a-1) (a-1) 0 by
      unfold base; rw [show -a - -1 = 0-(a-1) by ring], base_zero a ha, mul_zero, zero_mul]
  | succ i =>
    have hp : (i:K) ∈ s.erase (↑(i+1) : K) :=
      mem_erase.mpr ⟨by exact_mod_cast (show i ≠ i+1 by omega), ht (in_tail _ (by omega))⟩
    have hg : f a (a-1) ((↑(i+1):K)-i) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, f_one a ha]
    rw [block_zero _ _ _ _ _ hp hg, mul_zero]

end StanleyJackNearPieri.Exchange
