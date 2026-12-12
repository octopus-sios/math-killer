import Conjectures.StanleyJackFractions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

/-! Two colours on a finite set of row coordinates. The test function
on the selected cardinality lets the same recurrence handle truncated
series, individual coefficients, and convolution with the vacuum. -/

namespace StanleyJackNearPieri.Exchange

open Finset
section
variable {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]

theorem sum_insert_sets (s : Finset ι) (x : ι) (hx : x ∉ s) (F : Finset ι → M) :
    ∑ r ∈ (insert x s).powerset, F r = ∑ r ∈ s.powerset, (F r + F (insert x r)) := by
  have hn (r : Finset ι) (hr : r ∈ s.powerset) : x ∉ r :=
    fun h => hx (mem_powerset.mp hr h)
  have hd : Disjoint s.powerset (s.powerset.image (insert x)) := by
    refine disjoint_left.mpr fun r hr hi => ?_
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact hn _ hr (mem_insert_self ..)
  rw [powerset_insert, sum_union hd, sum_add_distrib, sum_image]
  intro r hr t ht he
  simpa only [erase_insert (hn _ hr), erase_insert (hn _ ht)] using
    congrArg (fun w : Finset ι => w.erase x) he

theorem sum_chosen (s : Finset ι) (F : Finset ι → ι → M) :
    (∑ r ∈ s.powerset, ∑ y ∈ r, F r y) =
      ∑ y ∈ s, ∑ r ∈ (s.erase y).powerset, F (insert y r) y := by
  calc
    _ = ∑ r ∈ s.powerset, ∑ y ∈ s, if y ∈ r then F r y else 0 := by
      refine sum_congr rfl fun r hr => ?_
      rw [sum_ite_mem, inter_eq_right.mpr (mem_powerset.mp hr)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      rw [← sum_filter]
      refine sum_bij' (fun r _ => r.erase y) (fun r _ => insert y r) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        exact mem_powerset.mpr (erase_subset_erase y (mem_powerset.mp (mem_filter.mp hr).1))
      · intro r hr
        exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy
          (Subset.trans (mem_powerset.mp hr) (erase_subset y s))),mem_insert_self ..⟩
      · intro r hr; exact insert_erase (mem_filter.mp hr).2
      · intro r hr; exact erase_insert (fun h => notMem_erase y s (mem_powerset.mp hr h))
      · intro r hr; rw [insert_erase (mem_filter.mp hr).2]

theorem sum_unchosen (s : Finset ι) (F : Finset ι → ι → M) :
    (∑ r ∈ s.powerset, ∑ y ∈ s \ r, F r y) =
      ∑ y ∈ s, ∑ r ∈ (s.erase y).powerset, F r y := by
  calc
    _ = ∑ r ∈ s.powerset, ∑ y ∈ s, if y ∉ r then F r y else 0 := by
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_filter]
      congr 1
      ext y
      simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h z hz => mem_erase.mpr ⟨by rintro rfl; exact h.2 hz, h.1 hz⟩,
        fun h => ⟨Subset.trans h (erase_subset y s),fun hz => notMem_erase y s (h hz)⟩⟩

end
variable {K : Type*} [Field K] [DecidableEq K]

/-- Row factor for a selected coordinate against all unselected ones. -/
def site (c d b : K) (t : Finset K) (y : K) :=
  base d b y * block (-c) d t y

def weight (c d b : K) (r t : Finset K) := ∏ y ∈ r, site c d b t y

def Z (c d b : K) (s : Finset K) (φ : ℕ → K) :=
  ∑ r ∈ s.powerset, weight c d b r (s \ r) * φ r.card

def bump (φ : ℕ → K) (i : ℕ) := φ (i+1)

theorem weight_left (c d b x : K) (r t : Finset K) (hx : x ∉ r) :
    weight c d b (insert x r) t =
    weight c d b r t * (base d b x * block (-c) d t x) := by
  unfold weight
  rw [prod_insert hx, mul_comm]; rfl

theorem weight_right (c d b x : K) (r t : Finset K) (hx : x ∉ t) :
    weight c d b r (insert x t) =
    weight c d b r t * block c d r x := by
  unfold weight block
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun y _ => ?_
  unfold site block
  rw [prod_insert hx, show y-x = -(x-y) by ring, flip_f]
  ring

theorem Z_insert (c d b : K) (s : Finset K) (φ : ℕ → K) (x : K) (hx : x ∉ s) :
    Z c d b (insert x s) φ =
      ∑ r ∈ s.powerset, weight c d b r (s \ r) *
        (φ r.card * block c d r x +
         bump φ r.card * (base d b x * block (-c) d (s \ r) x)) := by
  unfold Z
  rw [sum_insert_sets s x hx]
  refine sum_congr rfl fun r hr => ?_
  have h : x ∉ r := fun k => hx (mem_powerset.mp hr k)
  have ht : x ∉ s \ r := fun k => hx (mem_sdiff.mp k).1
  rw [insert_sdiff_of_notMem s h, insert_sdiff_insert, sdiff_insert,
    erase_eq_of_notMem ht, weight_left _ _ _ _ _ _ h, weight_right _ _ _ _ _ _ ht,
    card_insert_of_notMem h]
  unfold bump
  ring

theorem block_split (c d : K) (s r : Finset K) (hr : r ⊆ s) (y : K) :
    block c d s y = block c d (s \ r) y * block c d r y :=
  (prod_sdiff hr).symm

omit [DecidableEq K] in
theorem block_shift (c d : K) (s : Finset K) (y : K) :
    block c d s (y+c) = block (-c) d s y := by
  refine prod_congr rfl fun z _ => ?_
  rw [show y+c-z = c-(z-y) by ring, reflect_f, show y-z = -(z-y) by ring, flip_f]

omit [DecidableEq K] in
theorem block_neg_shift (c d : K) (s : Finset K) (y : K) :
    block (-c) d s (y+ -c) = block c d s y := by
  rw [block_shift, neg_neg]

end StanleyJackNearPieri.Exchange
