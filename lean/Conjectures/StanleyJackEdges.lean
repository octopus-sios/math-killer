import Conjectures.StanleyJackExchange

/-!
# Vertical up/down edges in row coordinates

Index rows from the bottom. For xᵢ=α λᵢ+i, the up edge multiplies
f(xⱼ−xᵢ) when the lower row i moves alone, the down edge when
the higher row j moves alone. The extra one-body factor occurs
only on the down edge. Here we strip off the weight for the forced
net displacement, retaining the two-colour weights on stationary rows.
-/

namespace StanleyJackNearPieri.Exchange

open Finset
variable {ι K : Type*} [LinearOrder ι] [Fintype ι] [Field K]

def tri (F : ι → ι → K) :=
  ∏ i, ∏ j, if i < j then F i j else 1

theorem tri_mul (F G : ι → ι → K) :
    tri (fun i j => F i j * G i j) = tri F * tri G := by
  unfold tri
  simp only [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by split <;> simp

theorem tri_both (F : ι → ι → K) (h : ∀ i, F i i = 1) :
    tri (fun i j => F i j * F j i) = ∏ i, ∏ j, F i j := by
  rw [tri_mul F (fun i j => F j i)]
  unfold tri
  conv_lhs => rhs; rw [prod_comm]
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with ht|rfl|ht
  · simp [ht, not_lt_of_ge ht.le]
  · simp [h]
  · simp [ht, not_lt_of_ge ht.le]

def shift (a : K) (x : ι → K) (s : Finset ι) (i : ι) :=
  if i ∈ s then x i + a else x i

def risePair (a : K) (x : ι → K) (s : Finset ι) (i j : ι) :=
  if i ∈ s ∧ j ∉ s then f a (a-1) (x j-x i) else 1

def fallPair (a : K) (x : ι → K) (s : Finset ι) (i j : ι) :=
  if j ∈ s ∧ i ∉ s then f a (a-1) (x j-x i) else 1

def unary (d b : K) (x : ι → K) (s : Finset ι) :=
  ∏ i ∈ s, base d b (x i)

def rise (a : K) (x : ι → K) (s : Finset ι) := tri (risePair a x s)

def fall (a : K) (x : ι → K) (s : Finset ι) :=
  unary (a-1) (a-1) x s * tri (fallPair a x s)

def cross (c d : K) (x : ι → K) (s t : Finset ι) (i j : ι) :=
  if i ∈ s ∧ j ∈ t then f c d (x j-x i) else 1

def fixed (a : K) (x : ι → K) (A B : Finset ι) (i j : ι) :=
  fallPair a x B i j * risePair a (shift (-a) x B) A i j

omit [Fintype ι] in
private theorem plus_f (a x y : K) : f a (a-1) (y+a-x) = f a (a-1) (x-y) := by
  rw [show y+a-x = a-(x-y) by ring, reflect_f]

private theorem minus_f (a x y : K) : f (-a) (a-1) (y-x) = f a (a-1) (x-y) := by
  rw [show y-x = -(x-y) by ring, flip_f]

set_option maxHeartbeats 600000 in
private theorem upThenDown (a : K) (x : ι → K) (u v : Finset ι) (i j : ι) :
    let F := cross a (a-1) x (u ∩ v) (univ \ (u ∪ v))
    risePair a x u i j * fallPair a (shift a x u) v i j =
      fixed a x (u \ v) (v \ u) i j * (F i j * F j i) := by
  by_cases hi : i ∈ u <;> by_cases hj : j ∈ u <;>
    by_cases ki : i ∈ v <;> by_cases kj : j ∈ v <;>
    simp [risePair, fallPair, fixed, cross, shift, hi, hj, ki, kj, plus_f,
      add_sub_add_right_eq_sub]
  ring_nf
  simp

set_option maxHeartbeats 600000 in
private theorem downThenUp (a : K) (x : ι → K) (u v : Finset ι) (i j : ι) :
    let F := cross (-a) (a-1) x (u ∩ v) (univ \ (u ∪ v))
    fallPair a x v i j * risePair a (shift (-a) x v) u i j =
      fixed a x (u \ v) (v \ u) i j * (F i j * F j i) := by
  have he (y z : K) : f a (a-1) (y-(z+ -a)) = f a (a-1) (z-y) := by
    rw [show y-(z+ -a) = y+a-z by ring, plus_f]
  by_cases hi : i ∈ u <;> by_cases hj : j ∈ u <;>
    by_cases ki : i ∈ v <;> by_cases kj : j ∈ v <;>
    simp [risePair, fallPair, fixed, cross, shift, hi, hj, ki, kj, minus_f,
      add_sub_add_right_eq_sub, he]

omit [Fintype ι] in
theorem unary_up (a : K) (x : ι → K) (u v : Finset ι) :
    unary (a-1) (a-1) (shift a x u) v =
    unary (a-1) (a-1) x (v \ u) * unary (a-1) (-1) x (u ∩ v) := by
  have hv : v \ u = v \ (u ∩ v) := by ext; simp
  have he := prod_sdiff (f := fun i => base (a-1) (a-1) (shift a x u i))
    (show u ∩ v ⊆ v from inter_subset_right)
  unfold unary
  rw [← he, ← hv]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    simp [shift, (mem_sdiff.mp hi).2]
  · refine prod_congr rfl fun i hi => ?_
    simp only [shift, (mem_inter.mp hi).1, ↓reduceIte, base]
    ring

omit [Fintype ι] in
theorem unary_down (a : K) (x : ι → K) (u v : Finset ι) :
    unary (a-1) (a-1) x v =
    unary (a-1) (a-1) x (v \ u) * unary (a-1) (a-1) x (u ∩ v) := by
  have hv : v \ u = v \ (u ∩ v) := by ext; simp
  rw [hv]
  exact (prod_sdiff inter_subset_right).symm

variable [DecidableEq K]

theorem weight_image (c d b : K) (x : ι → K) (hx : Function.Injective x)
    (s t : Finset ι) :
    weight c d b (s.image x) (t.image x) =
    unary d b x s * ∏ i, ∏ j, cross c d x s t i j := by
  have eq (i : ι) (hi : i ∈ s) :
      (∏ j, cross c d x s t i j) = block (-c) d (t.image x) (x i) := by
    unfold block
    rw [prod_image hx.injOn]
    simp only [cross, hi, true_and, ← prod_filter, filter_mem_eq_inter, univ_inter]
    refine prod_congr rfl fun j _ => ?_
    rw [show x i-x j = -(x j-x i) by ring, flip_f]
  have es : (∏ i ∈ s, ∏ j, cross c d x s t i j) = ∏ i, ∏ j, cross c d x s t i j := by
    apply prod_subset (subset_univ _)
    intro i _ hi
    simp [cross, hi]
  unfold weight unary
  rw [prod_image hx.injOn, ← es, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => by rw [eq i hi]; rfl

theorem up_path (a : K) (x : ι → K) (hx : Function.Injective x) (u v : Finset ι) :
    rise a x u * fall a (shift a x u) v =
    (fall a x (v \ u) * rise a (shift (-a) x (v \ u)) (u \ v)) *
      weight a (a-1) (-1) ((u ∩ v).image x) ((univ \ (u ∪ v)).image x) := by
  let F := cross a (a-1) x (u ∩ v) (univ \ (u ∪ v))
  have hd : ∀ i, F i i = 1 := by
    intro i; unfold F cross
    split
    · rename_i h; simp at h; tauto
    · rfl
  have hp := funext (fun i => funext (fun j => upThenDown a x u v i j))
  unfold rise fall
  rw [unary_up, weight_image _ _ _ _ hx, mul_left_comm, ← tri_mul, hp,
    tri_mul, tri_both F hd]
  unfold fixed
  rw [tri_mul]
  ring

theorem down_path (a : K) (x : ι → K) (hx : Function.Injective x) (u v : Finset ι) :
    fall a x v * rise a (shift (-a) x v) u =
    (fall a x (v \ u) * rise a (shift (-a) x (v \ u)) (u \ v)) *
      weight (-a) (a-1) (a-1) ((u ∩ v).image x) ((univ \ (u ∪ v)).image x) := by
  let F := cross (-a) (a-1) x (u ∩ v) (univ \ (u ∪ v))
  have hd : ∀ i, F i i = 1 := by
    intro i; unfold F cross
    split
    · rename_i h; simp at h; tauto
    · rfl
  have hp := funext (fun i => funext (fun j => downThenUp a x u v i j))
  unfold rise fall
  rw [unary_down a x u v, weight_image _ _ _ _ hx, mul_assoc, ← tri_mul, hp,
    tri_mul, tri_both F hd]
  unfold fixed
  rw [tri_mul]
  ring

end StanleyJackNearPieri.Exchange
