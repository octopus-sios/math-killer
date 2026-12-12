import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite partial fractions for the two-step Pieri kernel

The proof is pointwise over a field. In particular we need neither
generic auxiliary indeterminates nor an argument by continuity to
specialize it to row coordinates of partitions.
-/

namespace StanleyJackNearPieri.Exchange

open Finset
variable {K : Type*} [Field K] [DecidableEq K]

/-- At c=α and d=α−1 this is (t−1)(t+1−α)/(t(t−α)). -/
def f (c d t : K) := 1+d/(t*(t-c))
def base (d b x : K) := 1+d/(x-b)
def pole (u b x : K) := u/(x-b)
def avoid (c : K) (s : Finset K) (x : K) := ∀ y ∈ s, x ≠ y ∧ x ≠ y+c
def sep (c : K) (s : Finset K) := ∀ y ∈ s, ∀ z ∈ s, y ≠ z+c

def block (c d : K) (s : Finset K) (x : K) :=
  ∏ y ∈ s, f c d (x-y)

omit [DecidableEq K] in
theorem reflect_f (c d t : K) : f c d (c-t) = f c d t := by
  unfold f
  rw [show (c-t)*(c-t-c) = t*(t-c) by ring]

omit [DecidableEq K] in
theorem flip_f (c d t : K) : f (-c) d (-t) = f c d t := by
  unfold f
  rw [show (-t)*(-t - -c) = t*(t-c) by ring]

omit [DecidableEq K] in
theorem split_f (c d x y : K) (hc : c ≠ 0) (h : x ≠ y) (h' : x ≠ y+c) :
    f c d (x-y) = 1 + pole (-(d/c)) y x + pole (d/c) (y+c) x := by
  have hx := sub_ne_zero.mpr h
  have hz := sub_ne_zero.mpr h'
  unfold f pole
  rw [sub_sub]
  field_simp
  ring

omit [DecidableEq K] in
private theorem pole_pair (u v b y x : K) (h : x ≠ b) (hy : x ≠ y) (hb : b ≠ y) :
    pole u b x * pole v y x =
      pole u b x * pole v y b + pole v y x * pole u b y := by
  have h₁ := sub_ne_zero.mpr h
  have h₂ := sub_ne_zero.mpr hy
  have h₃ := sub_ne_zero.mpr hb
  unfold pole
  rw [show y-b = -(b-y) by ring, div_neg_eq_neg_div]
  field_simp
  ring

def residueSum (c d : K) (s : Finset K) (x : K) (g : K → K) :=
  ∑ y ∈ s, (pole (-(d/c)) y x * block c d (s.erase y) y * g y +
    pole (d/c) (y+c) x * block c d (s.erase y) (y+c) * g (y+c))

private theorem scale_poles (c d : K) (s : Finset K) (x b u : K)
    (hx : avoid c s x) (hb : avoid c s b) (hn : x ≠ b)
    (px : block c d s x = 1 + residueSum c d s x (fun _ => 1))
    (pb : block c d s b = 1 + residueSum c d s b (fun _ => 1)) :
    pole u b x * block c d s x = pole u b x * block c d s b +
      residueSum c d s x (pole u b) := by
  rw [px, pb, mul_add, mul_add, mul_one, add_assoc]
  congr 1
  unfold residueSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  simp only [mul_one, mul_add, ← mul_assoc, pole_pair u _ b y x hn (hx y hy).1 (hb y hy).1,
    pole_pair u _ b (y+c) x hn (hx y hy).2 (hb y hy).2]
  ring

private theorem insert_poles (c d : K) (s : Finset K) (x t : K)
    (hc : c ≠ 0) (ht : t ∉ s)
    (hx : avoid c s x) (h₁ : avoid c s t) (h₂ : avoid c s (t+c))
    (hne : x ≠ t) (hne' : x ≠ t+c)
    (ih : ∀ z, avoid c s z → block c d s z = 1 + residueSum c d s z (fun _ => 1)) :
    block c d (insert t s) x = 1 + residueSum c d (insert t s) x (fun _ => 1) := by
  have h₃ := scale_poles c d s x t (-(d/c)) hx h₁ hne (ih x hx) (ih t h₁)
  have h₄ := scale_poles c d s x (t+c) (d/c) hx h₂ hne' (ih x hx) (ih (t+c) h₂)
  have ext : block c d (insert t s) x = f c d (x-t)*block c d s x :=
    prod_insert ht
  rw [ext, split_f c d x t hc hne hne', add_mul, add_mul, one_mul, h₃, h₄, ih x hx]
  unfold residueSum
  rw [sum_insert ht, erase_insert ht]
  simp only [mul_one]
  conv_rhs => rw [add_assoc]
  have tails :
      residueSum c d s x (fun _ => 1) + residueSum c d s x (pole (-(d/c)) t) +
        residueSum c d s x (pole (d/c) (t+c)) =
        ∑ y ∈ s, (pole (-(d/c)) y x * block c d ((insert t s).erase y) y +
          pole (d/c) (y+c) x * block c d ((insert t s).erase y) (y+c)) := by
    unfold residueSum
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    have hyt : y ≠ t := by rintro rfl; exact ht hy
    have hg : t ∉ s.erase y := fun h => ht (mem_of_mem_erase h)
    have htc : y+c ≠ t+c := fun h => hyt (add_right_cancel h)
    rw [erase_insert_of_ne hyt.symm]
    unfold block
    rw [prod_insert hg, prod_insert hg,
      split_f c d y t hc hyt (Ne.symm (h₂ y hy).1),
      split_f c d (y+c) t hc (Ne.symm (h₁ y hy).2) htc]
    ring
  unfold residueSum at tails
  simp only [mul_one] at tails
  rw [← tails]
  ring

theorem block_expand (c d : K) (hc : c ≠ 0) (s : Finset K) (hs : sep c s)
    (x : K) (hx : avoid c s x) :
    block c d s x = 1 + residueSum c d s x (fun _ => 1) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [block, residueSum]
  | @insert t s ht ih =>
    have h := hx t (mem_insert_self ..)
    apply insert_poles c d s x t hc ht (fun y hy => hx y (mem_insert_of_mem hy)) _ _ h.1 h.2
    · exact ih (fun y hy z hz => hs y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
    · intro y hy
      exact ⟨fun he => ht (he.symm ▸ hy), hs t (mem_insert_self ..) y (mem_insert_of_mem hy)⟩
    · intro y hy
      exact ⟨Ne.symm (hs y (mem_insert_of_mem hy) t (mem_insert_self ..)),
        fun he => ht ((add_right_cancel he).symm ▸ hy)⟩

theorem base_expand (c d : K) (hc : c ≠ 0) (s : Finset K) (hs : sep c s)
    (x b : K) (hx : avoid c s x) (hb : avoid c s b) (hn : x ≠ b) :
    base d b x * block c d s x = 1 + pole d b x * block c d s b +
      residueSum c d s x (base d b) := by
  have px := block_expand c d hc s hs x hx
  have pb := block_expand c d hc s hs b hb
  have step := scale_poles c d s x b d hx hb hn px pb
  have he : residueSum c d s x (base d b) =
      residueSum c d s x (fun _ => 1) + residueSum c d s x (pole d b) := by
    unfold residueSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold base pole
    ring
  change (1+pole d b x)*_ = _
  rw [he, add_mul, one_mul, step, px]
  ring

end StanleyJackNearPieri.Exchange
