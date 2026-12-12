import Conjectures.StanleyJackPower
import Mathlib.Data.Multiset.Antidiagonal

/-!
# Splitting the power-sum measure

Write Mₐ(s)=a^ℓ(s)/z(s). The antidiagonal of a multiset splits
*labelled occurrences* to the two sides. After weighting with Mₐ and
fixing the two degrees, these sides have exactly the product measure.
We prove the identity by marking a part on the first side, not by
assuming a Cauchy identity for a Jack basis.
-/

namespace StanleyJackNearPieri.Power

open Finset
abbrev Cycles := Multiset ℕ
variable {R : Type*} [Field R]

def avg (a : R) (n : ℕ) (g : Cycles → R) :=
  ∑ p : Nat.Partition n, massAt a p * g p.parts

def splits (s : Cycles) (g : Cycles → Cycles → R) :=
  (s.antidiagonal.map (fun uv => g uv.1 uv.2)).sum

theorem splits_cons (s : Cycles) (i : ℕ) (g : Cycles → Cycles → R) :
    splits (i ::ₘ s) g =
      splits s (fun u v => g u (i ::ₘ v)) +
      splits s (fun u v => g (i ::ₘ u) v) := by
  simp [splits, Multiset.antidiagonal_cons, Multiset.map_map]

theorem splits_add (s : Cycles) (g h : Cycles → Cycles → R) :
    splits s (fun u v => g u v + h u v) = splits s g + splits s h :=
  Multiset.sum_map_add

theorem splits_mul (s : Cycles) (x : R) (g : Cycles → Cycles → R) :
    splits s (fun u v => x * g u v) = x * splits s g := Multiset.sum_map_mul_left

theorem splits_congr (s : Cycles) {g h : Cycles → Cycles → R}
    (he : ∀ u v, u+v=s → g u v = h u v) : splits s g = splits s h := by
  unfold splits
  congr 1
  apply Multiset.map_congr rfl
  intro t ht
  exact he _ _ (Multiset.mem_antidiagonal.mp ht)

theorem splits_sum {ι : Type*} (s : Cycles) (t : Finset ι) (g : ι → Cycles → Cycles → R) :
    splits s (fun u v => ∑ i ∈ t, g i u v) = ∑ i ∈ t, splits s (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [splits]
  | insert i t hi ih =>
    simp only [sum_insert hi]
    rw [splits_add, ih]

/-- First choose a splitting and mark one j on the left. Equivalently
mark the j first, then split the rest and return the j to the left. -/
theorem mark_split (s : Cycles) (j : ℕ) (g : Cycles → Cycles → R) :
    splits s (fun u v => (u.count j : R) * g u v) =
      (s.count j : R) * splits (s.erase j) (fun u v => g (j ::ₘ u) v) := by
  induction s using Multiset.induction_on generalizing g with
  | empty => simp [splits]
  | cons i s ih =>
    rw [splits_cons]
    by_cases h : j = i
    · subst i
      rw [Multiset.erase_cons_head, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
      have h₁ := ih (fun u v => g u (j ::ₘ v))
      have h₂ := ih (fun u v => g (j ::ₘ u) v)
      simp only [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [splits_add, h₁, h₂]
      by_cases hj : j ∈ s
      · have he := splits_cons (s.erase j) j (fun u v => g (j ::ₘ u) v)
        rw [Multiset.cons_erase hj] at he
        rw [he]; ring
      · simp [Multiset.count_eq_zero.mpr hj]
    · simp only [Multiset.count_cons_of_ne h, Multiset.erase_cons_tail s (Ne.symm h), splits_cons]
      rw [ih (fun u v => g u (i ::ₘ v)), ih (fun u v => g (i ::ₘ u) v), mul_add]
      simp only [Multiset.cons_swap i j]

private theorem weighted_degree (s : Cycles) :
    (s.sum : R) = ∑ i ∈ range s.sum, (s.count (i+1) : R) * ((i+1 : ℕ) : R) := by
  have hs : s.toFinset ⊆ range (s.sum+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp hi)))
  have he := sum_multiset_count_of_subset s _ hs
  rw [sum_range_succ'] at he
  simp only [smul_eq_mul, mul_zero, add_zero] at he
  simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (fun i : ℕ => (i:R)) he

def select (i : ℕ) (g : Cycles → Cycles → R) (u v : Cycles) : R :=
  if u.sum = i then g u v else 0

def part (i : ℕ) (g : Cycles → Cycles → R) (s : Cycles) := splits s (select i g)

private theorem select_zero (s : Cycles) (hs : 0 ∉ s) (g : Cycles → Cycles → R) :
    part 0 g s = g 0 s := by
  induction s using Multiset.induction_on generalizing g with
  | empty => simp [part, splits, select]
  | cons i s ih =>
    have hn : i ≠ 0 := by rintro rfl; exact hs (Multiset.mem_cons_self ..)
    have h : 0 ∉ s := fun h => hs (Multiset.mem_cons_of_mem h)
    unfold part
    rw [splits_cons]
    have hz : splits s (fun u v => select 0 g (i ::ₘ u) v) = 0 := by
      simp [select, hn, splits]
    rw [hz, add_zero]
    exact ih h (fun u v => g u (i ::ₘ v))

private theorem select_degree (s : Cycles) (n : ℕ) (g : Cycles → Cycles → R) :
    (n:R)*part n g s =
      ∑ i ∈ range n, (s.count (i+1):R)*((i+1:ℕ):R) *
        part (n-(i+1)) (fun u v => g ((i+1) ::ₘ u) v) (s.erase (i+1)) := by
  let G (i : ℕ) (u v : Cycles) :=
    ((i+1:ℕ):R)*((u.count (i+1):R)*select n g u v)
  calc
    _ = splits s (fun u v => ∑ i ∈ range n, G i u v) := by
      unfold part
      rw [← splits_mul]
      refine splits_congr _ fun u v _ => ?_
      by_cases h : u.sum = n
      · have he := weighted_degree (R := R) u
        rw [h] at he
        rw [he, sum_mul]
        exact sum_congr rfl fun i _ => by unfold G; ring
      · simp [G, select, h]
    _ = _ := by
      rw [splits_sum]
      refine sum_congr rfl fun i hi => ?_
      unfold G
      rw [splits_mul, mark_split, ← mul_assoc, mul_comm ((i+1:ℕ):R)]
      have ht := mem_range.mp hi
      have hh (u v : Cycles) : select n g ((i+1) ::ₘ u) v =
          select (n-(i+1)) (fun r t => g ((i+1) ::ₘ r) t) u v := by
        simp only [select, Multiset.sum_cons, show i+1+u.sum = n ↔ u.sum = n-(i+1) by omega]
      simp only [hh, part]

variable [CharZero R]

theorem avg_degree (a : R) (n : ℕ) (g : Cycles → R) :
    (n:R)*avg a n g =
      ∑ i ∈ range n, a * avg a (n-(i+1)) (fun s => g ((i+1) ::ₘ s)) := by
  unfold avg
  rw [mul_sum]
  calc
    _ = ∑ p : Nat.Partition n, ∑ i ∈ range n,
        (p.parts.count (i+1):R)*((i+1:ℕ):R)*massAt a p*g p.parts := by
      refine sum_congr rfl fun p _ => ?_
      have he := weighted_degree (R := R) p.parts
      rw [p.parts_sum] at he
      rw [he, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => mark a (i+1) (by omega) (mem_range.mp hi) g

/-- Labelled diagonal splitting, with the size i of the first pile fixed. -/
theorem mass_split (a : R) (n i : ℕ) (hi : i ≤ n) (g : Cycles → Cycles → R) :
    avg a n (part i g) = avg a i (fun u => avg a (n-i) (g u)) := by
  induction i using Nat.strong_induction_on generalizing n g with
  | h i ih =>
    by_cases hz : i = 0
    · subst i
      have he : avg a 0 (fun u => avg a (n-0) (g u)) = avg a n (g 0) := by
        simp [avg, massAt, z]
      rw [he]
      refine sum_congr rfl fun p _ => ?_
      rw [select_zero _ (fun h => (Nat.lt_irrefl 0) (p.parts_pos h))]
    have hn : (i:R) ≠ 0 := by exact_mod_cast hz
    apply mul_left_cancel₀ hn
    rw [avg_degree a i]
    calc
      _ = ∑ p : Nat.Partition n, ∑ j ∈ range i,
          (p.parts.count (j+1):R)*((j+1:ℕ):R)*massAt a p *
          part (i-(j+1)) (fun u v => g ((j+1) ::ₘ u) v) (p.parts.erase (j+1)) := by
        unfold avg
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_left_comm, select_degree, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        have hji := mem_range.mp hj
        let F := part (i-(j+1)) (fun u v => g ((j+1) ::ₘ u) v)
        have he := mark (n := n) a (j+1) (by omega) (by omega) (fun s => F (s.erase (j+1)))
        simp only [Multiset.erase_cons_head] at he
        rw [he]
        change a * avg a (n-(j+1)) F = _
        unfold F
        rw [ih _ (by omega) _ (by omega), show n-(j+1)-(i-(j+1)) = n-i by omega]

end StanleyJackNearPieri.Power
