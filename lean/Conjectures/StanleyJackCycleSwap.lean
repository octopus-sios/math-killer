import Conjectures.StanleyJackMass

/-!
# The power-sum Fock calculation

In coordinates divided by the elementary coefficient, adding a
partition of i (measure Mₐ) and deleting a labelled submultiset of
weight j obey exactly the vertical edge commutation rule.
-/

namespace StanleyJackNearPieri.Power
open Finset
variable {R : Type*} [Field R]

def addCycles (a : R) (n : ℕ) (g : Cycles → R) (s : Cycles) :=
  avg a n (fun u => g (u+s))

def cut (n : ℕ) (g : Cycles → R) (s : Cycles) :=
  part n (fun _ v => g v) s

theorem avg_sum {ι : Type*} (a : R) (n : ℕ) (t : Finset ι) (G : ι → Cycles → R) :
    avg a n (fun u => ∑ i ∈ t, G i u) = ∑ i ∈ t, avg a n (G i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_congr (a : R) (n : ℕ) {G H : Cycles → R}
    (h : ∀ p : Nat.Partition n, G p.parts = H p.parts) :
    avg a n G = avg a n H :=
  sum_congr rfl fun p _ => by rw [h p]

theorem avg_const (a : R) (n : ℕ) (w : R) :
    avg a n (fun _ => w) = mass a n * w := (sum_mul ..).symm

theorem cut_sum {ι : Type*} (t : Finset ι) (n : ℕ) (s : Cycles) (g : ι → Cycles → R) :
    cut n (fun u => ∑ i ∈ t, g i u) s = ∑ i ∈ t, cut n (g i) s := by
  unfold cut part
  rw [← splits_sum s t (fun i => select n (fun _ v => g i v))]
  refine splits_congr s fun u v _ => ?_
  by_cases h : u.sum = n <;> simp [select,h]

theorem cut_scale (n : ℕ) (s : Cycles) (g : Cycles → R) (w : R) :
    cut n (fun u => w * g u) s = w * cut n g s := by
  unfold cut part
  rw [← splits_mul]
  refine splits_congr s fun u v _ => ?_
  by_cases h : u.sum = n <;> simp [select,h]

private theorem split_join (t s : Cycles) (g : Cycles → Cycles → R) :
    splits (t+s) g = splits t (fun u v =>
      splits s (fun w z => g (u+w) (v+z))) := by
  simp only [splits, Multiset.antidiagonal_add, Multiset.map_bind,
    Multiset.sum_bind, Multiset.map_map, Function.comp_def]

private theorem cut_join (n j : ℕ) (t s : Cycles) (ht : t.sum = n) (g : Cycles → R) :
    cut j g (t+s) =
      ∑ i ∈ range (min n j+1),
        part i (fun _ v => cut (j-i) (fun z => g (v+z)) s) t := by
  unfold cut part
  rw [split_join, ← splits_sum t (range (min n j+1)) (fun i =>
    select i (fun _ v => splits s (select (j-i) (fun _ z => g (v+z)))))]
  refine splits_congr t fun u v he => ?_
  have hu : u.sum+v.sum = n := by rw [← Multiset.sum_add, he, ht]
  by_cases h : u.sum ≤ j
  · rw [sum_eq_single u.sum]
    · rw [show select u.sum (fun _ v => splits s
          (select (j-u.sum) (fun _ z => g (v+z)))) u v =
        splits s (select (j-u.sum) (fun _ z => g (v+z))) by simp [select]]
      refine splits_congr s fun w z _ => ?_
      simp only [select, Multiset.sum_add, show u.sum+w.sum=j ↔ w.sum=j-u.sum by omega]
    · intro i _ hi
      simp [select,Ne.symm hi]
    · intro hh; exact (hh (mem_range.mpr (by omega))).elim
  · have hz : (fun w z : Cycles => select j (fun _ v => g v) (u+w) (v+z)) =
        fun _ _ => (0:R) := by
      funext w z
      simp [select, Multiset.sum_add, show u.sum+w.sum ≠ j by omega]
    rw [hz, sum_eq_zero]
    · simp [splits]
    · intro i hi
      have := mem_range.mp hi
      simp [select,show u.sum ≠ i by omega]

theorem cycle_exchange [CharZero R] (a : R) (n j : ℕ) (g : Cycles → R) (s : Cycles) :
    addCycles a n (cut j g) s =
      ∑ i ∈ range (min n j+1), mass a i * cut (j-i) (addCycles a (n-i) g) s := by
  let G (i : ℕ) (v : Cycles) := cut (j-i) (fun z => g (v+z)) s
  calc
    _ = avg a n (fun t => ∑ i ∈ range (min n j+1), part i (fun _ => G i) t) :=
      avg_congr a n fun p => cut_join n j p.parts s p.parts_sum g
    _ = _ := by
      rw [avg_sum a n _ (fun i => part i (fun _ => G i))]
      refine sum_congr rfl fun i hi => ?_
      have ht := mem_range.mp hi
      rw [mass_split a n i (by omega), avg_const]
      unfold G addCycles avg
      rw [cut_sum]
      simp_rw [cut_scale]

end StanleyJackNearPieri.Power
