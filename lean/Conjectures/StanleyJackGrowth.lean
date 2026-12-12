import Conjectures.StanleyJackSmall
import Mathlib.FieldTheory.RatFunc.Degree

/-! Degree at infinity, needed when reflecting a positive polynomial.
Each vertical edge is bounded at infinity, even when either factor
in the denominator of a pair interaction has degree zero. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

def Grows (n : ℕ) (u : Q) := u.intDegree ≤ (n:ℤ)

namespace Grows
open RatFunc
variable {u v : Q} {a b : ℕ}

theorem zero (n : ℕ) : Grows n 0 := by simp [Grows,intDegree_zero]
theorem one (n : ℕ) : Grows n 1 := by simp [Grows,intDegree_one]

theorem mono (h : Grows a u) (ht : a ≤ b) : Grows b u :=
  le_trans h (by exact_mod_cast ht)

theorem mul (h : Grows a u) (k : Grows b v) : Grows (a+b) (u*v) := by
  by_cases hu : u = 0
  · rw [hu,zero_mul]; exact zero _
  by_cases hv : v = 0
  · rw [hv,mul_zero]; exact zero _
  rw [Grows,intDegree_mul hu hv,Nat.cast_add]
  exact add_le_add h k

theorem add (h : Grows a u) (k : Grows a v) : Grows a (u+v) := by
  by_cases hu : u+v = 0
  · rw [hu]; exact zero _
  by_cases hv : v = 0
  · rw [hv,add_zero]; exact h
  exact (intDegree_add_le hv hu).trans (max_le h k)

theorem sub (h : Grows a u) (k : Grows a v) : Grows a (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add (by rw [Grows,intDegree_neg]; exact k)

theorem nat (n i : ℕ) : Grows n (i:Q) := by
  induction i with
  | zero => rw [Nat.cast_zero]; exact zero n
  | succ i ih => rw [Nat.cast_succ]; exact ih.add (one _)

theorem alpha : Grows 1 α := by simp [Grows,α,intDegree_X]

theorem linear (i j : ℕ) : Grows 1 (lin i j) :=
  (alpha.mul (nat 0 i)).add (nat 1 j)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Q}
    (h : ∀ i ∈ s, Grows a (f i)) : Grows a (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | insert x t hx ih =>
    rw [sum_insert hx]
    exact (h x (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod {ι : Type*} {s : Finset ι} {f : ι → Q} {n : ι → ℕ}
    (h : ∀ i ∈ s, Grows (n i) (f i)) : Grows (∑ i ∈ s, n i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one _
  | insert x t hx ih =>
    rw [sum_insert hx,prod_insert hx]
    exact (h x (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem fixed {ι : Type*} {s : Finset ι} {f : ι → Q}
    (h : ∀ i ∈ s, Grows 0 (f i)) : Grows 0 (∏ i ∈ s, f i) := by
  simpa only [sum_const_zero] using prod (s := s) (n := fun _ => 0) h

theorem hooks (p : Rows N) : Grows (boxes p) (H p) ∧ Grows (boxes p) (H' p) := by
  have hw (m : ℕ) (F : ℕ → Q) (h : ∀ i, Grows 1 (F i)) :
      Grows m (∏ i ∈ range m, F i) := by
    simpa using prod (s := range m) (n := fun _ => 1) (f := F) (fun i _ => h i)
  unfold boxes H H'
  constructor <;> refine prod (n := p) (fun i _ => hw _ _ (fun j => linear _ _))

theorem pair (p : Rows N) (i j : Fin N) :
    Grows 0 (f α (α-1) (pos p j-pos p i)) := by
  let x := pos p j-pos p i
  have hw : ∃ P : Polynomial ℚ, x = algebraMap (Polynomial ℚ) Q P := by
    refine ⟨(Polynomial.X * (p j:Polynomial ℚ)+(j.val:Polynomial ℚ)) -
      (Polynomial.X * (p i:Polynomial ℚ)+(i.val:Polynomial ℚ)),?_⟩
    simp [x,pos,lin,α]
  obtain ⟨P,hP⟩ := hw
  have hp : 0 ≤ x.intDegree := by rw [hP,intDegree_polynomial]; exact Int.natCast_nonneg _
  have hq : 0 ≤ (x-α).intDegree := by
    rw [show x-α = algebraMap (Polynomial ℚ) Q (P-Polynomial.X) by
      rw [map_sub,algebraMap_X,← hP]; rfl,intDegree_polynomial]
    exact Int.natCast_nonneg _
  have hh : (x+ -(x-α)) ≠ 0 := by
    rw [show x+ -(x-α) = α by ring]
    exact alpha_generic.nonzero
  by_cases hz : x-α = 0
  · change Grows 0 (1 + (α-1)/(x*(x-α)))
    rw [hz,mul_zero,div_zero,add_zero]; exact one _
  have he := intDegree_add_le (neg_ne_zero.mpr hz) hh
  rw [show x+ -(x-α) = α by ring,intDegree_neg,show α.intDegree = 1 from intDegree_X] at he
  unfold f
  refine (one _).add ?_
  change Grows 0 ((α-1)/(x*(x-α)))
  by_cases h : x*(x-α) = 0
  · rw [h,div_zero]; exact zero _
  have ht := alpha.sub (one 1)
  unfold Grows at ht ⊢
  rw [intDegree_div (sub_ne_zero.mpr alpha_generic.ne_one) h,
    intDegree_mul (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2]
  omega

theorem edge (p : Rows N) (s : Finset (Fin N)) : Grows 0 (U p s) := by
  unfold U rise tri risePair
  refine fixed fun i _ => fixed fun j _ => ?_
  split
  · split
    · exact pair p i j
    · exact one _
  · exact one _

theorem strips (p q : Rows N) (i : ℕ) : Grows 0 (strip p q i) := by
  refine sum fun s _ => ?_
  split
  · exact edge ..
  · exact zero _

theorem twice (p q : Rows N) (i : ℕ) : Grows 0 (two p q i) := by
  refine sum fun s _ => ?_
  split
  · exact (strips ..).mul (edge ..)
  · exact zero _

end Grows

theorem degree_bound (r n : ℕ) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N) :
    Grows (2*(r+2+n)) (coefficient r n p q) := by
  rw [coefficient,near_pieri _ _ hp hq hn]
  have hl := ((Grows.alpha.add (Grows.nat 1 r)).add (Grows.one 1)).mul (Grows.twice p q (r+1))
  have hr := ((Grows.nat 0 (r+2)).mul Grows.alpha).mul (Grows.strips p q (r+2))
  push_cast at hr
  have hb := (((Grows.nat 0 (Nat.factorial r)).mul (Grows.hooks p).1).mul
    (Grows.hooks q).2).mul (hl.sub hr)
  exact hb.mono (by rw [(mem_shapes.mp hp).2,(mem_shapes.mp hq).2]; omega)

end
end StanleyJackNearPieri.Exchange
