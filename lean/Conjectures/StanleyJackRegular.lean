import Conjectures.StanleyJackBands

/-! Regular specialization at one, with a nonvanishing denominator witness.
In particular we never evaluate an individual singular factor f(1) of a forbidden edge. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

abbrev castPoly : Polynomial ℚ →+* Q := (algebraMap (Polynomial ℚ) Q)

def AtOne (u : Q) (v : ℚ) : Prop :=
  ∃ A B : Polynomial ℚ, B.eval 1 ≠ 0 ∧ u * castPoly B = castPoly A ∧ v * B.eval 1 = A.eval 1

namespace AtOne

variable {u v : Q} {a b : ℚ}

theorem unique (h : AtOne u a) (k : AtOne u b) : a = b := by
  obtain ⟨A,B,hB,hx,hy⟩ := h
  obtain ⟨C,D,hD,hu,hv⟩ := k
  have he : A*D=C*B := by
    apply RatFunc.algebraMap_injective
    change castPoly _ = castPoly _
    rw [map_mul,map_mul,← hx,← hu,mul_right_comm]
  have hw := congrArg (Polynomial.eval (1:ℚ)) he
  rw [Polynomial.eval_mul,Polynomial.eval_mul,← hy,← hv] at hw
  apply mul_right_cancel₀ (mul_ne_zero hB hD)
  rw [← mul_assoc,hw]
  ring

theorem poly (f : Polynomial ℚ) : AtOne (castPoly f) (f.eval 1) :=
  ⟨f,1,by simp,by simp,by simp⟩

theorem one : AtOne 1 1 := by simpa using poly 1
theorem zero : AtOne 0 0 := by simpa using poly 0
theorem nat (n : ℕ) : AtOne n n := by simpa using poly (n:Polynomial ℚ)
theorem alpha : AtOne α 1 := by
  simpa only [castPoly,RatFunc.algebraMap_X,Polynomial.eval_X,α] using poly Polynomial.X

theorem mul (h : AtOne u a) (k : AtOne v b) : AtOne (u*v) (a*b) := by
  obtain ⟨A,B,hB,hx,hy⟩ := h
  obtain ⟨C,D,hD,hu,hv⟩ := k
  refine ⟨A*C,B*D,by rw [Polynomial.eval_mul]; exact mul_ne_zero hB hD,?_,?_⟩
  · rw [map_mul,map_mul,← hx,← hu]; ring
  · rw [Polynomial.eval_mul,Polynomial.eval_mul,← hy,← hv]; ring

theorem add (h : AtOne u a) (k : AtOne v b) : AtOne (u+v) (a+b) := by
  obtain ⟨A,B,hB,hx,hy⟩ := h
  obtain ⟨C,D,hD,hu,hv⟩ := k
  refine ⟨A*D+C*B,B*D,by rw [Polynomial.eval_mul]; exact mul_ne_zero hB hD,?_,?_⟩
  · simp only [map_add,map_mul,← hx,← hu]; ring
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,← hy,← hv]; ring

theorem neg (h : AtOne u a) : AtOne (-u) (-a) := by
  obtain ⟨A,B,hB,hx,hy⟩ := h
  exact ⟨-A,B,hB,by rw [map_neg,neg_mul,hx],by rw [Polynomial.eval_neg,neg_mul,hy]⟩

theorem sub (h : AtOne u a) (k : AtOne v b) : AtOne (u-v) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem inv (h : AtOne u a) (ha : a ≠ 0) : AtOne u⁻¹ a⁻¹ := by
  have hn : u ≠ 0 := fun he => ha ((he ▸ h : AtOne 0 a).unique zero)
  obtain ⟨A,B,hB,hx,hy⟩ := h
  exact ⟨B,A,by rw [← hy]; exact mul_ne_zero ha hB,
    by rw [← hx,inv_mul_cancel_left₀ hn],by rw [← hy,inv_mul_cancel_left₀ ha]⟩

theorem div (h : AtOne u a) (k : AtOne v b) (hb : b ≠ 0) : AtOne (u/v) (a/b) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv hb)

theorem prod {ι : Type*} {s : Finset ι} {f : ι → Q} {g : ι → ℚ}
    (h : ∀ i ∈ s, AtOne (f i) (g i)) : AtOne (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Q} {g : ι → ℚ}
    (h : ∀ i ∈ s, AtOne (f i) (g i)) : AtOne (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem all_one {ι : Type*} {s : Finset ι} {f : ι → Q}
    (h : ∀ i ∈ s, AtOne (f i) 1) : AtOne (∏ i ∈ s, f i) 1 := by
  simpa only [prod_const_one] using prod (s := s) (g := fun _ => 1) h

theorem linear (i j : ℕ) : AtOne (lin i j) (i+j) := by
  simpa only [one_mul,lin] using (alpha.mul (nat i)).add (nat j)

theorem row (p : Rows N) (i : Fin N) : AtOne (rowHooks p i) 1 := by
  refine all_one fun r _ => ?_
  rw [cell_eq]
  generalize leg p i _ = k
  have hn : (r:ℚ)+(↑(k+1:ℕ):ℚ) ≠ 0 := by exact_mod_cast (show r+(k+1) ≠ 0 by omega)
  have he := (linear (r+1) k).div (linear r (k+1)) hn
  rwa [show ((↑(r+1:ℕ):ℚ)+k) = r+(↑(k+1:ℕ):ℚ) by push_cast; ring,div_self hn] at he

theorem up {p : Rows N} {s : Finset (Fin N)} (h : Band p s) : AtOne (U p s) 1 := by
  rw [up_hooks p s h.old h.new]
  refine all_one fun i _ => ?_
  split
  · exact one
  · simpa only [div_one] using (row p i).div (row (addBoxes p s) i) one_ne_zero

end AtOne

end
end StanleyJackNearPieri.Exchange
