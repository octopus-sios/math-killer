import Conjectures.GesselZhuang.Elementary

/-!
# Signed labels and the column transform

The alphabet consists of pairs -j,+j for j=1,...,k, with an additional
initial +0 when b=false. The bit s=true denotes a negative letter.
The height of a letter is its unsigned index j, in alphabet order
(not absolute value sorting of the permutation). A tie in the letter
requires a descent for negative letters and an ascent for positive ones.

This computes the numerator from the minimal heights for **one** axis.
No identification with the joint matrix generating function is assumed.
-/

namespace GesselZhuang
open Finset Polynomial
variable {m : ℕ}

namespace Labels

def start (b s : Bool) : ℕ := if b then 1 else s.toNat
def inc (d s t : Bool) : ℕ := if d then (!s).toNat else t.toNat

/-- At equal height, - precedes +. Equal signs mean the same letter. -/
theorem step_iff (d s t : Bool) (x y : ℕ) :
    x + inc d s t ≤ y ↔
      x < y ∨ (x = y ∧ ((s = true ∧ t = false) ∨ (s = t ∧ s = d))) := by
  cases d <;> cases s <;> cases t <;> simp [inc] <;> omega

/-- The minimal final height for the chosen signs. -/
def cost (b : Bool) (a : Word m) (s : Word (m+1)) : ℕ :=
  start b (s 0) + ∑ i : Fin m, inc (a i) (s i.castSucc) (s i.succ)

def Legal (b : Bool) (a : Word m) (s : Word (m+1)) (k : ℕ)
    (x : Fin (m+1) → ℕ) : Prop :=
  start b (s 0) ≤ x 0 ∧
  (∀ i : Fin m, x i.castSucc + inc (a i) (s i.castSucc) (s i.succ) ≤ x i.succ) ∧
  x (Fin.last m) ≤ k

private def levels (b : Bool) (a : Word m) (s : Word (m+1)) (g : Fin (m+1) → ℕ) :
    Fin (m+1) → ℕ :=
  Fin.induction (start b (s 0) + g 0)
    (fun i r => r + inc (a i) (s i.castSucc) (s i.succ) + g i.succ)

private theorem levels_zero (b : Bool) (a : Word m) (s : Word (m+1)) (g : Fin (m+1) → ℕ) :
    levels b a s g 0 = start b (s 0) + g 0 := by simp [levels]

private theorem levels_succ (b : Bool) (a : Word m) (s : Word (m+1)) (g : Fin (m+1) → ℕ)
    (i : Fin m) : levels b a s g i.succ =
      levels b a s g i.castSucc + inc (a i) (s i.castSucc) (s i.succ) + g i.succ := by
  simp [levels]

private theorem telescope {n : ℕ} (x : Fin (n+1) → ℕ) (d : Fin n → ℕ)
    (h : ∀ i, x i.succ = x i.castSucc + d i) :
    x (Fin.last n) = x 0 + ∑ i, d i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have e := ih (fun i => x i.succ) (fun i => d i.succ)
      (fun i => by simpa [Fin.castSucc_succ] using h i.succ)
    change x (Fin.last n).succ = _
    rw [e, h 0]
    simp [add_assoc]

private theorem levels_last (b : Bool) (a : Word m) (s : Word (m+1)) (g : Fin (m+1) → ℕ) :
    levels b a s g (Fin.last m) = cost b a s + ∑ i, g i := by
  rw [telescope (levels b a s g) (fun i => inc (a i) (s i.castSucc) (s i.succ) + g i.succ)
    (by intro i; rw [levels_succ, add_assoc]), levels_zero, Finset.sum_add_distrib, cost]
  rw [Fin.sum_univ_succ g]
  omega

private def gaps (b : Bool) (a : Word m) (s : Word (m+1)) (x : Fin (m+1) → ℕ) :
    Fin (m+1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) (x 0 - start b (s 0))
    (fun i => x i.succ - (x i.castSucc + inc (a i) (s i.castSucc) (s i.succ)))

private theorem rebuild {b : Bool} {a : Word m} {s : Word (m+1)} {k : ℕ}
    {x : Fin (m+1) → ℕ} (h : Legal b a s k x) :
    levels b a s (gaps b a s x) = x := by
  funext i
  induction i using Fin.induction with
  | zero => rw [levels_zero]; simp [gaps, Nat.add_sub_of_le h.1]
  | succ i ih =>
    rw [levels_succ, ih]
    simp [gaps, Nat.add_sub_of_le (h.2.1 i)]

/-- Parametrize all compatible assignments by arbitrary nonnegative
increments with sum at most k minus the cost. The unspent amount is
the final gap after the last letter. -/
def gapEquiv (b : Bool) (a : Word m) (s : Word (m+1)) (k : ℕ) :
    {x // Legal b a s k x} ≃ {g : Fin (m+1) → ℕ // cost b a s + ∑ i, g i ≤ k} where
  toFun x := ⟨gaps b a s x.val, by
    rw [← levels_last, rebuild x.property]
    exact x.property.2.2⟩
  invFun g := ⟨levels b a s g.val, by
    refine ⟨by rw [levels_zero]; omega, fun i => ?_, ?_⟩
    · rw [levels_succ]; omega
    · rw [levels_last]; exact g.property⟩
  left_inv x := Subtype.ext (rebuild x.property)
  right_inv g := by
    apply Subtype.ext
    funext i
    change gaps b a s (levels b a s g.val) i = g.val i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [gaps, levels_zero]
    · simp [gaps, levels_succ]

noncomputable def numerator (b : Bool) (a : Word m) : ℝ[X] :=
  ∑ s : Word (m+1), X ^ cost b a s

private def fee (b c s : Bool) : ℕ :=
  if c then (if b then (!s).toNat else 0) else start b s

private theorem cost_cons (b c s : Bool) (a : Word m) (u : Word (m+1)) :
    cost b (Fin.cons (α := fun _ => Bool) c a) (Fin.cons (α := fun _ => Bool) s u) =
      fee b c s + cost c a u := by
  unfold cost
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_succ]
  cases b <;> cases c <;> cases s <;> simp [fee, inc, start]

private theorem numerator_step (b c : Bool) (a : Word m) :
    numerator b (Fin.cons (α := fun _ => Bool) c a) =
      (X ^ fee b c true + X ^ fee b c false) * numerator c a := by
  let e : (Bool × Word (m+1)) ≃ Word (m+2) := Fin.consEquiv (fun _ => Bool)
  unfold numerator
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  change X ^ cost b (Fin.cons (α := fun _ => Bool) c a) (Fin.cons (α := fun _ => Bool) true u) +
    X ^ cost b (Fin.cons (α := fun _ => Bool) c a) (Fin.cons (α := fun _ => Bool) false u) = _
  rw [cost_cons, cost_cons, pow_add, pow_add, add_mul]

private theorem numerator_zero (b : Bool) (a : Word 0) :
    numerator b a = if b then 2 * X else 1 + X := by
  let e : (Bool × Word 0) ≃ Word 1 := Fin.consEquiv (fun _ => Bool)
  unfold numerator
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> simp [e, cost, start, two_mul, add_comm]

/-- Factorization, including the boundary powers of 2 and of X. -/
theorem factor (b : Bool) (a : Word m) :
    2 * rises b a + b.toNat ≤ m+1 ∧
    numerator b a = (if b then 2*X else 1) * (4*X)^(rises b a) *
      (1+X)^(m+1-2*rises b a-b.toNat) := by
  induction m generalizing b with
  | zero => cases b <;> simp [rises, numerator_zero]
  | succ m ih =>
    let c := a 0
    let d : Word m := fun i => a i.succ
    have e : a = Fin.cons (α := fun _ => Bool) c d := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [c, d]
    rw [e, numerator_step, rises_cons, (ih c d).2]
    have h := (ih c d).1
    clear e
    generalize c = x at h ⊢
    cases b <;> cases x <;> norm_num [Bool.lt_iff, fee, start] at h ⊢
    all_goals constructor
    all_goals try omega
    · rw [show m+1+1-2*rises false d = (m+1-2*rises false d)+1 by omega, pow_succ]
      ring
    · rw [show m+1+1-2*(1+rises true d) = m+1-2*rises true d-1 by omega, pow_add]
      ring
    · rw [show m+1+1-2*rises false d-1 = m+1-2*rises false d by omega]
      ring
    · rw [show m+1+1-2*rises true d-1 = (m+1-2*rises true d-1)+1 by omega, pow_succ]
      ring

private theorem eval_factor (b : Bool) (a : Word m) {z : ℝ} (hz : 1+z ≠ 0) :
    (1+z)^(m+1+b.toNat) * (wt (!b) a).eval (4*z/(1+z)^2) =
      (if b then 2 else 1) * (numerator b a).eval z := by
  obtain ⟨hl, he⟩ := factor b a
  rw [he]
  have e : m+1+b.toNat =
      (m+1-2*rises b a-b.toNat) + 2*(rises b a+b.toNat) := by omega
  rw [e, pow_add, pow_mul]
  cases b <;> simp only [wt, Bool.not_false, Bool.not_true, Bool.toNat_true,
    Bool.toNat_false, Bool.false_eq_true, ite_false, ite_true, eval_mul, eval_pow,
    eval_one, eval_add, eval_X, eval_ofNat, div_pow]
  all_goals field_simp
  all_goals simp only [pow_succ, Nat.add_zero]
  all_goals ring

/-- Single-axis extraction for the literal slice, evaluated away from the pole. -/
theorem column_transform (m : ℕ) (fam : Family) (k : ℕ) {z : ℝ} (hz : 1+z ≠ 0) :
    (1+z)^(m+1+(!left fam).toNat) * (row m fam k).eval (4*z/(1+z)^2) =
      (if left fam then 1 else 2) *
        ∑ p : Perm m, if stat fam p = k then (numerator (!left fam) (desc p.symm)).eval z else 0 := by
  rw [row, eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split
  · have h := eval_factor (!left fam) (desc p.symm) hz
    cases e : left fam <;> simpa [e] using h
  · simp

end Labels
end GesselZhuang
