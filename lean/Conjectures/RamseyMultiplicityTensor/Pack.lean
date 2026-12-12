import Conjectures.RamseyMultiplicityTensor.Lifting
import Conjectures.RamseyMultiplicityTensor.Chunks

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

/-- A sum of formal monomials, recording packed value, number of summands,
and real evaluation. The admissibility condition restricts horizontal degree. -/
inductive Terms (a : ℕ → ℝ) (P : ℕ → Prop) : ℕ → ℕ → ℝ → Prop where
  | zero : Terms a P 0 0 0
  | mono (i) (h : P i) : Terms a P (rad^i) 1 (a i)
  | add {x n b y m c} : Terms a P x n b → Terms a P y m c → Terms a P (x+y) (n+m) (b+c)

namespace Terms

variable {a : ℕ → ℝ} {P : ℕ → Prop} {x n y m : ℕ} {b c : ℝ}

theorem shiftDown (h : Terms a P x n b) :
    ∃ k l t v, k+t = n ∧ k+rad*l = x ∧ (k:ℝ)*a 0+v = b ∧
      Terms (fun j => a (j+1)) (fun j => P (j+1)) l t v := by
  induction h with
  | zero => exact ⟨0,0,0,0,by simp,by simp,by simp,.zero⟩
  | mono i hi =>
    cases i with
    | zero => exact ⟨1,0,0,0,by simp,by simp,by simp,.zero⟩
    | succ i => exact ⟨0,rad^i,1,a (i+1),by simp,by simp [pow_succ', mul_comm],by simp,.mono i hi⟩
  | add _ _ u v =>
    obtain ⟨k,l,t,w,rfl,rfl,rfl,s⟩ := u
    obtain ⟨k',l',t',w',rfl,rfl,rfl,s'⟩ := v
    exact ⟨k+k',l+l',t+t',w+w',by omega,by ring,by push_cast; ring,s.add s'⟩

theorem atZero (h : Terms a P x n b) (hx : x = 0) : b = 0 := by
  induction h with
  | zero => rfl
  | mono i _ => exact absurd hx (pow_ne_zero i (by decide : rad ≠ 0))
  | add _ _ u v => rw [u (by omega), v (by omega), add_zero]

theorem unique (h : Terms a P x n b) (g : Terms a P x m c)
    (hn : n < rad) (hm : m < rad) : b = c := by
  induction x using Nat.strong_induction_on generalizing a P b c n m with
  | h x ih =>
    by_cases hx : x = 0
    · rw [h.atZero hx, g.atZero hx]
    obtain ⟨k,l,t,v,h1,h2,h3,h4⟩ := h.shiftDown
    obtain ⟨j,o,u,w,g1,g2,g3,g4⟩ := g.shiftDown
    have hh : k = j ∧ l = o ∧ l < x := by
      unfold rad at *
      norm_num at h2 g2 hn hm
      omega
    obtain ⟨rfl,rfl,hl⟩ := hh
    rw [← h3, ← g3, ih _ hl h4 g4 (by omega) (by omega)]

theorem scale (h : Terms a P x n b) (k : ℕ) :
    Terms a P (k*x) (k*n) (k*b) := by
  induction k with
  | zero => simpa using (zero : Terms a P 0 0 0)
  | succ k ih => simpa [add_mul] using ih.add h

end Terms

def mon (g d : ℝ) (i : ℕ) := g^(i%7) * d^(i/7)
def packed (g d : ℝ) : Law := fun k x n b => k ≤ 6 → Terms (mon g d) (fun i => i%7 ≤ k) x n b

theorem grading (g d : ℝ) : Graded (packed g d) where
  zero _ _ := .zero
  add h f t := .add (h t) (f t)
  mul := by
    intro i j x n b y m c h f ht
    have hu := h (by omega)
    have hv := f (by omega)
    clear h f
    induction hu with
    | zero => simp only [zero_mul]; exact .zero
    | add _ _ h1 h2 =>
      simp only [add_mul]; exact .add h1 h2
    | mono p hp =>
      induction hv with
      | zero => simp only [mul_zero]; exact .zero
      | add _ _ h1 h2 =>
        simp only [mul_add]; exact .add h1 h2
      | mono q hq =>
        have e : mon g d p * mon g d q = mon g d (p+q) := by
          unfold mon
          rw [show (p+q)%7 = p%7 + q%7 by omega, show (p+q)/7 = p/7 + q/7 by omega,
            pow_add, pow_add]; ring
        rw [← pow_add, one_mul, e]
        exact .mono _ (by omega)

theorem wpack (g d : ℝ) (i t : ℕ) :
    packed g d 1 (wrow rad (rad^7) i t) (wrow (1:ℕ) 1 i t) (wrow g d i t) := by
  intro _
  unfold wrow
  split
  · split
    · simpa [mon] using (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 1) 7 (by decide))
    · simpa [mon] using (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 1) 0 (by decide))
  · split
    · simpa [mon] using (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 1) 1 (by decide))
    · exact .zero

end RamseyTensor
