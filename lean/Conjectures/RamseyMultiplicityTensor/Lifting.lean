import Conjectures.RamseyMultiplicityTensor.Circuit

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

abbrev Law := ℕ → ℕ → ℕ → ℝ → Prop

structure Graded (P : Law) : Prop where
  zero : ∀ i, P i 0 0 0
  add {i a b c x y z} : P i a b c → P i x y z → P i (a+x) (b+y) (c+z)
  mul {i j a b c x y z} : P i a b c → P j x y z → P (i+j) (a*x) (b*y) (c*z)

namespace Graded
variable {P : Law} (s : Graded P)
include s

theorem test (t : Bool) {i a b c} (h : P i a b c) :
    P i (gate t a) (gate t b) (gate t c) := by
  cases t
  · exact s.zero _
  · exact h

theorem sum (N : ℕ) {i} {a b : ℕ → ℕ} {c : ℕ → ℝ}
    (h : ∀ x, P i (a x) (b x) (c x)) : P i (tot N a) (tot N b) (tot N c) := by
  induction N with
  | zero => exact s.zero _
  | succ N ih => exact s.add ih (h N)

theorem rows {i} {a b : ℕ → ℕ} {c : ℕ → ℝ}
    (h : ∀ x, P i (a x) (b x) (c x)) : P i (over a) (over b) (over c) :=
  s.sum 64 (fun x => s.test (special x) (h x))

variable {a b : Rows ℕ} {c : Rows ℝ} (h : ∀ i t, P 1 (a i t) (b i t) (c i t))
include h
theorem entry (x i : ℕ) : P 1 (pad a x i) (pad b x i) (pad c x i) :=
  s.test (special x) (h (idx x) i)

variable (N : ℕ)
theorem mass' (x : ℕ) : P 1 (mass N a x) (mass N b x) (mass N c x) :=
  s.sum N (s.entry h x)

theorem plus' (x : ℕ) : P 1 (plusSum N a x) (plusSum N b x) (plusSum N c x) :=
  s.rows fun z => s.test (pos (x ^^^ z)) (s.mass' h N z)

theorem pair' (x z t : ℕ) : P 2 (pairSum N a x z t) (pairSum N b x z t) (pairSum N c x z t) :=
  s.test (special (x ^^^ z)) (s.sum N fun i =>
    s.mul (s.entry h x i) (s.entry h (x ^^^ z) (i ^^^ t)))

theorem tr' (x y : ℕ) : P 3 (trSum N a x y) (trSum N b x y) (trSum N c x y) :=
  s.test (special (x ^^^ y)) (s.sum N fun j => s.mul (s.entry h y j) (s.pair' h N x y j))

theorem cv' (z t : ℕ) : P 2 (cv N a z t) (cv N b z t) (cv N c z t) :=
  s.rows fun x => s.pair' h N x z t

theorem p' : P 1 (pSum N a) (pSum N b) (pSum N c) :=
  s.rows (s.mass' h N)

theorem j' : P 2 (jSum N a) (jSum N b) (jSum N c) :=
  s.rows fun x => s.mul (s.mass' h N x) (s.mass' h N x)

theorem h' : P 2 (hSum N a) (hSum N b) (hSum N c) :=
  s.rows fun x => s.mul (s.mass' h N x) (s.plus' h N x)

theorem l' : P 3 (lSum N a) (lSum N b) (lSum N c) :=
  s.rows fun x => s.rows fun y =>
    s.mul (s.mul (s.mass' h N x) (s.mass' h N y)) (s.plus' h N (x ^^^ y))

theorem r' : P 3 (rSum N a) (rSum N b) (rSum N c) :=
  s.rows fun x => s.rows (s.tr' h N x)

theorem e' : P 4 (eSum N a) (eSum N b) (eSum N c) :=
  s.rows fun x => s.rows fun y => s.mul (s.tr' h N x y) (s.plus' h N (x ^^^ y))

theorem c' : P 4 (cSum N a) (cSum N b) (cSum N c) :=
  s.sum 64 fun z => s.test (pos z) (s.sum N fun t => s.mul (s.cv' h N z t) (s.cv' h N z t))

theorem f' (u : Rows Bool) : P 6 (fSum N u a) (fSum N u b) (fSum N u c) :=
  s.rows fun x => s.rows fun y => s.test (special (x ^^^ y)) (
    s.rows fun z => s.test (special (x ^^^ z) && special (y ^^^ z)) (
      s.sum N fun i => s.test (u x i) (s.mul (s.entry h x i) (
        s.sum N fun j => s.test (u y j && u (x ^^^ y) (i ^^^ j))
          (s.mul (s.mul (s.entry h y j) (s.entry h (x ^^^ y) (i ^^^ j)))
            (s.sum N fun k => s.mul (s.mul (s.entry h z k) (s.entry h (x ^^^ z) (i ^^^ k)))
              (s.entry h (y ^^^ z) (j ^^^ k))))))))

end Graded

def fraction (i a _ : ℕ) (x : ℝ) := x = (a:ℝ) / 120^i

theorem fractions : Graded fraction where
  zero := by intro i; simp [fraction]
  add := by unfold fraction; intros; subst_vars; push_cast; ring
  mul := by unfold fraction; intros; subst_vars; push_cast; rw [pow_add]; ring

end RamseyTensor
