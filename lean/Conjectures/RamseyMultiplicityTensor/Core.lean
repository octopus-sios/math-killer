import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform averages and rooted four-vertex statistics. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset

variable {G D : Type} [Fintype G] [Fintype D]

def A (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G

theorem Acongr {f g : G → ℝ} (h : ∀ i, f i = g i) : A f = A g := by rw [funext h]

theorem Aadd (f g : G → ℝ) : A (fun i => f i + g i) = A f + A g := by
  simp only [A, sum_add_distrib, add_div]

theorem Amul (r : ℝ) (f : G → ℝ) : A (fun i => r * f i) = r * A f := by
  simp only [A, ← mul_sum]; ring

theorem Amul' (r : ℝ) (f : G → ℝ) : A (fun i => f i * r) = A f * r := by
  simp only [A, ← sum_mul]; ring

theorem Ac [Nonempty G] (r : ℝ) : A (fun _ : G => r) = r := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [A, sum_const, card_univ, nsmul_eq_mul]; field_simp

theorem swap (F : G → D → ℝ) :
    A (fun x => A (F x)) = A (fun y => A fun x => F x y) := by
  simp only [A, ← sum_div]; rw [sum_comm]; ring

theorem prodA (f : G × D → ℝ) :
    A f = A (fun x => A fun y => f (x,y)) := by
  simp only [A, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]; ring

variable [AddCommGroup G]
theorem shift (u : G) (f : G → ℝ) : A (fun i => f (i + u)) = A f := by
  unfold A
  rw [← Equiv.sum_comp (Equiv.addRight u) f]; rfl

def Sym (f : G → ℝ) : Prop := ∀ x, f (-x) = f x

theorem Sym.rev {f : G → ℝ} (h : Sym f) (x y : G) : f (x-y) = f (y-x) := by
  rw [← h, neg_sub]

def U (_ : G) : ℝ := 1
theorem us : Sym (U : G → ℝ) := fun _ => rfl

def K (a b c d e f : G → ℝ) :=
  A fun x => A fun y => A fun z =>
    a x * b y * c z * d (x-y) * e (x-z) * f (y-z)

variable {a b c d e f : G → ℝ}
theorem s12 (h : Sym d) : K a b c d e f = K b a c d f e := by
  unfold K; rw [swap]
  apply Acongr; intro x; apply Acongr; intro y; apply Acongr; intro z
  rw [h.rev]; ring

theorem s23 (h : Sym f) : K a b c d e f = K a c b e d f := by
  unfold K; apply Acongr; intro x; rw [swap]
  apply Acongr; intro y; apply Acongr; intro z
  rw [h.rev]; ring

theorem s01 (ha : Sym a) (hb : Sym b) (hc : Sym c) (hd : Sym d) (he : Sym e) :
    K a b c d e f = K a d e b c f := by
  unfold K
  have negA (F : G → ℝ) : A F = A (fun i => F (-i)) := by
    unfold A; rw [← Equiv.sum_comp (Equiv.neg G) F]; rfl
  conv_lhs => rw [negA]
  apply Acongr; intro x
  conv_lhs => rw [← shift (-x)]
  apply Acongr; intro y
  conv_lhs => rw [← shift (-x)]
  apply Acongr; intro z
  simp only [show -x - (y+-x) = -y by abel, show -x - (z+-x) = -z by abel,
    add_sub_add_right_eq_sub, ha x, hd y, he z]
  rw [show y+-x = y-x by abel, show z+-x = z-x by abel]
  rw [hb.rev y x, hc.rev z x]
  ring

theorem lin0 (a b c d e f g : G → ℝ) (r s : ℝ) :
    K (fun x => r * a x + s * g x) b c d e f =
      r * K a b c d e f + s * K g b c d e f := by
  unfold K
  simp only [← Amul, ← Aadd]
  apply Acongr; intro x; apply Acongr; intro y; apply Acongr; intro z; ring

theorem lin1 (a b c d e f g : G → ℝ) (r s : ℝ) :
    K a (fun x => r * b x + s * g x) c d e f =
      r * K a b c d e f + s * K a g c d e f := by
  unfold K
  simp only [← Amul, ← Aadd]
  apply Acongr; intro x; apply Acongr; intro y; apply Acongr; intro z; ring

theorem lin2 (a b c d e f g : G → ℝ) (r s : ℝ) :
    K a b (fun x => r * c x + s * g x) d e f =
      r * K a b c d e f + s * K a b g d e f := by
  unfold K
  simp only [← Amul, ← Aadd]
  apply Acongr; intro x; apply Acongr; intro y; apply Acongr; intro z; ring

theorem lin3 (a b c d e f g : G → ℝ) (r s : ℝ) :
    K a b c (fun x => r * d x + s * g x) e f =
      r * K a b c d e f + s * K a b c g e f := by
  unfold K
  simp only [← Amul, ← Aadd]
  apply Acongr; intro x; apply Acongr; intro y; apply Acongr; intro z; ring

theorem lin4 (a b c d e f g : G → ℝ) (r s : ℝ) :
    K a b c d (fun x => r * e x + s * g x) f =
      r * K a b c d e f + s * K a b c d g f := by
  unfold K
  simp only [← Amul, ← Aadd]
  apply Acongr; intro x; apply Acongr; intro y; apply Acongr; intro z; ring

theorem lin5 (a b c d e f g : G → ℝ) (r s : ℝ) :
    K a b c d e (fun x => r * f x + s * g x) =
      r * K a b c d e f + s * K a b c d e g := by
  unfold K
  simp only [← Amul, ← Aadd]
  apply Acongr; intro x; apply Acongr; intro y; apply Acongr; intro z; ring

end RamseyTensor
