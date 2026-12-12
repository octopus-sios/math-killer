import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Raw Hessians for factorial normalization

Work with coefficient arrays, so that no polynomial or differentiation
infrastructure is needed. A signature bound is witnessed by a single
linear equation on whose kernel the quadratic form is nonpositive.
-/

noncomputable section
namespace TreeNarayana
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def bil (H : I → I → ℝ) (v w : I → ℝ) : ℝ :=
  ∑ i, v i * (H i ⬝ᵥ w)

def Sig (H : I → I → ℝ) : Prop :=
  ∃ l : I → ℝ, ∀ v, l ⬝ᵥ v = 0 → bil H v v ≤ 0

variable {H G : I → I → ℝ}

theorem bil_sym (h : ∀ i j, H i j = H j i) (v w) :
    bil H v w = bil H w v := by
  simp only [bil, dotProduct, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h]; ring

theorem bil_coord [DecidableEq I] (H : I → I → ℝ) (i : I) (v) :
    bil H (Pi.single i 1) v = H i ⬝ᵥ v := by
  simp [bil, Pi.single_apply, ite_mul]

theorem bil_shift (h : ∀ i j, H i j = H j i) (v w) (t : ℝ) :
    bil H (v + t • w) (v + t • w) =
    bil H v v + 2*t*bil H w v + t^2*bil H w w := by
  have E : bil H (v + t • w) (v + t • w) =
      bil H v v + t * bil H v w + t * bil H w v + t^2 * bil H w w := by
    simp only [bil, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_add,
      dotProduct_smul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [E, bil_sym h v w]
  ring

/-- On a nonpositive subspace an isotropic vector is in the radical. -/
theorem radical (h : ∀ i j, H i j = H j i) (v w)
    (hz : bil H w w = 0) (hn : ∀ t : ℝ, bil H (v + t • w) (v + t • w) ≤ 0) :
    bil H w v = 0 := by
  by_contra hb
  specialize hn ((1 - bil H v v) / (2 * bil H w v))
  rw [bil_shift h, hz, mul_zero, add_zero, mul_right_comm 2, mul_div_cancel₀ _ (show 2 * bil H w v ≠ 0 by exact mul_ne_zero (by norm_num) hb)] at hn
  linarith

theorem Sig.row [DecidableEq I] (hs : Sig H) (h : ∀ i j, H i j = H j i)
    (i : I) (hi : 0 ≤ H i i) (hn : H i ≠ 0) (v) (hv : H i ⬝ᵥ v = 0) :
    bil H v v ≤ 0 := by
  obtain ⟨l, hl⟩ := hs
  by_contra! hp
  have hv' : l ⬝ᵥ v ≠ 0 := fun he => (hp.not_ge (hl _ he))
  let e : I → ℝ := Pi.single i 1
  have he : ∀ u, l ⬝ᵥ (u + (-(l ⬝ᵥ u)/(l ⬝ᵥ v)) • v) = 0 := by
    intro u
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hv', add_neg_cancel]
  have hq : bil H e e = H i i := by simp [e, bil_coord]
  have heq : bil H v e = 0 := by rw [bil_sym h]; exact (bil_coord H i v).trans hv
  have hr := hl _ (he e)
  rw [bil_shift h, heq, hq, mul_zero, add_zero] at hr
  have hl0 : l ⬝ᵥ e = 0 := by
    by_contra hz
    exact (add_pos_of_nonneg_of_pos hi (mul_pos (sq_pos_of_ne_zero
      (div_ne_zero (neg_ne_zero.mpr hz) hv')) hp)).not_ge hr
  have h0 : bil H e e = 0 := by linarith [hl e hl0]
  apply hn
  funext j
  let u : I → ℝ := Pi.single j 1
  have hu := radical h (u + (-(l ⬝ᵥ u)/(l ⬝ᵥ v)) • v) e h0 (fun t => hl _ (by
    rw [dotProduct_add, he, dotProduct_smul, hl0, smul_zero, zero_add]))
  rw [show e = Pi.single i 1 from rfl, bil_coord, dotProduct_add, dotProduct_smul, hv,
    smul_zero, add_zero] at hu
  simpa [u] using hu

theorem sig_zero : Sig (fun _ _ : I => 0) :=
  ⟨0, fun v _ => by simp [bil, dotProduct]⟩

theorem Sig.scale (hs : Sig H) {r : ℝ} (hr : 0 ≤ r) :
    Sig (fun i j => r * H i j) := by
  obtain ⟨l,hl⟩ := hs
  refine ⟨l, fun v hv => ?_⟩
  have E : bil (fun i j => r * H i j) v v = r * bil H v v := by
    simp only [bil, dotProduct, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [E]
  exact mul_nonpos_of_nonneg_of_nonpos hr (hl _ hv)

theorem bil_rank (u w v : I → ℝ) :
    bil (fun i j => u i * w j) v v = (u ⬝ᵥ v) * (w ⬝ᵥ v) := by
  simp only [bil, dotProduct, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem bil_add (H G : I → I → ℝ) (v) :
    bil (fun i j => H i j + G i j) v v = bil H v v + bil G v v := by
  simp only [bil, dotProduct, add_mul, sum_add_distrib, mul_add]

theorem bil_sub (H G : I → I → ℝ) (v) :
    bil (fun i j => H i j - G i j) v v = bil H v v - bil G v v := by
  simp only [bil, dotProduct, sub_mul, sum_sub_distrib, mul_sub]

theorem Sig.minus (hs : Sig H) (u : I → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Sig (fun i j => H i j - (r * u i) * u j) := by
  obtain ⟨l,hl⟩ := hs
  refine ⟨l, fun v hv => ?_⟩
  rw [bil_sub, bil_rank (fun i => r * u i),
    show (fun i => r * u i) = r • u from rfl, smul_dotProduct, smul_eq_mul, mul_assoc]
  exact sub_nonpos.mpr ((hl _ hv).trans (mul_nonneg hr (mul_self_nonneg _)))

theorem Sig.pull [DecidableEq I] (hs : Sig H) (t : J → I) (w : J → ℝ) :
    Sig (fun a b => w a * w b * H (t a) (t b)) := by
  obtain ⟨l,hl⟩ := hs
  refine ⟨fun a => w a * l (t a), fun v hv => ?_⟩
  let u (i : I) := ∑ a, if t a = i then w a * v a else 0
  have push (f : I → ℝ) : f ⬝ᵥ u = ∑ a, f (t a) * (w a * v a) := by
    simp only [dotProduct, u, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp
  have hlv : l ⬝ᵥ u = 0 := by
    rw [push, ← hv]
    exact sum_congr rfl fun i _ => by ring
  have E : bil H u u = bil (fun a b => w a * w b * H (t a) (t b)) v v := by
    unfold bil
    rw [show (∑ i, u i * (H i ⬝ᵥ u)) = u ⬝ᵥ (fun i => H i ⬝ᵥ u) from rfl,
      dotProduct_comm, push]
    refine sum_congr rfl fun i _ => ?_
    rw [push]
    simp only [dotProduct, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  exact E ▸ hl u hlv

end TreeNarayana
