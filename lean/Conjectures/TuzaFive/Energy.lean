import Mathlib.Analysis.Normed.Module.FiniteDimension
import Conjectures.TuzaFive.Critical

/-! ## A quadratic packing potential -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

/-- Quadratic soft capacity; the price is its derivative. -/
def toll (d x : ℝ) := max (x-1) 0 ^ 2 / (2*d)
def price (d x : ℝ) := max (x-1) 0 / d

theorem toll_nn (p : 0 < d) (x : ℝ) : 0 ≤ toll d x := by unfold toll; positivity
theorem price_nn (p : 0 < d) (x : ℝ) : 0 ≤ price d x := by unfold price; positivity

theorem toll_step (p : 0 < d) (x r : ℝ) :
    toll d (x+r) ≤ toll d x + price d x * r + r^2/(2*d) := by
  unfold toll price
  field_simp
  rcases le_total x 1 with h|h
  · rw [max_eq_right (by linarith : x-1 ≤ 0)]
    rcases le_total (x+r-1) 0 with k|k
    · rw [max_eq_right k]; nlinarith
    rw [max_eq_left k]
    nlinarith [sq_le_sq' (show -r ≤ x+r-1 by linarith) (show x+r-1 ≤ r by linarith)]
  rw [max_eq_left (by linarith : 0 ≤ x-1)]
  rcases le_total (x+r-1) 0 with k|k
  · rw [max_eq_right k]; nlinarith [sq_nonneg (x+r-1)]
  rw [max_eq_left k]; nlinarith

def load (G : Ed V) (w : Ed V → ℝ) (e : Sym2 V) : ℝ :=
  ∑ t ∈ trianglesOn G, if e ∈ t then w t else 0

def gain (G : Ed V) (w : Ed V → ℝ) (l d : ℝ) :=
  (∑ t ∈ trianglesOn G, (w t - l * w t ^ 2)) - ∑ e ∈ G, toll d (load G w e)

def mass (G : Ed V) (w : Ed V → ℝ) := ∑ t ∈ trianglesOn G, w t
def tax (G : Ed V) (w : Ed V → ℝ) (l : ℝ) := ∑ t ∈ trianglesOn G, l * w t ^ 2
def rate (G : Ed V) (w : Ed V → ℝ) (d : ℝ) (e : Sym2 V) := price d (load G w e)
def UnitW (w : Ed V → ℝ) := ∀ t, w t ∈ Set.Icc (0:ℝ) 1
structure Best (G : Ed V) (w : Ed V → ℝ) (l d : ℝ) : Prop where
  unit : UnitW w
  opt : ∀ u, UnitW u → gain G u l d ≤ gain G w l d

theorem best_ex (G : Ed V) (l d : ℝ) : ∃ w, Best G w l d := by
  let S := Set.Icc (fun _ : Ed V => (0:ℝ)) (fun _ => 1)
  have he : S.Nonempty := ⟨fun _ => 0,le_rfl,fun _ => zero_le_one⟩
  have hc : Continuous (fun w => gain G w l d) := by
    have h (e : Sym2 V) : Continuous (fun w => load G w e) := by
      unfold load
      apply continuous_finsetSum
      intro t _
      split <;> fun_prop
    unfold gain toll
    fun_prop (disch := assumption)
  obtain ⟨w,hw,hg⟩ := isCompact_Icc.exists_isMaxOn he hc.continuousOn
  exact ⟨w,fun t => ⟨hw.1 t,hw.2 t⟩,fun u k => hg (show u ∈ S from
    ⟨fun t => (k t).1,fun t => (k t).2⟩)⟩

/-- Swap incidence sums. -/
theorem incidence (F : Finset (Ed V)) (G : Ed V) (h : ∀ t ∈ F, t ⊆ G)
    (f : Ed V → Sym2 V → ℝ) :
    (∑ t ∈ F, ∑ e ∈ t, f t e) =
      ∑ e ∈ G, ∑ t ∈ F, if e ∈ t then f t e else 0 := by
  rw [sum_comm (s := G)]
  apply sum_congr rfl
  intro t ht
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h _ ht)]

theorem charge (G : Ed V) (w : Ed V → ℝ) (f : Sym2 V → ℝ) :
    ∑ t ∈ trianglesOn G, w t * (∑ e ∈ t, f e) = ∑ e ∈ G, load G w e * f e := by
  simp_rw [mul_sum]
  rw [incidence _ G (fun _ h => (mem_trianglesOn.mp h).2)]
  simp [load,sum_mul,ite_mul]

theorem load_total (G : Ed V) (w : Ed V → ℝ) :
    ∑ e ∈ G, load G w e = 3 * mass G w := by
  have h := charge G w (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [← h,mass,mul_sum]
  exact sum_congr rfl (fun t ht => by rw [trianglesOn_card ht]; push_cast; ring)

theorem load_nn (u : UnitW w) (G : Ed V) (e : Sym2 V) : 0 ≤ load G w e :=
  sum_nonneg fun t _ => ite_nonneg (u t).1 le_rfl

theorem bump (ht : T ∈ trianglesOn G) (r : ℝ) (e : Sym2 V) :
    load G (Function.update w T (w T+r)) e =
      load G w e + if e ∈ T then r else 0 := by
  unfold load
  rw [← add_sum_erase _ _ ht,← add_sum_erase _ (fun t => if e ∈ t then w t else 0) ht]
  have eq : ∑ t ∈ (trianglesOn G).erase T, (if e ∈ t then Function.update w T (w T+r) t else 0) =
      ∑ t ∈ (trianglesOn G).erase T, if e ∈ t then w t else 0 :=
    sum_congr rfl fun t h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  rw [eq,Function.update_self]
  split <;> ring

theorem Best.perturb (h : Best G w l d) (p : 0 < d) (ht : T ∈ trianglesOn G)
    (r : ℝ) (ok : w T + r ∈ Set.Icc (0:ℝ) 1) :
    r * (1 - 2*l*w T - ∑ e ∈ T, rate G w d e) ≤ r^2 * (l + 3/(2*d)) := by
  let u := Function.update w T (w T + r)
  have hu : UnitW u := by
    intro t; unfold u
    by_cases q : t = T
    · subst t;simpa using ok
    rw [Function.update_of_ne q];exact h.unit t
  have m := h.opt u hu
  let C := (trianglesOn G).erase T
  have eq (t) (k : t ∈ C) : u t = w t := Function.update_of_ne (mem_erase.mp k).1 _ _
  unfold gain at m
  rw [← add_sum_erase _ _ ht,← add_sum_erase _ (fun t => w t - l * w t ^ 2) ht] at m
  have mu : (∑ t ∈ C, (u t - l*u t^2)) = ∑ t ∈ C, (w t - l*w t^2) :=
    sum_congr rfl fun t k => by rw [eq t k]
  rw [show u T = w T+r from Function.update_self ..,mu] at m
  have bound : ∑ e ∈ G, toll d (load G u e) ≤
      (∑ e ∈ G, toll d (load G w e)) +
      ∑ e ∈ G, if e ∈ T then rate G w d e * r + r^2/(2*d) else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro e _
    unfold u
    rw [bump ht]
    split
    · rw [← add_assoc];exact toll_step p _ _
    simp
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_trianglesOn.mp ht).2,
    sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,trianglesOn_card ht] at bound
  push_cast at bound
  dsimp only [C] at m
  rw [mul_add (r^2),show r^2*(3/(2*d)) = 3*(r^2/(2*d)) by ring]
  linarith only [m,bound]

end Smooth
end TuzaFive
end
