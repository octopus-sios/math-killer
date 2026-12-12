import Conjectures.NbKCorrection

/-! First-hit constants and their common global approximation, §1 of the proof. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

/-- Directed-edge Kemeny constant in the source's double-average form.
The outer arc is the target a → t. -/
def KE :=
  (∑ t, ∑ a ∈ G.N t, G.arcs (G.hit (fun u v => u = a ∧ v = t))) / G.D ^ 2

/-- The diagonal is zero. Otherwise the uniform first step costs one,
then the target consists of all arcs with head t. -/
def vertexTime (x t : V) :=
  if x = t then 0 else 1 + G.avg (G.hit (fun _ v => v = t)) x

def total (f : V → V → ℝ) := ∑ t, G.d t * ∑ x, G.d x * f x t

/-- Vertex first-hit Kemeny constant with independent degree-biased endpoints. -/
def KV := G.total G.vertexTime / G.D ^ 2

/-- Weighted resistance term of (1). -/
def mainTerm := G.total G.R / (2 * G.D)

theorem total_swap (f : V → V → ℝ) : G.total (fun x y => f y x) = G.total f := by
  simp only [total, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {G}

theorem H_average (h : G.Admissible) : G.total (H h) / G.D ^ 2 = G.mainTerm := by
  have he : G.total (H h) + G.total (fun x y => H h y x) = G.D * G.total G.R := by
    simp only [total, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
    rw [← mul_add, ← mul_add, H_commute h]
    ring
  rw [G.total_swap (H h)] at he
  rw [mainTerm]
  field_simp [(Dp h).ne']
  <;> linarith only [he]

theorem vertex_close (h : G.Admissible) (x t : V) :
    |G.vertexTime x t - H h x t| ≤ 27 * G.D := by
  rw [vertexTime]
  split
  next e =>
    subst x
    rw [H_diag h, sub_zero, abs_zero]
    linarith [Dp h]
  next =>
    obtain ⟨a, ha⟩ := some_arc h t
    have ht : G.AtHead (fun _ v => v = t) t := ⟨⟨a, t, ha, rfl⟩, fun _ _ _ e => e⟩
    obtain ⟨l, u⟩ := abs_le.mp (avg_close h ht x)
    rw [abs_le]
    constructor <;> linarith [Dle h]

theorem estimate (h : G.Admissible) {f g : V → ℝ} {B : ℝ} (hh : ∀ x, |f x - g x| ≤ B) :
    |(∑ x, G.d x * f x) - ∑ x, G.d x * g x| ≤ G.D * B := by
  rw [← sum_sub_distrib, D, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub, abs_mul, abs_of_pos (dp h x)]
  exact mul_le_mul_of_nonneg_left (hh x) (dp h x).le

theorem normalize (h : G.Admissible) {A B : ℝ} (hh : |A - G.total (H h)| ≤ G.D * (G.D * B)) :
    |A / G.D ^ 2 - G.mainTerm| ≤ B := by
  rw [← H_average h, ← sub_div, abs_div, abs_of_pos (pow_pos (Dp h) 2)]
  exact (div_le_iff₀ (pow_pos (Dp h) 2)).mpr (by linarith only [hh])

/-- Uniform at all graph sizes; the error is quadratic or smaller. -/
theorem vertex_reduction (h : G.Admissible) : |G.KV - G.mainTerm| ≤ 27 * G.D := by
  apply normalize h
  exact estimate h (f := fun t => ∑ x, G.d x * G.vertexTime x t)
    (g := fun t => ∑ x, G.d x * H h x t) fun t =>
    estimate h (f := fun x => G.vertexTime x t) (g := fun x => H h x t) fun x =>
      vertex_close h x t

theorem arc_sum_avg (h : G.Admissible) (f : V → V → ℝ) :
    G.arcs f = ∑ x, G.d x * G.avg f x := by
  refine sum_congr rfl fun x _ => ?_
  change G.div f x = G.d x * (G.div f x / G.d x)
  field_simp [(dp h x).ne']

/-- Uniform in the target arc, including an arc with zero resistance. -/
theorem edge_reduction (h : G.Admissible) : |G.KE - G.mainTerm| ≤ 26 * G.D := by
  let L (a t : V) := G.arcs (G.hit (fun u v => u = a ∧ v = t))
  let M (t : V) := ∑ x, G.d x * H h x t
  have he (t a : V) (ha : a ∈ G.N t) : |L a t - M t| ≤ G.D * (26 * G.D) := by
    have ht : G.AtHead (fun u v => u = a ∧ v = t) t :=
      ⟨⟨a, t, G.sym ha, rfl, rfl⟩, fun _ _ _ e => e.2⟩
    unfold L M
    rw [arc_sum_avg h]
    exact estimate h (f := G.avg (G.hit (fun u v => u = a ∧ v = t)))
      (g := fun x => H h x t) (avg_close h ht)
  apply normalize h
  change |(∑ t, ∑ a ∈ G.N t, L a t) - ∑ t, G.d t * M t| ≤ G.D * (G.D * (26 * G.D))
  rw [← sum_sub_distrib]
  conv_rhs => lhs; rw [D]
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun t _ => ?_
  have eq (b : ℝ) : G.d t * b = ∑ _ ∈ G.N t, b := by simp [d]
  rw [eq, eq (G.D * _), ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => he t a ha)

theorem D_upper (G : Net V) : G.D ≤ (Fintype.card V : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _ : V, (Fintype.card V : ℝ) :=
      sum_le_sum fun x _ => by unfold d; exact_mod_cast card_le_univ (G.N x)
    _ = _ := by simp [sq]

theorem both (h : G.Admissible) (K : ℝ) (hk : K = G.KE ∨ K = G.KV) :
    |K - G.total G.R / (2 * G.D)| ≤ 27 * (Fintype.card V : ℝ) ^ 2 := by
  change |K - G.mainTerm| ≤ _
  rcases hk with rfl | rfl
  · linarith [edge_reduction h, D_upper G, Dp h]
  · linarith [vertex_reduction h, D_upper G]

end Net
end NbK

