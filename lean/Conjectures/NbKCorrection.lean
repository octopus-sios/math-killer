import Mathlib.Analysis.Real.Sqrt
import Conjectures.NbKResistance

/-! Uniform error estimate comparing first hits with the electrical sink potential. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

/-- The non-gradient contribution paired against a current. -/
def sourceTerm (T : V → V → Prop) (F : V → V → ℝ) :=
  G.arcs (fun x y => G.q y * G.mass T x y * F x y)

def U (T : V → V → Prop) (x : V) := G.avg (G.hit T) x + G.q x

variable {G} {T : V → V → Prop} {F C : V → V → ℝ} {w : V → ℝ}

theorem source_bound (h : G.Admissible) (ht : G.Target T) {B : ℝ} (_hb : 0 ≤ B)
    (hf : ∀ x y, y ∈ G.N x → |F x y| ≤ B) :
    |G.sourceTerm T F| ≤ G.D * B := by
  let f (x y : V) := G.q y * G.mass T x y * F x y
  calc
    _ ≤ G.arcs (fun x y => |f x y|) := by
      exact (abs_sum_le_sum_abs (fun x => ∑ y ∈ G.N x, f x y) _).trans
        (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _)
    _ ≤ G.arcs (fun x y => G.mass T x y * B) := by
      refine arcs_le fun x y hy => ?_
      have hn := mass_nn h ht x y hy
      obtain ⟨hq, hq'⟩ := q_bounds h y
      unfold f
      rw [abs_mul, abs_of_nonneg (mul_nonneg hq hn)]
      exact mul_le_mul (mul_le_of_le_one_left hn hq') (hf x y hy) (abs_nonneg _) hn
    _ = _ := by
      rw [← mass_total h T]
      simp only [arcs, sum_mul]

/-- Difference of nonbacktracking and electrical currents is a circulation. -/
structure Correction (G : Net V) (T : V → V → Prop) (C : V → V → ℝ) (w : V → ℝ) : Prop where
  skew : G.Skew C
  bal : ∀ x, G.div C x = 0
  law : ∀ x y, y ∈ G.N x → G.r x y * C x y = w x - w y +
    (G.q y * G.mass T x y - G.q x * G.mass T y x)

theorem correct (h : G.Admissible) {t : V} (ht : G.AtHead T t) {J : V → V → ℝ} {v : V → ℝ}
    (e : G.Electrical J v (G.sink t)) :
    G.Correction T (fun x y => cur (G.hit T) x y - J x y) (fun x => G.U T x - v x) := by
  refine ⟨fun x y hy => ?_, fun x => ?_, fun x y hy => ?_⟩
  · rw [cur_skew (G := G) _ x y hy, e.skew x y hy]
    ring
  · have eq := hit_div h ht x
    have eq' := e.balance x
    simp only [div, sum_sub_distrib] at eq eq' ⊢
    linarith
  · have hg := g_ohm h (f := G.hit T) (k := fun _ => 1) (m := G.mass T)
      (fun a z _ => by unfold mass; ring) x y hy
    rw [mul_sub, hg, e.ohm x y hy]
    unfold U volt
    ring

theorem Correction.pair (c : G.Correction T C w) (hs : G.Skew F) :
    G.arcs (fun x y => G.r x y * C x y * F x y) =
      2 * ∑ x, w x * G.div F x + 2 * G.sourceTerm T F := by
  have he : G.arcs (fun x y => G.r x y * C x y * F x y) =
      G.arcs (fun x y => (w x - w y) * F x y +
        (G.q y * G.mass T x y * F x y - G.q x * G.mass T y x * F x y)) :=
    arcs_congr fun x y hy => by rw [c.law x y hy]; ring
  have hrev : G.arcs (fun x y => G.q x * G.mass T y x * F x y) =
      G.arcs (fun x y => -(G.q y * G.mass T x y * F x y)) := by
    rw [G.swap (fun x y => G.q x * G.mass T y x * F x y)]
    exact arcs_congr fun x y hy => by rw [hs x y hy, mul_neg]
  rw [he, ← ibp hs w]
  simp only [arcs, sourceTerm, sum_add_distrib, sum_sub_distrib, sum_neg_distrib] at hrev ⊢
  linarith only [hrev]

theorem Correction.energy (c : G.Correction T C w) : G.energy C = G.sourceTerm T C := by
  have hc := c.pair c.skew
  simp only [c.bal, mul_zero, sum_const_zero, zero_add, mul_assoc (G.r _ _), ← sq] at hc
  unfold Net.energy
  rw [hc]
  ring

theorem Correction.drop (h : G.Admissible) (ht : G.Target T)
    (c : G.Correction T C w) (x t : V) :
    |w x - w t| ≤ 6 * G.D := by
  obtain ⟨J, v, e⟩ := solveUnit h x t
  have eq := c.pair e.skew
  have ez := e.pair c.skew
  simp only [e.balance, sum_unit] at eq
  simp only [c.bal, mul_zero, sum_const_zero] at ez
  have hv : G.arcs (fun a b => G.r a b * C a b * J a b) =
      G.arcs (fun a b => G.r a b * J a b * C a b) := arcs_congr fun _ _ _ => by ring
  have hh : w x - w t = -G.sourceTerm T J := by linarith only [eq, hv, ez]
  rw [hh, abs_neg, mul_comm]
  exact source_bound h ht (by norm_num) fun a b hb =>
    (e.bound h a b hb).trans (by linarith [unit_abs x t])

theorem Correction.bound (h : G.Admissible) (ht : G.Target T)
    (c : G.Correction T C w) (x y : V) (hy : y ∈ G.N x) : |C x y| ≤ 12 * G.D := by
  let B := Real.sqrt (12 * G.energy C)
  have bn : 0 ≤ B := Real.sqrt_nonneg _
  have bs : B ^ 2 = 12 * G.energy C :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (energy_nn h C))
  have hi : ∀ a, 3 ≤ (G.N a).card → ∀ b ∈ G.N a, |C a b| ≤ B := by
    intro a ha b hb
    have hh := energy_single h C hb
    have ll := mul_le_mul_of_nonneg_right (r_high h ha b) (sq_nonneg (C a b))
    apply le_of_sq_le_sq _ bn
    rw [sq_abs]
    linarith only [bs, hh, ll]
  have hall (a b : V) (hb : b ∈ G.N a) : |C a b| ≤ B := by
    simpa [c.bal] using propagate h c.skew hi a b hb
  have he : G.energy C ≤ G.D * B :=
    c.energy.le.trans ((le_abs_self _).trans (source_bound h ht bn hall))
  apply (hall x y hy).trans
  by_contra! hbig
  have bp : 0 < B := by linarith [Dp h]
  nlinarith only [bs, he, mul_pos bp (sub_pos.mpr hbig)]

theorem cur_bound (h : G.Admissible) {t : V} (ht : G.AtHead T t) (x y : V)
    (hy : y ∈ G.N x) : |cur (G.hit T) x y| ≤ 18 * G.D := by
  obtain ⟨J, v, e⟩ := solve h _ (G.sink_sum t)
  have hc := (correct h ht e).bound h ht.1 x y hy
  have hj := e.bound h x y hy
  obtain ⟨l, u⟩ := abs_le.mp hc
  obtain ⟨l', u'⟩ := abs_le.mp hj
  rw [abs_le]
  constructor <;> linarith [sink_abs h t]

/-- At the head the outgoing average may be nonzero even on a hit.
One target arc suffices to control it. -/
theorem U_target (h : G.Admissible) {t : V} (ht : G.AtHead T t) :
    0 ≤ G.U T t ∧ G.U T t ≤ 19 * G.D := by
  constructor
  · have hn : 0 ≤ G.div (G.hit T) t := sum_nonneg fun y _ => hit_nn h T t y
    exact add_nonneg (div_nonneg hn (dp h t).le) (q_bounds h t).1
  obtain ⟨a, y, hy, hx⟩ := ht.1
  have he := ht.2 a y hy hx
  subst y
  have hc : cur (G.hit T) a t / G.d t ≤ 18 * G.D := by
    apply (div_le_iff₀ (dp h t)).mpr
    exact ((le_abs_self _).trans (cur_bound h ht a t hy)).trans
      (le_mul_of_one_le_right (by linarith [Dp h]) (by linarith [dle h t]))
  have hm : G.q t * G.mass T a t ≤ G.D := by
    have le := single_le_arcs (f := G.mass T) (mass_nn h ht.1) hy
    rw [mass_total h] at le
    exact (mul_le_of_le_one_left (mass_nn h ht.1 a t hy) (q_bounds h t).2).trans le
  have eq := g_solve h (G.hit T) a t hy
  rw [G.hit_on a t hx] at eq
  unfold mass at hm
  unfold U
  linarith only [hm, hc, eq]

theorem avg_close (h : G.Admissible) {t : V} (ht : G.AtHead T t) (x : V) :
    |G.avg (G.hit T) x - H h x t| ≤ 26 * G.D := by
  obtain ⟨J, v, e, hv⟩ := H_spec h t
  obtain ⟨l, u⟩ := abs_le.mp ((correct h ht e).drop h ht.1 x t)
  obtain ⟨lt, ut⟩ := U_target h ht
  obtain ⟨lq, uq⟩ := q_bounds h x
  rw [hv, abs_le]
  unfold U at l u lt ut
  constructor <;> linarith only [l, u, lt, ut, lq, uq, Dle h]

end Net
end NbK

