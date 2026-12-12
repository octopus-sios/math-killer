import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Finite networks for the nonbacktracking first-hit problem. Each edge occurs
twice in arc sums. Values of arrays off the arcs have no effect. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A connected finite simple graph, specified by its neighbor lists.
Connectivity is given in induction form. -/
structure Net (V : Type*) where
  N : V → Finset V
  sym : ∀ {x y}, y ∈ N x → x ∈ N y
  simple : ∀ x, x ∉ N x
  conn : ∀ (P : V → Prop) (s : V), P s →
    (∀ x y, P x → y ∈ N x → P y) → ∀ t, P t

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

/-- Minimum degree two, not a cycle. -/
structure Admissible : Prop where
  low : ∀ x, 2 ≤ (G.N x).card
  high : ∃ x, 3 ≤ (G.N x).card

def d (x : V) : ℝ := (G.N x).card
def D := ∑ x, G.d x
def q (x : V) := 1 - 1 / G.d x
def r (x y : V) := 1 - 1 / G.d x - 1 / G.d y

variable {G}

theorem dle (h : G.Admissible) (x : V) : 2 ≤ G.d x := by
  unfold d
  exact_mod_cast h.low x

theorem dp (h : G.Admissible) (x : V) : 0 < G.d x := by linarith [dle h x]

theorem Dle (h : G.Admissible) : 2 ≤ G.D := by
  obtain ⟨x, _⟩ := h.high
  exact (dle h x).trans (single_le_sum (f := G.d)
    (fun z _ => (dp h z).le) (mem_univ x))

theorem Dp (h : G.Admissible) : 0 < G.D := by linarith [Dle h]

theorem inv_bounds (h : G.Admissible) (x : V) : 0 ≤ 1 / G.d x ∧ 1 / G.d x ≤ 1 / 2 :=
  ⟨one_div_nonneg.mpr (dp h x).le, one_div_le_one_div_of_le (by norm_num) (dle h x)⟩

theorem q_bounds (h : G.Admissible) (x : V) : 0 ≤ G.q x ∧ G.q x ≤ 1 := by
  unfold q
  constructor <;> linarith [(inv_bounds h x).1, (inv_bounds h x).2]

theorem rn (h : G.Admissible) (x y : V) : 0 ≤ G.r x y := by
  unfold r
  linarith [(inv_bounds h x).2, (inv_bounds h y).2]

theorem r_high (h : G.Admissible) {x : V} (hx : 3 ≤ (G.N x).card) (y : V) :
    1 / 6 ≤ G.r x y := by
  have hh : 3 ≤ G.d x := by unfold d; exact_mod_cast hx
  unfold r
  linarith [(inv_bounds h y).2, one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) hh]

variable (G)
def arcs (f : V → V → ℝ) := ∑ x, ∑ y ∈ G.N x, f x y
def div (F : V → V → ℝ) (x : V) := ∑ y ∈ G.N x, F x y
def Skew (F : V → V → ℝ) := ∀ x y, y ∈ G.N x → F y x = -F x y
def energy (F : V → V → ℝ) := G.arcs (fun x y => G.r x y * F x y ^ 2) / 2

theorem swap (f : V → V → ℝ) : G.arcs f = G.arcs (fun x y => f y x) := by
  have rep (g : V → V → ℝ) :
      G.arcs g = ∑ x, ∑ y, if y ∈ G.N x then g x y else 0 := by
    unfold arcs
    rw [show (∑ x, ∑ y, if y ∈ G.N x then g x y else 0) = ∑ x, ∑ y ∈ univ.filter (fun y => y ∈ G.N x), g x y by simp only [sum_filter]]
    simp
  rw [rep, rep, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [show x ∈ G.N y ↔ y ∈ G.N x from ⟨G.sym, G.sym⟩]

variable {G}
theorem arcs_congr {f g : V → V → ℝ} (h : ∀ x y, y ∈ G.N x → f x y = g x y) :
    G.arcs f = G.arcs g :=
  sum_congr rfl fun x _ => sum_congr rfl fun y hy => h x y hy

theorem arcs_le {f g : V → V → ℝ} (h : ∀ x y, y ∈ G.N x → f x y ≤ g x y) :
    G.arcs f ≤ G.arcs g :=
  sum_le_sum fun x _ => sum_le_sum fun y hy => h x y hy

theorem single_le_arcs {f : V → V → ℝ} (hn : ∀ x y, y ∈ G.N x → 0 ≤ f x y)
    {x y : V} (hy : y ∈ G.N x) : f x y ≤ G.arcs f :=
  (single_le_sum (f := f x) (hn x) hy).trans
    (single_le_sum (f := fun z => ∑ w ∈ G.N z, f z w)
      (fun z _ => sum_nonneg (hn z)) (mem_univ x))

theorem ibp {F : V → V → ℝ} (hs : G.Skew F) (v : V → ℝ) :
    G.arcs (fun x y => (v x - v y) * F x y) = 2 * ∑ x, v x * G.div F x := by
  have hh := G.swap (fun x y => v y * F x y)
  have he : G.arcs (fun x y => v x * F y x) = G.arcs (fun x y => -(v x * F x y)) :=
    arcs_congr fun x y hy => by rw [hs x y hy, mul_neg]
  rw [he] at hh
  simp only [arcs, sum_neg_distrib] at hh
  have hv (x : V) : v x * G.div F x = ∑ y ∈ G.N x, v x * F x y :=
    mul_sum _ _ _
  simp only [arcs, sub_mul, sum_sub_distrib, hh, hv]
  ring

theorem energy_nn (h : G.Admissible) (F : V → V → ℝ) : 0 ≤ G.energy F :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (rn h x y) (sq_nonneg _)) (by norm_num)

theorem energy_single (h : G.Admissible) (F : V → V → ℝ) {x y : V} (hy : y ∈ G.N x) :
    G.r x y * F x y ^ 2 ≤ 2 * G.energy F := by
  unfold energy
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact single_le_arcs (f := fun z w => G.r z w * F z w ^ 2)
    (fun z w _ => mul_nonneg (rn h z w) (sq_nonneg _)) hy

/-- Control also on zero-resistance edges. In extending a controlled
set across a two-valent vertex we pay its divergence only once. -/
theorem propagate (h : G.Admissible) {F : V → V → ℝ} (hs : G.Skew F)
    {B : ℝ} (hb : ∀ x, 3 ≤ (G.N x).card → ∀ y ∈ G.N x, |F x y| ≤ B)
    (x y : V) (hy : y ∈ G.N x) : |F x y| ≤ B + ∑ z, |G.div F z| := by
  let P (u : V) := ∃ S : Finset V, u ∈ S ∧ ∀ a ∈ S, ∀ b ∈ G.N a,
    |F a b| ≤ B + ∑ z ∈ S, |G.div F z|
  obtain ⟨s, hs'⟩ := h.high
  have p : P s := by
    refine ⟨{s}, mem_singleton_self _, fun a ha b hb' => ?_⟩
    obtain rfl := mem_singleton.mp ha
    exact (hb _ hs' b hb').trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
  have step : ∀ u v, P u → v ∈ G.N u → P v := by
    rintro u v ⟨S, hu, hS⟩ hv
    by_cases hm : v ∈ S
    · exact ⟨S, hm, hS⟩
    refine ⟨insert v S, mem_insert_self _ _, fun a ha b hab => ?_⟩
    rw [sum_insert hm]
    rcases mem_insert.mp ha with rfl | ha
    · by_cases hi : 3 ≤ (G.N a).card
      · exact (hb _ hi b hab).trans (le_add_of_nonneg_right
          (add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)))
      have ht : (G.N a).card = 2 := by have := h.low a; omega
      have hh := hS u hu a hv
      have hau := G.sym hv
      rw [hs a u hau, abs_neg] at hh
      by_cases he : b = u
      · subst b; linarith [abs_nonneg (G.div F a)]
      have eq : G.N a = {b, u} := by
        symm
        exact eq_of_subset_of_card_le (insert_subset hab (singleton_subset_iff.mpr hau))
          (by simp [ht, he])
      have ed : G.div F a = F a b + F a u := by simp [div, eq, he]
      have hd : F a b = G.div F a - F a u := by linarith
      rw [hd]
      linarith [abs_sub (G.div F a) (F a u)]
    · linarith [hS a ha b hab, abs_nonneg (G.div F v)]
  obtain ⟨S, hx, hS⟩ := G.conn P s p step x
  exact (hS x hx y hy).trans (add_le_add_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => abs_nonneg _)) _)

structure Electrical (G : Net V) (F : V → V → ℝ) (v b : V → ℝ) : Prop where
  skew : G.Skew F
  balance : ∀ x, G.div F x = b x
  ohm : ∀ x y, y ∈ G.N x → G.r x y * F x y = v x - v y

variable {F J : V → V → ℝ} {v b : V → ℝ}

theorem Electrical.pair (e : G.Electrical F v b) (hs : G.Skew J) :
    G.arcs (fun x y => G.r x y * F x y * J x y) = 2 * ∑ x, v x * G.div J x := by
  rw [← ibp hs v]
  exact arcs_congr fun x y hy => by rw [e.ohm x y hy]

theorem Electrical.cost (e : G.Electrical F v b) :
    G.energy F = ∑ x, v x * b x := by
  have hp := e.pair e.skew
  simp only [e.balance, mul_assoc, ← sq] at hp
  unfold energy
  rw [hp]
  ring

/-- Thomson's principle, including short circuits. -/
theorem Electrical.minimal (h : G.Admissible) (e : G.Electrical F v b)
    (hs : G.Skew J) (hd : ∀ x, G.div J x = b x) : G.energy F ≤ G.energy J := by
  have hp := e.pair hs
  simp only [hd, ← e.cost] at hp
  have le : G.arcs (fun x y => 2 * (G.r x y * F x y * J x y)) ≤
      G.arcs (fun x y => G.r x y * F x y ^ 2 + G.r x y * J x y ^ 2) :=
    arcs_le fun x y _ => by nlinarith only [mul_nonneg (rn h x y) (sq_nonneg (F x y - J x y))]
  have dbl (f : V → V → ℝ) : G.arcs (fun x y => 2 * f x y) = 2 * G.arcs f := by
    simp only [arcs, mul_sum]
  rw [dbl (fun x y => G.r x y * F x y * J x y), hp] at le
  simp only [energy, arcs, sum_add_distrib] at le ⊢
  linarith

theorem Electrical.zero (h : G.Admissible) (e : G.Electrical F v (fun _ => 0))
    (x y : V) (hy : y ∈ G.N x) : F x y = 0 := by
  have hc : G.energy F = 0 := by simp [e.cost]
  have hi : ∀ a, 3 ≤ (G.N a).card → ∀ w ∈ G.N a, |F a w| ≤ 0 := by
    intro a ha w hw
    have := energy_single h F hw
    have hz : F a w = 0 := by
      by_contra hn
      have hp := mul_pos (show 0 < G.r a w by linarith [r_high h ha w]) (sq_pos_of_ne_zero hn)
      linarith
    simp [hz]
  have ht := propagate h e.skew hi x y hy
  simpa [e.balance] using ht

/-- A level cut bounds the current on positive-resistance edges. -/
theorem Electrical.cut (h : G.Admissible) (e : G.Electrical F v b)
    (x y : V) (hy : y ∈ G.N x) (hxy : v y < v x) :
    F x y ≤ 2 * ∑ z, |b z| := by
  let p (z : V) : ℝ := if v x ≤ v z then 1 else 0
  have hn : ∀ a w, w ∈ G.N a → 0 ≤ (p a - p w) * F a w := by
    intro a w hw
    have he := e.ohm a w hw
    unfold p
    split_ifs with ha hw' hw'
    · simp
    · have hp : 0 ≤ F a w := by
        by_contra! hneg
        linarith [mul_nonpos_of_nonneg_of_nonpos (rn h a w) hneg.le]
      simpa using hp
    · have hp : F a w ≤ 0 := by
        by_contra! hpos
        linarith [mul_nonneg (rn h a w) hpos.le]
      simpa using hp
    · simp
  have hi := single_le_arcs (f := fun a w => (p a - p w) * F a w) hn hy
  rw [ibp e.skew p] at hi
  have le : (∑ z, p z * G.div F z) ≤ ∑ z, |b z| := by
    refine sum_le_sum fun z _ => ?_
    rw [e.balance]
    unfold p
    split <;> simp [le_abs_self, abs_nonneg]
  have hpx : p x = 1 := if_pos le_rfl
  have hpy : p y = 0 := if_neg (not_le.mpr hxy)
  rw [hpx, hpy] at hi
  linarith

theorem Electrical.bound (h : G.Admissible) (e : G.Electrical F v b)
    (x y : V) (hy : y ∈ G.N x) : |F x y| ≤ 3 * ∑ z, |b z| := by
  have hi : ∀ a, 3 ≤ (G.N a).card → ∀ w ∈ G.N a, |F a w| ≤ 2 * ∑ z, |b z| := by
    intro a ha w hw
    have hp : 0 < G.r a w := by linarith [r_high h ha w]
    have he := e.ohm a w hw
    rcases lt_trichotomy (F a w) 0 with hn | hn | hn
    · rw [abs_of_neg hn, ← e.skew a w hw]
      exact e.cut h w a (G.sym hw) (by linarith [mul_neg_of_pos_of_neg hp hn])
    · rw [hn, abs_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
    · rw [abs_of_pos hn]
      exact e.cut h a w hw (by linarith [mul_pos hp hn])
  have ht := propagate h e.skew hi x y hy
  simp only [e.balance] at ht
  linarith

end Net
end NbK

