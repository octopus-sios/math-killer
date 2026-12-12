import Conjectures.NbKNetwork

/-! Poisson operator on arcs, including its reduction to a vertex network. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

/-- Conditional expectation after one nonbacktracking step. -/
def P (f : V → V → ℝ) (x y : V) :=
  (∑ z ∈ (G.N y).erase x, f y z) / (G.d y - 1)

def g (f : V → V → ℝ) (x y : V) := f x y - G.P f x y
def avg (f : V → V → ℝ) (x : V) := G.div f x / G.d x
def cur (f : V → V → ℝ) (x y : V) := f y x - f x y
def volt (f : V → V → ℝ) (k : V → ℝ) (x : V) := G.avg f x + G.q x * k x

variable {G}
theorem cur_skew (f : V → V → ℝ) : G.Skew (cur f) :=
  fun _ _ _ => by simp [cur]

theorem P_mono (h : G.Admissible) {f l : V → V → ℝ}
    (hle : ∀ a b, b ∈ G.N a → f a b ≤ l a b) (x y : V) :
    G.P f x y ≤ G.P l x y :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun z hz => hle y z (mem_of_mem_erase hz)) (by linarith [dle h y])

theorem P_sum (h : G.Admissible) (f : V → V → ℝ) (y : V) :
    (∑ x ∈ G.N y, G.P f x y) = G.div f y := by
  have he (x : V) (hx : x ∈ G.N y) :
      G.P f x y = (G.div f y - f y x) / (G.d y - 1) := by
    unfold P div
    rw [← sum_erase_add _ _ hx, add_sub_cancel_right]
  rw [sum_congr rfl he]
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [← div_eq_mul_inv]
  change (G.d y * G.div f y - G.div f y) / (G.d y - 1) = _
  rw [div_eq_iff (by linarith [dle h y] : G.d y - 1 ≠ 0)]
  ring

theorem g_in (h : G.Admissible) (f : V → V → ℝ) (x : V) :
    (∑ y ∈ G.N x, G.g f y x) = G.div (cur f) x := by
  simp only [g, sum_sub_distrib, P_sum h, div, cur]

theorem g_total (h : G.Admissible) (f : V → V → ℝ) : G.arcs (G.g f) = 0 := by
  rw [G.swap]
  simp only [arcs, g, sum_sub_distrib, P_sum h, div]
  exact sub_eq_zero.mpr (G.swap f).symm

theorem g_solve (h : G.Admissible) (f : V → V → ℝ) (x y : V) (hy : y ∈ G.N x) :
    f x y = G.avg f y - cur f x y / G.d y + G.q y * G.g f x y := by
  have hd := (dp h y).ne'
  have he : G.d y - 1 ≠ 0 := by linarith [dle h y]
  have hu : (∑ z ∈ (G.N y).erase x, f y z) = G.div f y - f y x :=
    eq_sub_of_add_eq (sum_erase_add _ _ (G.sym hy))
  unfold avg cur q g P
  rw [hu]
  field_simp
  ring

/-- An arbitrary direction-dependent residual m is an electromotive force.
In particular, data depending only on the arc head give pure Ohm's law. -/
theorem g_ohm (h : G.Admissible) {f m : V → V → ℝ} {k : V → ℝ}
    (he : ∀ x y, y ∈ G.N x → G.g f x y = k y - m x y)
    (x y : V) (hy : y ∈ G.N x) :
    G.r x y * cur f x y = G.volt f k x - G.volt f k y +
      (G.q y * m x y - G.q x * m y x) := by
  have a := g_solve h f x y hy
  have b := g_solve h f y x (G.sym hy)
  rw [he x y hy] at a
  rw [he y x (G.sym hy)] at b
  unfold cur at a b
  unfold r cur volt
  linear_combination b - a

theorem g_electrical (h : G.Admissible) {f : V → V → ℝ} {k : V → ℝ}
    (he : ∀ x y, y ∈ G.N x → G.g f x y = k y) :
    G.Electrical (cur f) (G.volt f k) (fun x => G.d x * k x) := by
  refine ⟨cur_skew f, fun x => ?_, fun x y hy => ?_⟩
  · rw [← g_in h, sum_congr rfl (fun y hy => he y x (G.sym hy))]
    simp [d]
  · have hh := g_ohm h (f := f) (k := k) (m := fun _ _ => 0)
      (fun a w hw => by simpa using he a w hw) x y hy
    simpa using hh

theorem harmonic (h : G.Admissible) {f : V → V → ℝ}
    (he : ∀ x y, y ∈ G.N x → G.g f x y = 0) {a b : V} (hab : b ∈ G.N a) (hz : f a b = 0)
    (x y : V) (hy : y ∈ G.N x) : f x y = 0 := by
  have e := g_electrical h (k := fun _ => 0) he
  simp only [mul_zero] at e
  have eq (s t : V) (ht : t ∈ G.N s) : f s t = G.avg f t := by
    simpa only [e.zero h s t ht, he s t ht, zero_div, mul_zero, sub_zero, add_zero]
      using g_solve h f s t ht
  have ht : ∀ z, G.avg f z = 0 := by
    refine G.conn (fun z => G.avg f z = 0) b ((eq a b hab).symm.trans hz) ?_
    intro u v hu hv
    have hc := e.zero h u v hv
    unfold cur at hc
    linarith [eq u v hv, eq v u (G.sym hv)]
  exact (eq x y hy).trans (ht y)

open scoped Classical

variable (G)
def Target (T : V → V → Prop) := ∃ x y, y ∈ G.N x ∧ T x y

/-- Absorbing Dirichlet operator; padded by identity off the graph. -/
def killed (T : V → V → Prop) : (V → V → ℝ) →ₗ[ℝ] (V → V → ℝ) where
  toFun f x y := if y ∈ G.N x ∧ ¬T x y then G.g f x y else f x y
  map_add' f l := by
    funext x y
    simp only [Pi.add_apply, g, P, sum_add_distrib, add_div]
    split <;> ring
  map_smul' c f := by
    funext x y
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, g, P, ← mul_sum]
    split <;> ring

variable {G} {T : V → V → Prop}

/-- Truncating below zero would give a superharmonic deficit.
Conservation then forces it to be harmonic, hence zero. -/
theorem maximum_principle (h : G.Admissible) (ht : G.Target T) (f : V → V → ℝ)
    (hn : ∀ x y, 0 ≤ G.killed T f x y) (x y : V) : 0 ≤ f x y := by
  let l (u v : V) := min (f u v) 0
  have off (u v : V) (hu : ¬(v ∈ G.N u ∧ ¬T u v)) : 0 ≤ f u v := by
    simpa [killed, hu] using hn u v
  by_cases hy : y ∈ G.N x
  · have le (u v : V) (hv : v ∈ G.N u) : G.g l u v ≥ 0 := by
      have lp : G.P l u v ≤ 0 := by
        unfold P
        exact div_nonpos_of_nonpos_of_nonneg
          (sum_nonpos fun _ _ => min_le_right _ _) (by linarith [dle h v])
      apply sub_nonneg.mpr
      refine le_min ?_ lp
      by_cases hh : T u v
      · exact lp.trans (off u v (by simp [hh]))
      have hf : 0 ≤ G.g f u v := by simpa [killed, hv, hh] using hn u v
      exact (P_mono h (f := l) (l := f) (fun _ _ _ => min_le_left _ _) u v).trans
        (sub_nonneg.mp hf)
    have he (u v : V) (hv : v ∈ G.N u) : G.g l u v = 0 := by
      have hh := single_le_arcs (f := G.g l) le hv
      rw [g_total h] at hh
      exact le_antisymm hh (le u v hv)
    obtain ⟨a, b, hab, ht'⟩ := ht
    have hz : l a b = 0 := min_eq_right (off a b (by simp [ht']))
    exact (harmonic h he hab hz x y hy).symm.le.trans (min_le_left _ _)
  · exact off x y (by simp [hy])

theorem invertible (h : G.Admissible) (ht : G.Target T) :
    Function.Bijective (G.killed T) := by
  have hi : Function.Injective (G.killed T) := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro f he
    funext x y
    have a := maximum_principle h ht f (by simp [he]) x y
    have b := maximum_principle h ht (-f) (by simp [he]) x y
    simp only [Pi.neg_apply] at b
    change f x y = 0
    linarith
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem some_arc (h : G.Admissible) (t : V) : ∃ a, t ∈ G.N a := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (G.N t).card by have := h.low t; omega)
  exact ⟨a, G.sym ha⟩

/-- Solve an arbitrary zero-sum injection problem without dividing by
resistances. Pin one arc; conservation supplies the last equation. -/
theorem solve (h : G.Admissible) (b : V → ℝ) (hb : ∑ x, b x = 0) :
    ∃ F v, G.Electrical F v b := by
  obtain ⟨t, _⟩ := h.high
  obtain ⟨a, ha⟩ := some_arc h t
  let T (x y : V) := x = a ∧ y = t
  let k (y : V) := b y / G.d y
  have ht : G.Target T := ⟨a, t, ha, rfl, rfl⟩
  obtain ⟨f, hf⟩ := (invertible h ht).2 (fun _ y => k y)
  have hk (x : V) : G.d x * k x = b x := by
    unfold k
    field_simp [(dp h x).ne']
  have sk : G.arcs (fun _ y => k y) = 0 := by
    rw [G.swap]
    change (∑ x, ∑ _ ∈ G.N x, k x) = 0
    simp only [sum_const, nsmul_eq_mul]
    change (∑ x, G.d x * k x) = 0
    simp only [hk, hb]
  let l (x y : V) := G.g f x y - k y
  have sl : G.arcs l = 0 := by
    have sg := g_total h f
    simp only [arcs, l, sum_sub_distrib] at sk sg ⊢
    rw [sg, sk, sub_self]
  have off (x y : V) (hy : y ∈ G.N x) (nt : ¬T x y) : l x y = 0 := by
    have he := congrFun (congrFun hf x) y
    exact sub_eq_zero.mpr (by simpa [killed, hy, nt] using he)
  have one : G.arcs l = l a t := by
    unfold arcs
    rw [sum_eq_single_of_mem a (mem_univ a), sum_eq_single_of_mem t ha]
    · exact fun y hy hyt => off a y hy (fun hh => hyt hh.2)
    · exact fun x _ hxa => sum_eq_zero fun y hy => off x y hy (fun hh => hxa hh.1)
  have he (x y : V) (hy : y ∈ G.N x) : G.g f x y = k y := by
    apply sub_eq_zero.mp
    by_cases hh : T x y
    · obtain ⟨rfl, rfl⟩ := hh
      exact one.symm.trans sl
    exact off x y hy hh
  have e := g_electrical h he
  rw [show (fun x => G.d x * k x) = b from funext hk] at e
  exact ⟨_, _, e⟩

end Net
end NbK

