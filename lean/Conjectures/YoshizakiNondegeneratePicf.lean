import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-degenerate periodic integer continued fractions

The closing question of Yoshizaki, arXiv:2612.09467v1.
The proof includes the passage from arbitrary pre-period to a short Farey walk.
-/

namespace Yoshizaki

open Filter Topology

abbrev V := ℤ × ℤ

def infV : V := (1, 0)
def num (b : ℤ) : V := (b, 1)
def wedge (x y : V) := x.1 * y.2 - x.2 * y.1

@[ext] structure Mat where
  x : V
  y : V

def Mat.act (A : Mat) (z : V) : V :=
  (A.x.1 * z.1 + A.y.1 * z.2, A.x.2 * z.1 + A.y.2 * z.2)

instance : Mul Mat := ⟨fun A B => ⟨A.act B.x, A.act B.y⟩⟩
instance : One Mat := ⟨⟨infV, (0, 1)⟩⟩

def Mat.det (A : Mat) := wedge A.x A.y
def Mat.inv (A : Mat) : Mat :=
  ⟨(A.det * A.y.2, -A.det * A.x.2), (-A.det * A.y.1, A.det * A.x.1)⟩

variable (A B C : Mat) (z : V)

theorem mx : (A * B).x = A.act B.x := rfl
theorem my : (A * B).y = A.act B.y := rfl

@[simp] theorem act_inf : A.act infV = A.x := by simp [Mat.act, infV]
@[simp] theorem act_neg : A.act (-z) = -A.act z := by simp [Mat.act, add_comm]
@[simp] theorem one_act : (1 : Mat).act z = z := by
  change (1 * z.1 + 0 * z.2, 0 * z.1 + 1 * z.2) = z
  simp

theorem act_mul : (A * B).act z = A.act (B.act z) := by
  apply Prod.ext <;> simp only [Mat.act, mx, my] <;> ring

theorem massoc : A * B * C = A * (B * C) := by
  apply Mat.ext <;> simp only [mx, my, act_mul]

@[simp] theorem one_mat : 1 * A = A := by
  apply Mat.ext <;> simp [mx, my]

@[simp] theorem mat_one : A * 1 = A := by
  apply Mat.ext
  · exact act_inf A
  · change A.act (0, 1) = A.y
    simp [Mat.act]

theorem wedge_act (w : V) :
    wedge (A.act z) (A.act w) = A.det * wedge z w := by
  simp only [Mat.det, wedge, Mat.act]
  ring

@[simp] theorem det_mul : (A * B).det = A.det * B.det := wedge_act A B.x B.y

theorem sq_unit {a : ℤ} (h : |a| = 1) : a * a = 1 := by
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp h with rfl | rfl <;> decide

theorem inv_mat (h : |A.det| = 1) : A.inv * A = 1 := by
  change A.inv * A = ⟨(1, 0), (0, 1)⟩
  have hh := sq_unit h
  unfold Mat.det wedge at hh
  apply Mat.ext <;> apply Prod.ext <;>
    simp only [mx, my, Mat.inv, Mat.act, Mat.det, wedge] <;>
    first | ring1 | linear_combination hh

theorem mat_inv (h : |A.det| = 1) : A * A.inv = 1 := by
  change A * A.inv = ⟨(1, 0), (0, 1)⟩
  have hh := sq_unit h
  unfold Mat.det wedge at hh
  apply Mat.ext <;> apply Prod.ext <;>
    simp only [mx, my, Mat.inv, Mat.act, Mat.det, wedge] <;>
    first | ring1 | linear_combination hh

theorem inv_det (h : |A.det| = 1) : |A.inv.det| = 1 := by
  have H := congrArg (fun M : Mat => |M.det|) (inv_mat A h)
  change |(A.inv * A).det| = |(1 : Mat).det| at H
  rw [det_mul, abs_mul, h, mul_one] at H
  exact H.trans (by decide)

def D (a : ℤ) : Mat := ⟨num a, infV⟩
def word : List ℤ → Mat
  | [] => 1
  | a :: w => D a * word w

theorem word_append (w t : List ℤ) : word (w ++ t) = word w * word t := by
  induction w with
  | nil => simp [word]
  | cons a w ih => simp only [List.cons_append, word, ih, massoc]

theorem det_D (a : ℤ) : (D a).det = -1 := by simp [D, Mat.det, wedge, num, infV]

theorem det_word (w : List ℤ) : (word w).det = (-1 : ℤ) ^ w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [word, det_mul, det_D, ih, List.length_cons, pow_succ']

theorem unit_word (w : List ℤ) : |(word w).det| = 1 := by
  simp [det_word, abs_pow]

theorem act_D (a : ℤ) (w : V) : (D a).act w = (a * w.1 + w.2, w.1) := by
  simp [Mat.act, D, num, infV]

def pell (m u v : ℤ) : Mat := ⟨(u, v), (m * v, u)⟩

theorem det_pell (m u v : ℤ) : (pell m u v).det = u^2 - m * v^2 := by
  simp only [Mat.det, wedge, pell]
  ring

/-! ## Convergents and the attracting eigenline -/

def orbit (M : Mat) (w : V) : ℕ → V
  | 0 => w
  | n+1 => M.act (orbit M w n)

noncomputable def ratio (w : V) : ℝ := (w.1 : ℝ) / w.2

def HasLimit (f : ℕ → V) (s : ℝ) : Prop :=
  (∀ᶠ n in atTop, (f n).2 ≠ 0) ∧ Tendsto (fun n => ratio (f n)) atTop (𝓝 s)

/-- For each residue r of the length beyond the pre-period, take the convergents
of b, then n full copies of a, then its first r digits. These finitely many
subsequences partition all convergents from b onward. Denominator zero is ∞. -/
def PICF (b a : List ℤ) (s : ℝ) : Prop :=
  ∀ r : ℕ, r < a.length →
    HasLimit (fun n => (word b).act (orbit (word a) (word (a.take r)).x n)) s

theorem transfer (h : C * A = A * B) (n : ℕ) :
    A.act (orbit B z n) = orbit C (A.act z) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, orbit, ← act_mul, ← h, act_mul, ih]

theorem fixed {s : ℝ} (h : HasLimit (orbit A z) s) :
    ((A.x.2 : ℝ) * s + A.y.2) * s = (A.x.1 : ℝ) * s + A.y.1 := by
  let f := orbit A z
  have t : Tendsto (fun n => ratio (f n)) atTop (𝓝 s) := h.2
  have ts : Tendsto (fun n => ratio (f (n+1))) atTop (𝓝 s) :=
    t.comp (tendsto_add_atTop_nat 1)
  have he : ∀ᶠ n in atTop,
      ((A.x.2 : ℝ) * ratio (f n) + A.y.2) * ratio (f (n+1)) =
      (A.x.1 : ℝ) * ratio (f n) + A.y.1 := by
    have q : ∀ᶠ n in atTop, (f n).2 ≠ 0 := h.1
    filter_upwards [q, (tendsto_add_atTop_nat 1).eventually q] with n hn hn'
    have hq : ((f n).2 : ℝ) ≠ 0 := by exact_mod_cast hn
    have hq' : ((f (n+1)).2 : ℝ) ≠ 0 := by exact_mod_cast hn'
    have hf : f (n+1) = A.act (f n) := rfl
    unfold ratio
    field_simp
    rw [hf]
    simp only [Mat.act, Int.cast_add, Int.cast_mul]
    ring
  exact tendsto_nhds_unique
    ((((tendsto_const_nhds.mul t).add tendsto_const_nhds).mul ts).congr' he)
    ((tendsto_const_nhds.mul t).add tendsto_const_nhds)

theorem pell_form {m : ℤ} {s : ℝ} (hs : s^2 = (m : ℝ)) (hi : Irrational s)
    (h : HasLimit (orbit A z) s) : A = pell m A.x.1 A.x.2 := by
  have he : ((A.x.1 - A.y.2 : ℤ) : ℝ) * s = ((m * A.x.2 - A.y.1 : ℤ) : ℝ) := by
    push_cast
    linear_combination -fixed A z h + (A.x.2 : ℝ) * hs
  have hd : A.x.1 - A.y.2 = 0 := by
    by_contra hn
    apply hi.ne_rational (m * A.x.2 - A.y.1) (A.x.1 - A.y.2)
    exact (eq_div_iff (Int.cast_ne_zero.mpr hn)).mpr ((mul_comm _ _).trans he)
  rw [hd, Int.cast_zero, zero_mul] at he
  have he' : m * A.x.2 - A.y.1 = 0 := by exact_mod_cast he.symm
  apply Mat.ext
  · rfl
  · exact Prod.ext (sub_eq_zero.mp he').symm (sub_eq_zero.mp hd).symm

theorem orbit_ne (h : |A.det| = 1) (hz : z ≠ 0) (n : ℕ) : orbit A z n ≠ 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    intro he
    rw [orbit] at he
    apply ih
    rw [← one_act (orbit A z n), ← inv_mat A h, act_mul, he]
    simp [Mat.act]

theorem first_ne (h : |A.det| = 1) : A.x ≠ 0 := by
  intro he
  simp [Mat.det, wedge, he] at h

/-- The error in the attracting eigendirection decays geometrically in
absolute value, even before division by the integer denominator. -/
theorem attracts {m u v : ℤ} {s : ℝ} (hs : s^2 = (m : ℝ))
    (hu : |(pell m u v).det| = 1) (hg : 1 < |(u : ℝ) + v * s|) (hz : z ≠ 0) :
    HasLimit (orbit (pell m u v) z) s := by
  let f := orbit (pell m u v) z
  let err (w : V) := (w.1 : ℝ) - s * w.2
  let c := (u : ℝ) - v * s
  have hc : |c| < 1 := by
    have hp : |c| * |(u : ℝ) + v * s| = 1 := by
      rw [← abs_mul]
      have he : c * ((u : ℝ) + v * s) = ((pell m u v).det : ℝ) := by
        rw [det_pell]
        dsimp [c]
        push_cast
        linear_combination - (v : ℝ)^2 * hs
      rw [he, ← Int.cast_abs, hu, Int.cast_one]
    nlinarith
  have he (n : ℕ) : err (f n) = c ^ n * err z := by
    induction n with
    | zero => simp [f, orbit]
    | succ n ih =>
      rw [pow_succ', mul_assoc, ← ih]
      change err ((pell m u v).act (f n)) = _
      dsimp [err, Mat.act, pell, c]
      push_cast
      linear_combination - (v : ℝ) * (f n).2 * hs
  have ht : Tendsto (fun n => |err (f n)|) atTop (𝓝 0) := by
    simp_rw [he, abs_mul, abs_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg c) hc).mul_const |err z|
  have hq : ∀ᶠ n in atTop, (f n).2 ≠ 0 := by
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    intro hn'
    have hnz : (f n).1 ≠ 0 := fun hp =>
      orbit_ne _ z hu hz n (Prod.ext hp hn')
    change |err (f n)| < 1 at hn
    simp [err, hn', ← Int.cast_abs] at hn
    exact (not_lt_of_ge (Int.one_le_abs hnz)) (by exact_mod_cast hn)
  refine ⟨hq, tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht)⟩
  filter_upwards [hq] with n hn
  change dist (ratio (f n)) s ≤ |err (f n)|
  have hb : (1 : ℝ) ≤ |((f n).2 : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [Real.dist_eq, ratio, div_sub' (Int.cast_ne_zero.mpr hn), abs_div, mul_comm _ s]
  exact div_le_self (abs_nonneg _) hb

theorem large {u v : ℤ} {s : ℝ} (hs : 0 < s) (h : 0 < v ∧ v ≤ u ∨ v < 0 ∧ u ≤ v) :
    1 < |(u : ℝ) + v * s| := by
  rcases h with ⟨hv, hu⟩ | ⟨hv, hu⟩
  · have hu' : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    exact lt_of_lt_of_le (lt_add_of_le_of_pos hu' (by positivity)) (le_abs_self _)
  · have hu' : (u : ℝ) ≤ -1 := by exact_mod_cast (show u ≤ -1 by omega)
    have hv' : (v : ℝ) < 0 := by exact_mod_cast hv
    exact lt_of_lt_of_le (by linarith [mul_neg_of_neg_of_pos hv' hs]) (neg_le_abs _)

theorem orientation {m u v : ℤ} {s : ℝ} (hm : 2 ≤ m)
    (hs : s^2 = (m : ℝ)) (hp : 0 < s) (hi : Irrational s)
    (hu : |(pell m u v).det| = 1) (hz : z ≠ 0)
    (h : HasLimit (orbit (pell m u v) z) s) :
    0 < v ∧ v ≤ u ∨ v < 0 ∧ u ≤ v := by
  have hb : v ≠ 0 := by
    rintro rfl
    have hu' : u = 1 ∨ u = -1 := by
      rw [det_pell, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, abs_of_nonneg (sq_nonneg _)] at hu
      exact eq_or_eq_neg_of_sq_eq_sq _ _ (by simpa using hu)
    have hc (n : ℕ) : ratio (orbit (pell m u 0) z n) = ratio z := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [orbit, ← ih]
        rcases hu' with rfl | rfl <;> simp [ratio, pell, Mat.act]
    exact hi.ne_rational z.1 z.2
      (tendsto_nhds_unique (h.2.congr' (.of_forall hc)) tendsto_const_nhds)
  have he : v^2 ≤ u^2 := by
    have ha := hu
    rw [det_pell] at ha
    nlinarith [(abs_le.mp ha.le).1, sq_pos_of_ne_zero hb,
      mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg v)]
  by_contra hn
  have hop : 0 < -v ∧ -v ≤ u ∨ -v < 0 ∧ u ≤ -v := by
    have : |v| ≤ |u| := sq_le_sq.mp he
    rw [abs_eq_max_neg, abs_eq_max_neg] at this
    omega
  have hg : 1 < |(u : ℝ) + v * (-s)| := by
    simpa using large hp hop
  have heq := tendsto_nhds_unique h.2
    (attracts z (by rw [neg_sq, hs] : (-s)^2 = (m : ℝ)) hu hg hz).2
  linarith

/-! ## Farey walks, with representatives of either sign -/

inductive Walk : ℕ → V → V → Prop
  | stop {x y : V} : x = y ∨ x = -y → Walk 0 x y
  | step {n : ℕ} {x y z : V} : |wedge x y| = 1 → Walk n y z → Walk (n+1) x z

variable {x y w : V} {n i j : ℕ}

theorem Walk.refl (x : V) : Walk 0 x x := .stop (.inl rfl)

theorem Walk.edge (h : |wedge x y| = 1) : Walk 1 x y :=
  .step h (.refl _)

theorem neg_wedge (x y : V) : wedge (-x) y = -wedge x y := by
  simp only [wedge, Prod.fst_neg, Prod.snd_neg]
  ring

theorem Walk.negLeft (h : Walk n x y) : Walk n (-x) y := by
  cases h with
  | stop he => rcases he with rfl | rfl <;> apply Walk.stop <;> simp
  | step ha ht => exact .step (by rw [neg_wedge, abs_neg]; exact ha) ht

theorem Walk.trans (h : Walk i x y) (t : Walk j y w) : Walk (i+j) x w := by
  induction h with
  | stop he =>
    rw [zero_add]
    rcases he with rfl | rfl
    · exact t
    · exact t.negLeft
  | step ha _ ih => rw [Nat.succ_add]; exact .step ha (ih t)

theorem Walk.negRight (h : Walk n x y) : Walk n x (-y) :=
  h.trans (Walk.stop (.inr (neg_neg y).symm))

theorem Walk.map (h : Walk n x y) {M : Mat} (hu : |M.det| = 1) :
    Walk n (M.act x) (M.act y) := by
  induction h with
  | stop he => rcases he with rfl | rfl <;> apply Walk.stop <;> simp
  | step ha _ ih => exact .step (by rw [wedge_act, abs_mul, hu, ha, mul_one]) ih

theorem word_walk (t : List ℤ) : Walk t.length infV (word t).x := by
  induction t with
  | nil => exact .refl _
  | cons a t ih =>
    rw [word, mx]
    have h := ih.map (M := D a) (by simp [det_D])
    rw [act_inf] at h
    exact .step (by simp [D, infV, num, wedge]) h

def side (a : ℤ) (x : V) := (x.1 - a * x.2) * x.2

theorem no_jump {a : ℤ} (ha : |wedge x y| = 1)
    (hx : side a x < 0) : side a y ≤ 0 := by
  by_contra! hy
  let c := (x.1 - a * x.2) * y.2
  let d := (y.1 - a * y.2) * x.2
  have he : c * d < 0 := by
    rw [show c * d = side a x * side a y by unfold side c d; ring]
    exact mul_neg_of_neg_of_pos hx hy
  rw [show wedge x y = c - d by unfold wedge c d; ring] at ha
  have := abs_le.mp ha.le
  rcases mul_neg_iff.mp he with h | h <;> omega

theorem Walk.cross (h : Walk n x y) {a : ℤ} (hx : side a x ≤ 0) (hy : 0 ≤ side a y) :
    ∃ i j w, i+j = n ∧ Walk i x w ∧ Walk j w y ∧ side a w = 0 := by
  induction h with
  | @stop x y he =>
    refine ⟨0, 0, x, rfl, .refl _, .stop he, le_antisymm hx ?_⟩
    rcases he with rfl | rfl
    · exact hy
    · rw [show side a (-y) = side a y by simp only [side, Prod.fst_neg, Prod.snd_neg]; ring]; exact hy
  | @step n x u y ha ht ih =>
    rcases hx.eq_or_lt with he | hl
    · exact ⟨0, n+1, x, zero_add _, .refl _, .step ha ht, he⟩
    obtain ⟨i,j,w,hij,h₁,h₂,hw⟩ := ih (no_jump ha hl) hy
    exact ⟨i+1, j, w, by omega, .step ha h₁, h₂, hw⟩

theorem Walk.rotate {M : Mat} (hu : |M.det| = 1) (h : Walk i x w) (t : Walk j w (M.act x)) :
    Walk (i+j) w (M.act w) := by
  rw [add_comm]
  exact t.trans (h.map hu)

theorem rotated_hit {M : Mat} (hu : |M.det| = 1) (h : Walk n x (M.act x))
    {a : ℤ} (hx : side a x ≤ 0) (hy : 0 ≤ side a (M.act x)) :
    ∃ w, Walk n w (M.act w) ∧ side a w = 0 := by
  obtain ⟨i,j,w,rfl,h₁,h₂,hw⟩ := h.cross hx hy
  exact ⟨w, h₁.rotate hu h₂, hw⟩

theorem Walk.primitive (h : Walk n x y) (hn : 0 < n) :
    ∃ t, |wedge x t| = 1 := by
  cases h with
  | stop => omega
  | step ha _ => exact ⟨_, ha⟩

theorem factor_one {a b : ℤ} (h : |a * b| = 1) : a = 1 ∨ a = -1 := by
  rw [abs_mul] at h
  have hb : 1 ≤ |b| := Int.one_le_abs (by intro he; simp [he] at h)
  apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp
  have ha : 1 ≤ |a| := Int.one_le_abs (by intro he; simp [he] at h)
  nlinarith

theorem identify {a : ℤ} (h : Walk n x y) (hn : 0 < n) (hx : side a x = 0) :
    (x = infV ∨ x = -infV) ∨ (x = num a ∨ x = -num a) := by
  obtain ⟨t, ht⟩ := h.primitive hn
  unfold wedge at ht
  rcases mul_eq_zero.mp hx with he | he
  · have he' := sub_eq_zero.mp he
    rw [he', show a * x.2 * t.2 - x.2 * t.1 = x.2 * (a * t.2 - t.1) by ring] at ht
    right
    rcases factor_one ht with hq | hq <;> simp [Prod.ext_iff, num, he', hq]
  · rw [he, zero_mul, sub_zero] at ht
    left
    rcases factor_one ht with hp | hp <;> simp [Prod.ext_iff, infV, he, hp]

theorem reSign {M : Mat} (h : Walk n x (M.act x)) (he : x = y ∨ x = -y) :
    Walk n y (M.act y) := by
  rcases he with rfl | rfl
  · exact h
  · simpa using h.negLeft.negRight

/-! A finite substitute for extending the walk to both infinite ends:
minimize the denominator over admissible starting points. -/

theorem small_error {r q k : ℤ} (he : |r| ≤ |q|) (hk : 1 ≤ k) :
    r * q ≤ k * q^2 := by
  calc
    _ ≤ |r * q| := le_abs_self _
    _ = |r| * |q| := abs_mul _ _
    _ ≤ |q| * |q| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ = q^2 := by rw [← sq, sq_abs]
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) hk

theorem anchor {m u v : ℤ} (hv : 0 < v) (hu : v < u) (hd : |(pell m u v).det| = 1)
    (h : Walk n x ((pell m u v).act x)) :
    ∃ w, Walk n w ((pell m u v).act w) ∧ side (-1) w = 0 := by
  classical
  let M := pell m u v
  have hex : ∃ k : ℕ, ∃ t : V, Walk n t (M.act t) ∧ t.2.natAbs = k :=
    ⟨_, x, h, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec hex
  have hmin (z : V) (hz : Walk n z (M.act z)) : |t.2| ≤ |z.2| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, he]
    exact_mod_cast (Nat.find_min' hex (m := z.2.natAbs) ⟨z, hz, rfl⟩)
  let r := M.inv.act t
  have hr : M.act r = t := by
    dsimp [r]
    rw [← act_mul, mat_inv M hd, one_act]
  have hw : Walk n r (M.act r) := by
    have H := ht.map (inv_det M hd)
    rw [← act_mul, inv_mat M hd, one_act] at H
    rw [hr]
    exact H
  have hx : side (-1) r ≤ 0 := by
    have hb := small_error (hmin r hw) (show 1 ≤ u - v by omega)
    have hh : v * side (-1) r = t.2 * r.2 - (u - v) * r.2^2 := by
      conv_rhs => lhs; lhs; rw [← hr]
      dsimp only [M, pell, Mat.act, side]
      ring
    exact nonpos_of_mul_nonpos_right (hh.le.trans (sub_nonpos.mpr hb)) hv
  rcases le_total 0 (side (-1) t) with ha | ha
  · exact rotated_hit hd hw hx (by rwa [hr])
  have hy : 0 ≤ side (-1) (M.act t) := by
    have hm : |M.det * t.2| ≤ |(M.act t).2| := by
      rw [abs_mul, show |M.det| = 1 from hd, one_mul]
      exact hmin _ (ht.map hd)
    have hb := small_error hm (show 1 ≤ u + v by omega)
    have hh : v * side (-1) (M.act t) =
        (u+v) * (M.act t).2^2 - M.det * t.2 * (M.act t).2 := by
      dsimp only [M, pell, Mat.act, Mat.det, wedge, side]
      ring
    exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hb).trans hh.ge) hv
  exact rotated_hit hd ht ha hy

theorem farey_short {m u v : ℤ} (hv : 0 < v) (hu : v ≤ u) (hd : |(pell m u v).det| = 1)
    (hn : 0 < n) (h : Walk n x ((pell m u v).act x)) :
    ∃ k ≤ n, Walk k infV (u, v) := by
  rcases hu.eq_or_lt with he | hl
  · subst u
    have hh : |v * (v - m * v)| = 1 := by rw [det_pell] at hd; convert hd using 2; ring
    have hh' : v = 1 := by have := factor_one hh; omega
    exact ⟨1, hn, .edge (by simp [infV, wedge, hh'])⟩
  let M := pell m u v
  obtain ⟨w, hw, hw'⟩ := anchor hv hl hd h
  rcases identify hw hn hw' with hin | hm
  · have hh := reSign hw hin
    rw [act_inf] at hh
    exact ⟨n, le_rfl, hh⟩
  have hminus := reSign hw hm
  have hpos : 0 ≤ side 1 (M.act (num (-1))) := by
    have hb : (pell m u v).det ≤ (u-v)^2 := by
      have ha := (abs_le.mp hd.le).2
      have ht : 1 ≤ u-v := by omega
      nlinarith
    have he : v * side 1 (M.act (num (-1))) =
        ((u-v)^2 - (pell m u v).det) * (u-v) := by
      rw [det_pell]
      dsimp [M, pell, side, Mat.act, num]
      ring
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl.le)).trans he.ge) hv
  obtain ⟨i,j,z,hij,hi,hj,hz⟩ := hminus.cross (by decide : side 1 (num (-1)) ≤ 0) hpos
  have ht := hi.rotate hd hj
  rcases identify ht (by omega) hz with hin | hp
  · have hh := reSign ht hin
    rw [act_inf] at hh
    exact ⟨i+j, hij.le, hh⟩
  have hed : |wedge (num (-1)) z| = 2 := by
    rcases hp with rfl | rfl <;> decide
  have hlen : 2 ≤ i := by
    cases hi with
    | stop he => rcases hp with rfl | rfl <;> revert he <;> decide
    | step ha hb =>
      cases hb with
      | stop he =>
        rcases he with rfl | rfl
        · omega
        · rw [show wedge (num (-1)) (-z) = -wedge (num (-1)) z by
            simp only [wedge, Prod.fst_neg, Prod.snd_neg]; ring, abs_neg] at ha
          omega
      | step => omega
  have hin : Walk 1 infV z := .edge (by rcases hp with rfl | rfl <;> decide)
  have hout := (Walk.edge (show |wedge (num (-1)) infV| = 1 by decide)).map hd
  rw [act_inf] at hout
  exact ⟨1+j+1, by omega, (hin.trans hj).trans hout⟩

/-! ## Shortening to large digits -/

def Regular (t : List ℤ) := ∀ a ∈ t, 2 ≤ |a|

theorem simplify_pair (b a : ℤ) (ha : |a| < 2) (t : List ℤ) :
    ∃ k ≤ t.length + 1, Walk k infV (word (b :: a :: t)).x := by
  let M := D b * D a
  have hm : |M.det| = 1 := by simp [M, det_D]
  have hw := (word_walk t).map hm
  rw [act_inf] at hw
  have he : (word (b :: a :: t)).x = M.act (word t).x := by
    rw [word, word, ← massoc]
    rfl
  rw [he]
  by_cases haz : a = 0
  · subst a
    have hh : M.x = infV := by simp [M, mx, D, Mat.act, num, infV]
    rw [hh] at hw
    exact ⟨_, by omega, hw⟩
  have he' : Walk 1 infV M.x := by
    apply Walk.edge
    change |wedge infV ((D b).act (num a))| = 1
    have hb := Int.one_le_abs haz
    simpa [infV, wedge, act_D, num] using (show |a| = 1 by omega)
  exact ⟨1 + t.length, by omega, he'.trans hw⟩

theorem regular_word (h : Walk n infV x) :
    ∃ w : List ℤ, w.length ≤ n ∧ Regular w.tail ∧ ((word w).x = x ∨ (word w).x = -x) := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases h with
    | stop he => exact ⟨[], le_rfl, by simp [Regular], he⟩
    | @step n _ y _ ha ht =>
      have hy : ∃ b, Walk n ((D b).act infV) x := by
        have hq : |y.2| = 1 := by simpa [wedge, infV] using ha
        rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hq with hq | hq
        · exact ⟨y.1, by rw [act_inf, show (D y.1).x = y from Prod.ext rfl hq.symm]; exact ht⟩
        · exact ⟨-y.1, by rw [act_inf, show (D (-y.1)).x = -y by
                            simp [D, num, Prod.ext_iff, hq]]; exact ht.negLeft⟩
      obtain ⟨b, hb⟩ := hy
      have hd : |(D b).det| = 1 := by simp [det_D]
      have hw := hb.map (inv_det _ hd)
      rw [← act_mul, inv_mat _ hd, one_act] at hw
      obtain ⟨w, hw₁, hw₂, hw₃⟩ := ih _ (Nat.lt_succ_self n) hw
      have he : (word (b :: w)).x = x ∨ (word (b :: w)).x = -x := by
        rw [word, mx]
        rcases hw₃ with hw₃ | hw₃ <;>
          simp only [hw₃, act_neg, ← act_mul, mat_inv _ hd, one_act] <;> simp
      by_cases hg : Regular w
      · exact ⟨b :: w, by simpa using hw₁, hg, he⟩
      cases w with
      | nil => simp [Regular] at hg
      | cons a t =>
        have ha' : |a| < 2 := by
          by_contra! hle
          exact hg (by simpa [Regular] using And.intro hle (show Regular t from hw₂))
        obtain ⟨k, hk, hwalk⟩ := simplify_pair b a ha' t
        have hwalk' : Walk k infV x := by
          rcases he with he | he
          · rwa [he] at hwalk
          · simpa [he] using hwalk.negRight
        simp only [List.length_cons] at hw₁
        obtain ⟨u, h₁, h₂⟩ := ih k (by omega) hwalk'
        exact ⟨u, by omega, h₂⟩

theorem growth (t : List ℤ) (ht : Regular t) : |(word t).x.2| < |(word t).x.1| := by
  induction t with
  | nil => decide
  | cons a t ih =>
    have h := ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))
    have ha := ht a (by simp)
    rw [word, mx, act_D]
    have hi := abs_sub_le (a * (word t).x.1 + (word t).x.2) 0 (word t).x.2
    rw [add_sub_cancel_right, sub_zero, zero_sub, abs_neg, abs_mul] at hi
    nlinarith [abs_nonneg (word t).x.1]

def Mat.tr (A : Mat) : Mat := ⟨(A.x.1, A.y.1), (A.x.2, A.y.2)⟩

theorem reverse_word (t : List ℤ) : word t.reverse = (word t).tr := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons, word_append, ih, word, word, word, mat_one]
    apply Mat.ext <;> apply Prod.ext <;> simp only [Mat.tr, mx, my, Mat.act, D, num, infV] <;> ring

theorem prev_bound (t : List ℤ) (ht : Regular t) :
    |(word t).y.1| < |(word t).x.1| := by
  have h := growth t.reverse (by simpa [Regular] using ht)
  rw [reverse_word] at h
  exact h

/-! ## Lengthening at the front

Use [b+1, -1, 1-a, -t] in place of [b, a, t].
The new second digit is again different from 1. -/

theorem sign_word (t : List ℤ) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (word (t.map Neg.neg)).x = (e * (word t).x.1, -e * (word t).x.2) ∧
      (word (t.map Neg.neg)).y = (-e * (word t).y.1, e * (word t).y.2) := by
  induction t with
  | nil => exact ⟨1, Or.inl rfl, by decide, by decide⟩
  | cons a t ih =>
    obtain ⟨e, he, hx, hy⟩ := ih
    refine ⟨-e, by omega, ?_, ?_⟩
    · apply Prod.ext <;> simp only [List.map_cons, word, mx, act_D, hx] <;> ring
    · apply Prod.ext <;> simp only [List.map_cons, word, my, act_D, hy]
      ring

def pad : List ℤ → List ℤ
  | [] => [-1]
  | a :: t => -1 :: (1-a) :: t.map Neg.neg

def Ready (t : List ℤ) : Prop :=
  0 ∉ t ∧ (∀ r, t ≠ 1 :: r) ∧ |(word t).y.1| ≤ |(word t).x.1|

theorem pad_ready (t : List ℤ) (ht : Ready t) : Ready (pad t) := by
  cases t with
  | nil => exact ⟨by simp [pad], by simp [pad], by decide⟩
  | cons a t =>
    obtain ⟨h₁,h₂,h₃⟩ := ht
    obtain ⟨e, he, hx, hy⟩ := sign_word t
    refine ⟨?_, by simp [pad], ?_⟩
    · have hne : a ≠ 1 := fun ha => h₂ t (by rw [ha])
      have hn : 0 ∉ t := fun h => h₁ (by simp [h])
      simp [pad, List.mem_map, hn, show (0 : ℤ) ≠ 1-a by omega]
    · have hq : (word (pad (a :: t))).x.1 = e * (word (a :: t)).x.1 := by
        simp only [pad, word, mx, act_D, hx]
        ring
      have hp : (word (pad (a :: t))).y.1 = -e * (word (a :: t)).y.1 := by
        simp only [pad, word, my, act_D, hy]
        ring
      rw [hq, hp, abs_mul, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)

theorem pad_value (b : ℤ) (t : List ℤ) :
    (word ((b+1) :: pad t)).x = (word (b :: t)).x ∨
    (word ((b+1) :: pad t)).x = -(word (b :: t)).x := by
  cases t with
  | nil =>
    right
    simp [pad, word, mx, D, num, infV, Mat.act]
  | cons a t =>
    obtain ⟨e, he, hx, _⟩ := sign_word t
    rcases he with rfl | rfl
    · left
      apply Prod.ext <;> simp only [pad, word, mx, act_D, hx] <;> ring
    · right
      apply Prod.ext <;> simp only [pad, word, mx, act_D, hx, Prod.fst_neg, Prod.snd_neg] <;> ring

def Fits (n : ℕ) (u v : ℤ) : Prop :=
  ∃ (b : ℤ) (t : List ℤ), t.length + 1 = n ∧ 1 ≤ b ∧ Ready t ∧
    ((word (b :: t)).x = (u, v) ∨ (word (b :: t)).x = -(u, v))

theorem Fits.succ {u v : ℤ} (h : Fits n u v) : Fits (n+1) u v := by
  obtain ⟨b,t,rfl,hb,ht,hx⟩ := h
  refine ⟨b+1, pad t, ?_, by omega, pad_ready t ht, ?_⟩
  · cases t <;> simp [pad]
  · rcases pad_value b t with hp | hp <;> rcases hx with hx | hx <;> simp [hp, hx]

theorem fit_word {u v : ℤ} (hv : 0 < v) (hu : v ≤ u) (h : Walk i infV (u,v))
    (hi : i ≤ n) : Fits n u v := by
  obtain ⟨w, hw, hr, hx⟩ := regular_word h
  have hf : Fits w.length u v := by
    cases w with
    | nil =>
      change (1, (0 : ℤ)) = (u, v) ∨ ((1, 0) : V) = -(u, v) at hx
      simp [Prod.ext_iff] at hx
      omega
    | cons b t =>
      change Regular t at hr
      have hg := growth t hr
      have hb : 1 ≤ b := by
        rw [word, mx, act_D] at hx
        simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at hx
        rcases hx with ⟨hp,hq⟩ | ⟨hp,hq⟩ <;> rw [hq] at hp hg
        · rw [abs_of_pos hv] at hg
          nlinarith [(abs_lt.mp hg).2]
        · rw [abs_neg, abs_of_pos hv] at hg
          nlinarith [(abs_lt.mp hg).1]
      refine ⟨b,t,rfl,hb,⟨?_,?_,(prev_bound t hr).le⟩,hx⟩
      · intro he
        have := hr 0 he
        simp at this
      · rintro r rfl
        have := hr 1 (by simp)
        simp at this
  exact Nat.le_induction hf (fun _ _ h' => h'.succ) _ (hw.trans hi)

/-! ## Completing the period -/

/-- The missing matrix is unimodular of determinant -1 and its second
column is infinity, so it is exactly one digit. -/
theorem finish_digit {W P : Mat} (hw : |W.det| = 1) (he : W.x = P.x)
    (hd : W.det = P.det) (b : ℤ)
    (hne : |W.y.2| < |(P.act (num b)).2|) :
    ∃ c : ℤ, c ≠ 0 ∧ W * D c = P * D b := by
  let T := W.inv * (P * D b)
  have ht : W * T = P * D b := by
    unfold T
    rw [← massoc, mat_inv _ hw, one_mat]
  have hy : T.y = infV := by
    change W.inv.act (P.act infV) = infV
    rw [act_inf, ← he, ← act_inf W, ← act_mul, inv_mat _ hw, one_act]
  have hh : T.det = -1 := by
    have hu : W.det ≠ 0 := by intro h; simp [h] at hw
    apply mul_left_cancel₀ hu
    rw [← det_mul, ht, det_mul, det_D, hd]
  have hm : T = D T.x.1 := by
    have hq : T.x.2 = 1 := by simpa [Mat.det, hy, wedge, infV] using hh
    exact Mat.ext (Prod.ext rfl hq) hy
  have hg : W * D T.x.1 = P * D b := (congrArg (W * ·) hm.symm).trans ht
  refine ⟨_, ?_, hg⟩
  intro h
  rw [h] at hg
  have hh' : W.act (num 0) = P.act (num b) := congrArg Mat.x hg
  have h0 : W.act (num 0) = W.y := by simp [Mat.act, num]
  rw [← hh', h0] at hne
  exact (lt_irrefl _ hne)

theorem close_period {m u v : ℤ} {s : ℝ} (hs : s^2 = (m : ℝ)) (hp : 0 < s)
    (ho : 0 < v ∧ v ≤ u ∨ v < 0 ∧ u ≤ v)
    (b : ℤ) (t : List ℤ) (hb : 1 ≤ b) (ht : Ready t)
    (hx : (word (b :: t)).x = (u, v))
    (hd : (pell m u v).det = (-1 : ℤ) ^ (t.length + 1)) :
    ∃ a : List ℤ, a.length = t.length + 1 ∧ 0 ∉ a ∧ PICF [b] a s := by
  let W := word (b :: t)
  let P := pell m u v
  have hw : |W.det| = 1 := unit_word _
  have he : W.det = P.det := (det_word _).trans hd.symm
  have hd' : |P.det| = 1 := he ▸ hw
  have h₁ : |W.y.2| ≤ |W.x.2| := by
    dsimp only [W]
    rw [word, my, mx, act_D, act_D]
    exact ht.2.2
  have h₂ : |W.x.2| < |(P.act (num b)).2| := by
    change |(word (b :: t)).x.2| < |v * b + u * 1|
    rw [hx, mul_one]
    change |v| < |v * b + u|
    rcases ho with ⟨hv, hu⟩ | ⟨hv, hu⟩
    · rw [abs_of_pos hv]
      exact lt_of_lt_of_le (by nlinarith) (le_abs_self _)
    · rw [abs_of_neg hv]
      exact lt_of_lt_of_le (by nlinarith) (neg_le_abs _)
  obtain ⟨c,hc,hc'⟩ := finish_digit hw hx he b (h₁.trans_lt h₂)
  let a := t ++ [c]
  have ha : P * word [b] = word [b] * word a := by
    change word (b :: t) * D c = P * D b at hc'
    rw [word, massoc] at hc'
    simp only [a, word_append, word, mat_one, hc']
  refine ⟨a, by simp [a], by simp [a, ht.1, Ne.symm hc], ?_⟩
  intro r _
  simp_rw [transfer _ _ _ _ ha]
  have hz : (word [b]).act (word (a.take r)).x ≠ 0 := by
    rw [← mx, ← word_append]
    exact first_ne _ (unit_word _)
  exact attracts _ hs hd' (large hp ho) hz

theorem solve_pell {m u v : ℤ} {s : ℝ} (hs : s^2 = (m : ℝ)) (hp : 0 < s)
    (hv : 0 < v) (hu : v ≤ u) (hn : 0 < n) (hd : (pell m u v).det = (-1 : ℤ)^n)
    (h : Walk n x ((pell m u v).act x)) :
    ∃ (b : ℤ) (a : List ℤ), 1 ≤ b ∧ a.length = n ∧ 0 ∉ a ∧ PICF [b] a s := by
  obtain ⟨i,hi,hw⟩ := farey_short hv hu (by simp [hd, abs_pow]) hn h
  obtain ⟨b,t,ht,hb,hr,hx⟩ := fit_word hv hu hw hi
  rw [← ht] at hd ⊢
  refine ⟨b, ?_⟩
  suffices ∃ a : List ℤ, a.length = t.length + 1 ∧ 0 ∉ a ∧ PICF [b] a s by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,hb,ha⟩
  rcases hx with hx | hx
  · exact close_period hs hp (.inl ⟨hv,hu⟩) b t hb hr hx hd
  · have hd' : (pell m (-u) (-v)).det = (-1 : ℤ)^(t.length+1) := by
      simpa [det_pell] using hd
    exact close_period hs hp (.inr ⟨by omega,by omega⟩) b t hb hr hx hd'

/-- Yoshizaki's closing question. No restrictions on the digits of the
original expansion, or on minimality of the period or the pre-period. -/
theorem nondegenerate (m N ℓ : ℕ) (hm : 0 < m) (hm' : ¬IsSquare m)
    (_hN : 0 < N) (hℓ : 0 < ℓ) (b a : List ℤ) (_hb : b.length = N) (ha : a.length = ℓ)
    (h : PICF b a (Real.sqrt m)) :
    ∃ (c : ℤ) (t : List ℤ), 1 ≤ c ∧ t.length = ℓ ∧ 0 ∉ t ∧ PICF [c] t (Real.sqrt m) := by
  have hs : (Real.sqrt m)^2 = ((m : ℤ) : ℝ) := by
    simp
  have hp : 0 < Real.sqrt m := by positivity
  have hi := irrational_sqrt_natCast_iff.mpr hm'
  have hm₂ : (2 : ℤ) ≤ m := by
    have h₁ : m ≠ 1 := fun he => hm' ⟨1, by simp [he]⟩
    omega
  let E := word b * word a * (word b).inv
  have he : E * word b = word b * word a := by
    unfold E
    rw [massoc, inv_mat _ (unit_word b), mat_one]
  have hd : E.det = (-1 : ℤ)^ℓ := by
    have hne : (word b).det ≠ 0 := by
      intro hh
      have := unit_word b
      simp [hh] at this
    apply mul_right_cancel₀ hne
    rw [← det_mul, he, det_mul, det_word a, ha, mul_comm]
  have hu : |E.det| = 1 := by simp [hd, abs_pow]
  have hl : HasLimit (orbit E (word b).x) (Real.sqrt m) := by
    have hh := h 0 (by omega)
    simp_rw [transfer _ _ _ _ he] at hh
    simpa only [List.take_zero, show (word []).x = infV from rfl, act_inf] using hh
  have hw : Walk ℓ (word b).x (E.act (word b).x) := by
    have hh := (word_walk a).map (unit_word b)
    rw [ha, act_inf, ← mx, ← he, mx] at hh
    exact hh
  have hf := pell_form E _ hs hi hl
  rw [hf] at hd hu hl hw
  rcases orientation _ hm₂ hs hp hi hu (first_ne _ (unit_word b)) hl with ⟨hv,hv'⟩ | ⟨hv,hv'⟩
  · exact solve_pell hs hp hv hv' hℓ hd hw
  · have hd' : (pell m (-E.x.1) (-E.x.2)).det = (-1 : ℤ)^ℓ := by
      simpa [det_pell] using hd
    apply solve_pell (x := (word b).x) hs hp (by omega) (by omega) hℓ hd'
    rw [show (pell m (-E.x.1) (-E.x.2)).act (word b).x =
          -((pell m E.x.1 E.x.2).act (word b).x) by simp [pell, Mat.act, add_comm]]
    exact hw.negRight


end Yoshizaki
