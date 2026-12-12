import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Sharp normalized Randić bound for claw-free graphs
Ilić, Problem 3.5, first question. The index is the half-sum over
ordered adjacent pairs. No isolated vertices are allowed.
-/

open Finset SimpleGraph
noncomputable section

namespace RandicClawFree

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every triple of distinct neighbors contains an adjacent pair. -/
def ClawFree : Prop :=
  ∀ ⦃u v w z⦄, G.Adj u v → G.Adj u w → G.Adj u z →
    v ≠ w → v ≠ z → w ≠ z → G.Adj v w ∨ G.Adj v z ∨ G.Adj w z

def D (v : V) : ℝ := G.degree v

def wt (v w : V) : ℝ := 1 / Real.sqrt (D G v * D G w)

def randic : ℝ := (∑ v, ∑ w ∈ G.neighborFinset v, wt G v w) / 2

def ratios : Set ℝ :=
  {r | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
    (_ : DecidableRel H.Adj), H.Connected ∧ 2 ≤ Fintype.card W ∧
    ClawFree H ∧ r = randic H / (Fintype.card W : ℝ)}

private lemma reverse_sum (f : V → V → ℝ) :
    (∑ v, ∑ w ∈ G.neighborFinset v, f v w) =
    ∑ w, ∑ v ∈ G.neighborFinset w, f v w := by
  simp only [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj v w
  · simp [h, h.symm]
  · simp [h, show ¬ G.Adj w v from fun h' => h h'.symm]

/-! ## Lower bound: decompose the deficit into oriented edge losses. -/

private def loss (t : ℝ) : ℝ := (max 0 (1 - Real.sqrt t)) ^ 2

private lemma loss_nn (t : ℝ) : 0 ≤ loss t := sq_nonneg _

private lemma loss_le (t : ℝ) : loss t ≤ 1 := by
  have h : max 0 (1 - Real.sqrt t) ≤ 1 := max_le (by norm_num) (by linarith [Real.sqrt_nonneg t])
  unfold loss
  nlinarith [le_max_left (0:ℝ) (1 - Real.sqrt t)]

private lemma loss_anti {s t : ℝ} (h : s ≤ t) : loss t ≤ loss s :=
  pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_left (Real.sqrt_le_sqrt h) _)) _

private lemma loss_small {t : ℝ} (h : t ≤ 1) : loss t = (1 - Real.sqrt t)^2 := by
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_one] at h'
  rw [loss, max_eq_right (sub_nonneg.mpr h')]

private lemma loss_big {t : ℝ} (h : 1 ≤ t) : loss t = 0 := by
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_one] at h'
  rw [loss, max_eq_left (sub_nonpos.mpr h')]
  norm_num

private lemma edge_id_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) :
    loss (a/b) / a + loss (b/a) / b = 1/a + 1/b - 2 * (1 / Real.sqrt (a*b)) := by
  rw [loss_small ((div_le_one hb).mpr h), loss_big ((one_le_div ha).mpr h),
    Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt hb.le
  field_simp
  generalize Real.sqrt a = x at ea ⊢
  generalize Real.sqrt b = y at eb ⊢
  rw [← ea, ← eb]
  ring

private lemma edge_id {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    loss (a/b) / a + loss (b/a) / b = 1/a + 1/b - 2 * (1 / Real.sqrt (a*b)) := by
  rcases le_total a b with h|h
  · exact edge_id_aux ha hb h
  · rw [add_comm, edge_id_aux hb ha h, mul_comm b, add_comm (1/b)]

private def x (v : V) : ℝ :=
  (∑ w ∈ G.neighborFinset v, loss (D G v / D G w)) / D G v

private lemma sum_x (hp : ∀ v, 0 < D G v) :
    ∑ v, x G v = Fintype.card V - 2 * randic G := by
  let f := fun v w => loss (D G v / D G w) / D G v - 1 / D G v
  have h : (∑ v, ∑ w ∈ G.neighborFinset v, f v w) = (∑ v, x G v) - Fintype.card V := by
    have e (v : V) : (∑ w ∈ G.neighborFinset v, f v w) = x G v - 1 := by
      simp only [f, x, sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul,
        card_neighborFinset_eq_degree]
      unfold D at *
      field_simp [(hp v).ne']
    simp [e, sum_sub_distrib]
  have e : (∑ v, ∑ w ∈ G.neighborFinset v, (f v w + f w v)) =
      -2 * ∑ v, ∑ w ∈ G.neighborFinset v, wt G v w := by
    simp only [mul_sum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    unfold f wt
    linarith [edge_id (hp v) (hp w)]
  simp only [sum_add_distrib] at e
  rw [← reverse_sum G f, h] at e
  unfold randic
  linarith

/-- Coefficient for the quadratic clique bound, adjusted at leaves. -/
private def q (d : ℝ) : ℝ := if d = 1 then 1 else 3 / (2*d)

/-- The nonnegative multiplier Q on the outgoing loss of a vertex. -/
private def cap (v : V) : ℝ :=
  max 0 (2*q (D G v) - q (D G v)^2 * (1 + D G v * (1 - x G v)))

private lemma cap_nn (v : V) : 0 ≤ cap G v := le_max_left _ _

private lemma cost (hp : ∀ v, 0 < D G v) (v : V) :
    1 + D G v * (1 - x G v) =
    1 + ∑ w ∈ G.neighborFinset v, (1 - loss (D G v / D G w)) := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, mul_one]
  change _ = 1 + (D G v - _)
  rw [x, mul_sub, mul_one, mul_div_cancel₀ _ (hp v).ne']

private lemma x_bounds (hp : ∀ v, 0 < D G v) (v : V) :
    0 ≤ x G v ∧ x G v ≤ 1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => loss_nn _) (hp v).le
  · have h := cost G hp v
    have e : 0 ≤ ∑ w ∈ G.neighborFinset v, (1 - loss (D G v / D G w)) :=
      sum_nonneg fun _ _ => sub_nonneg.mpr (loss_le _)
    by_contra! h'
    nlinarith [hp v]

private lemma cap_bound (hp : ∀ v, 0 < D G v) (v : V) : cap G v ≤ 3 / D G v := by
  have hd := hp v
  have h : 2*q (D G v) ≤ 3 / D G v := by
    unfold q
    split
    · rename_i e; rw [e]; norm_num
    · field_simp
      linarith
  have e := sub_nonneg.mpr (x_bounds G hp v).2
  exact max_le (by positivity) (le_trans (sub_le_self _ (by positivity)) h)

private lemma pair_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ea : a ≠ 1) (eb : b ≠ 1) (h : a ≤ b) :
    2 * q a * q b ≤ q a^2 * (1 - loss (a/b)) + q b^2 * (1 - loss (b/a)) := by
  have ht := (div_le_one hb).2 h
  have t0 : 0 ≤ a/b := by positivity
  have hs : a/b ≤ Real.sqrt (a/b) := (Real.le_sqrt t0 t0).2 (by nlinarith)
  have he : loss (a/b) ≤ (1-a/b)^2 := by
    have hh := Real.sqrt_le_sqrt ht
    rw [Real.sqrt_one] at hh
    rw [loss_small ht]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [loss_big ((one_le_div ha).2 h)]
  have heq : q b = q a * (a/b) := by
    rw [q, q, ite_eq_right ea, ite_eq_right eb]
    field_simp
  rw [heq]
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (q a))]

variable [DecidableEq V]

private lemma pair (hp : ∀ v, 0 < D G v) {u v w : V}
    (hv : G.Adj u v) (hw : G.Adj u w) (h : G.Adj v w) :
    2 * q (D G v) * q (D G w) ≤
    q (D G v)^2 * (1 - loss (D G v / D G w)) +
    q (D G w)^2 * (1 - loss (D G w / D G v)) := by
  have aux {a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : G.Adj a b) :
      D G a ≠ 1 := by
    have ht : ({u,b} : Finset V) ⊆ G.neighborFinset a := by
      intro c hc
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl|rfl
      · exact (mem_neighborFinset ..).mpr ha.symm
      · exact (mem_neighborFinset ..).mpr hab
    have hc := card_le_card ht
    simp [hb.ne] at hc
    have hh : 2 ≤ D G a := by unfold D; exact_mod_cast hc
    linarith
  have a := aux hv hw h
  have b := aux hw hv h.symm
  rcases le_total (D G v) (D G w) with l|l
  · exact pair_aux (hp v) (hp w) a b l
  · linarith only [pair_aux (hp w) (hp v) b a l]

/-- A weighted clique inequality in a neighborhood. -/
private lemma clique (hp : ∀ v, 0 < D G v) (u : V) (L : Finset V)
    (hl : L ⊆ G.neighborFinset u)
    (hc : ∀ v ∈ L, ∀ w ∈ L, v ≠ w → G.Adj v w) :
    ∑ v ∈ L, cap G v ≤ 1 := by
  let S := L.filter fun v => 0 < cap G v
  have sub : S ⊆ L := filter_subset _ _
  have mem {v} (h : v ∈ S) : G.Adj u v := (mem_neighborFinset ..).mp (hl (sub h))
  let a := fun v => q (D G v)
  let c := fun v => 1 + D G v * (1 - x G v)
  let B := fun v w => a v ^ 2 * (1 - loss (D G v / D G w))
  have row (v) (hv : v ∈ S) : ∑ w ∈ S, B v w ≤ a v ^ 2 * c v := by
    have hs : S ⊆ insert v (G.neighborFinset v) := by
      intro w hw
      by_cases h : v = w
      · exact mem_insert.mpr (.inl h.symm)
      · exact mem_insert.mpr (.inr ((mem_neighborFinset ..).mpr (hc v (sub hv) w (sub hw) h)))
    dsimp only [B, c]
    rw [← mul_sum, cost G hp]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sub_nonneg.mpr (loss_le _))).trans ?_
    rw [sum_insert (G.notMem_neighborFinset_self v), div_self (hp v).ne', loss_big le_rfl]
    simp
  have hpairs (v) (hv : v ∈ S) (w) (hw : w ∈ S) :
      2 * a v * a w ≤ B v w + B w v := by
    by_cases h : v = w
    · subst w
      dsimp only [B]
      rw [div_self (hp v).ne', loss_big le_rfl]
      linarith
    · exact pair G hp (mem hv) (mem hw) (hc v (sub hv) w (sub hw) h)
  have h2 : (∑ v ∈ S, a v)^2 ≤ ∑ v ∈ S, a v^2 * c v := by
    have h := sum_le_sum (s := S) fun v hv => sum_le_sum (s := S) (hpairs v hv)
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
    have e : (∑ v ∈ S, ∑ w ∈ S, B w v) = ∑ v ∈ S, ∑ w ∈ S, B v w := sum_comm
    rw [e] at h
    nlinarith only [h, sum_le_sum row]
  have he : (∑ v ∈ L, cap G v) = ∑ v ∈ S, (2*a v - a v^2 * c v) := by
    rw [← sum_subset sub (fun v hv h => by
      have hh : ¬ 0 < cap G v := fun h' => h (mem_filter.mpr ⟨hv,h'⟩)
      exact le_antisymm (not_lt.mp hh) (cap_nn G v))]
    refine sum_congr rfl fun v hv => ?_
    have h := (mem_filter.mp hv).2
    unfold cap at h ⊢
    simp only [lt_max_iff, lt_self_iff_false, false_or] at h
    exact max_eq_right h.le
  rw [he, sum_sub_distrib, ← mul_sum]
  nlinarith only [h2, sq_nonneg ((∑ v ∈ S, a v) - 1)]

/-- Nonadjacent neighbors have to cover the neighborhood. -/
private lemma forced (hf : ClawFree G) {u v w : V} (hv : G.Adj u v) (hw : G.Adj u w)
    (hne : v ≠ w) (h : D G v + D G w < D G u) : G.Adj v w := by
  by_contra hn
  let T (a : V) := insert a ((G.neighborFinset a).erase u)
  have he (a) (ha : G.Adj u a) : #(T a) = G.degree a := by
    have hh := (mem_neighborFinset ..).mpr ha.symm
    unfold T
    rw [card_insert_of_notMem (by simp), card_erase_of_mem hh,
      card_neighborFinset_eq_degree]
    have := ha.degree_pos_right
    omega
  have hs : G.neighborFinset u ⊆ T v ∪ T w := by
    intro z hz
    have ha := (mem_neighborFinset ..).mp hz
    by_cases h1 : v = z
    · exact mem_union.mpr (.inl (mem_insert.mpr (.inl h1.symm)))
    by_cases h2 : w = z
    · exact mem_union.mpr (.inr (mem_insert.mpr (.inl h2.symm)))
    rcases (hf hv hw ha hne h1 h2).resolve_left hn with hvz|hwz
    · exact mem_union.mpr (.inl (mem_insert.mpr (.inr (mem_erase.mpr
        ⟨ha.ne.symm, (mem_neighborFinset ..).mpr hvz⟩))))
    · exact mem_union.mpr (.inr (mem_insert.mpr (.inr (mem_erase.mpr
        ⟨ha.ne.symm, (mem_neighborFinset ..).mpr hwz⟩))))
  have e := (card_le_card hs).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree, he v hv, he w hw] at e
  apply (not_le_of_gt h)
  unfold D
  exact_mod_cast e

private def flow (v u : V) : ℝ := cap G v * loss (D G v / D G u)

private def incoming (u : V) := ∑ v ∈ G.neighborFinset u, flow G v u

/-- Two pointwise bounds for the complementary (not low) range. -/
private lemma medium_num (t : ℝ) (ht : 1/2 ≤ t) :
    3 * loss t ≤ 13/25 * t ∧
    ∀ m : ℝ, 0 ≤ m → 1 - m ≤ t → 3 * loss t ≤ 9/4 * m^2 * t := by
  by_cases h : 1 ≤ t
  · rw [loss_big h]
    constructor
    · linarith
    · intro m _ _
      have : 0 ≤ t := by linarith
      rw [mul_zero]
      positivity
  have ht0 : 0 ≤ t := by linarith
  have s : 707/1000 ≤ Real.sqrt t :=
    (Real.le_sqrt (by norm_num) ht0).2 (by linarith)
  have e := Real.sq_sqrt ht0
  rw [loss_small (le_of_not_ge h)]
  constructor
  · have u : Real.sqrt t ≤ 1 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    nlinarith
  · intro m hm hm'
    have h1 : 6/5 ≤ Real.sqrt t + t := by linarith
    have h2 : (6/5:ℝ)^2 ≤ (Real.sqrt t + t)^2 := by nlinarith
    have h3 : 3 * (1 - Real.sqrt t)^2 ≤
        9/4 * (1 - Real.sqrt t)^2 * (Real.sqrt t + t)^2 := by
      nlinarith only [mul_nonneg (sq_nonneg (1 - Real.sqrt t))
        (show 0 ≤ 9/4 * (Real.sqrt t + t)^2 - 3 by linarith)]
    rw [mul_assoc, ← mul_pow, show (1 - Real.sqrt t) * (Real.sqrt t + t) =
       (1 - t)*Real.sqrt t by linarith, mul_pow, e, ← mul_assoc] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by norm_num)) ht0)

omit [DecidableEq V] in
private lemma medium (hp : ∀ v, 0 < D G v) {u v : V} (ht : 1/2 ≤ D G v / D G u) :
    flow G v u ≤ (13/25) / D G u ∧
    ∀ m : ℝ, 0 ≤ m → 1-m ≤ D G v / D G u → flow G v u ≤ (9/4 * m^2) / D G u := by
  have aux (a : ℝ) (h : 3 * loss (D G v / D G u) ≤ a * (D G v / D G u)) :
      flow G v u ≤ a / D G u := by
    refine (mul_le_mul_of_nonneg_right (cap_bound G hp v) (loss_nn (D G v / D G u))).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (hp v)]
    rwa [div_mul_eq_mul_div, mul_div_assoc]
  have h := medium_num _ ht
  exact ⟨aux _ h.1, fun m hm hmt => aux _ (h.2 m hm hmt)⟩

omit [Fintype V] [DecidableEq V] in
private lemma sum_bound {S : Finset V} {f : V → ℝ} {a : ℝ}
    (h : ∀ v ∈ S, f v ≤ a) : ∑ v ∈ S, f v ≤ S.card * a := by
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

private lemma low_bound (hf : ClawFree G) (hp : ∀ v, 0 < D G v) (u : V)
    (m : ℝ) (hm : ∀ v ∈ G.neighborFinset u, m ≤ D G v / D G u) :
    ∑ v ∈ (G.neighborFinset u).filter (fun v => D G v / D G u < 1/2), flow G v u ≤ loss m := by
  let L := (G.neighborFinset u).filter (fun v => D G v / D G u < 1/2)
  have hL : L ⊆ G.neighborFinset u := filter_subset _ _
  have h := clique G hp u L hL (by
    intro v hv w hw h
    apply forced G hf ((mem_neighborFinset ..).mp (hL hv)) ((mem_neighborFinset ..).mp (hL hw)) h
    linarith [(div_lt_iff₀ (hp u)).mp (mem_filter.mp hv).2,
      (div_lt_iff₀ (hp u)).mp (mem_filter.mp hw).2])
  calc
    _ ≤ ∑ v ∈ L, cap G v * loss m := sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (loss_anti (hm v (hL hv))) (cap_nn G v)
    _ ≤ loss m := by rw [← sum_mul]; exact mul_le_of_le_one_left (loss_nn m) h

private lemma loss_cut {m : ℝ} (h : 9/25 ≤ m) : loss m ≤ 4/25 := by
  refine (loss_anti h).trans ?_
  rw [loss_small (by norm_num), show Real.sqrt (9/25) = 3/5 by
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  norm_num

/-- Split at strict cutoffs 1/2 and 1 − m, with m the least degree ratio. -/
private lemma incoming_large (hf : ClawFree G) (hp : ∀ v, 0 < D G v)
    (u : V) (hu : 3 ≤ D G u) :
    incoming G u + 15/16 / D G u ≤ 1 := by
  have hd := hp u
  have hne : (G.neighborFinset u).Nonempty := card_pos.mp (by
    rw [card_neighborFinset_eq_degree]; unfold D at hd; exact_mod_cast hd)
  obtain ⟨w, hw, hmin⟩ := exists_min_image _ (fun v => D G v / D G u) hne
  let m := D G w / D G u
  have hm : 0 ≤ m := div_nonneg (hp w).le hd.le
  let p := fun v => D G v / D G u < 1/2
  let M := (G.neighborFinset u).filter fun v => ¬ p v
  have hmemb : M ⊆ G.neighborFinset u := filter_subset _ _
  have med (v) (hv : v ∈ M) := medium G hp (v := v) (u := u) (not_lt.mp (mem_filter.mp hv).2)
  have hc : (M.card : ℝ) ≤ D G u := by unfold D; exact_mod_cast card_le_card hmemb
  have hlow : incoming G u ≤ loss m + ∑ v ∈ M, flow G v u := by
    unfold incoming
    rw [← sum_filter_add_sum_filter_not _ p]
    exact add_le_add_left (low_bound G hf hp u m hmin) _
  by_cases h : 9/25 ≤ m
  · have hM : (∑ v ∈ M, flow G v u) ≤ 13/25 := by
      refine (sum_bound fun v hv => (med v hv).1).trans ?_
      calc
        _ ≤ D G u * ((13/25)/D G u) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := mul_div_cancel₀ _ hd.ne'
    have h' : (15/16)/D G u ≤ 5/16 := (div_le_iff₀ hd).mpr (by linarith)
    linarith [loss_cut h]
  let r := fun v => D G v / D G u < 1 - m
  have ht : M.filter r ⊆ G.neighborFinset w := by
    intro v hv
    obtain ⟨hv,hr⟩ := mem_filter.mp hv
    apply (mem_neighborFinset ..).mpr
    have hne' : w ≠ v := by
      intro he
      subst v
      have hh : 1/2 ≤ m := not_lt.mp (mem_filter.mp hv).2
      linarith
    apply forced G hf ((mem_neighborFinset ..).mp hw) ((mem_neighborFinset ..).mp (hmemb hv)) hne'
    have hr' : D G v / D G u + D G w / D G u < 1 := lt_sub_iff_add_lt.mp hr
    rw [← add_div, div_lt_one hd] at hr'
    linarith
  have hM : (∑ v ∈ M, flow G v u) ≤ m * (13/25) + 9/4 * m^2 := by
    rw [← sum_filter_add_sum_filter_not M r]
    apply add_le_add
    · refine (sum_bound (S := M.filter r) fun v hv => (med v (mem_filter.mp hv).1).1).trans ?_
      have hw' : ((M.filter r).card : ℝ) ≤ D G w := by unfold D; exact_mod_cast card_le_card ht
      refine (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ (13/25)/D G u)).trans ?_
      unfold m
      exact le_of_eq (by ring)
    · let A := M.filter fun v => ¬r v
      refine (sum_bound (S := A) fun v hv => (med v (mem_filter.mp hv).1).2 m hm
        (not_lt.mp (mem_filter.mp hv).2)).trans ?_
      have ha : (A.card : ℝ) ≤ D G u :=
        le_trans (by exact_mod_cast card_le_card (show A ⊆ M from filter_subset _ _)) hc
      refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (9/4 * m^2)/D G u)).trans ?_
      rw [mul_div_cancel₀ _ hd.ne']
  have hm1 : (15/16)/D G u ≤ 15/16*m := by
    have hw1 : 1 ≤ D G w := by
      have hwp := hp w
      unfold D at *
      exact_mod_cast (show 1 ≤ G.degree w by exact_mod_cast hwp)
    unfold m
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hsq : m ≤ 3/5 * Real.sqrt m := by
    have t : Real.sqrt m ≤ 3/5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    nlinarith [Real.sqrt_nonneg m, Real.sq_sqrt hm]
  rw [loss_small (by linarith : m ≤ 1)] at hlow
  nlinarith [Real.sq_sqrt hm]

omit [DecidableEq V] in
private lemma one_le_D (hp : ∀ v, 0 < D G v) (v : V) : 1 ≤ D G v := by
  have h := hp v
  unfold D at *
  exact_mod_cast (show 1 ≤ G.degree v by exact_mod_cast h)

private lemma incoming_two (hp : ∀ v, 0 < D G v) (u : V) (hu : D G u = 2) :
    incoming G u ≤ 8/25 := by
  have h (v) (hv : v ∈ G.neighborFinset u) : flow G v u ≤ 4/25 := by
    have hc : cap G v ≤ 1 := by
      simpa using clique G hp u {v} (singleton_subset_iff.mpr hv) (by simp)
    exact (mul_le_of_le_one_left (loss_nn _) hc).trans
      (loss_cut (by rw [hu]; linarith [one_le_D G hp v]))
  refine (sum_bound h).trans ?_
  change D G u * _ ≤ _
  rw [hu]; norm_num

omit [DecidableEq V] in
private lemma incoming_one (hp : ∀ v, 0 < D G v) (u : V) (hu : D G u = 1) :
    incoming G u = 0 := by
  apply sum_eq_zero
  intro v _
  rw [flow, hu, div_one, loss_big (one_le_D G hp v), mul_zero]

/-- The scalar balance follows by completing a square. -/
private lemma local_aux (d x i a : ℝ) (hd : 0 < d) (hx : 0 ≤ x)
    (hc : 2 * (3/(2*d)) - (3/(2*d))^2 * (1 + d*(1-x)) ≤ a)
    (hi : i + 3/4/d + 9/16/d^2 ≤ 1) :
    9*x + 4*i ≤ 5 + 4*(a*(d*x)) := by
  have h : (3/4 + 9/4*x - 9/4/d)*x ≤ a*(d*x) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc (mul_nonneg hd.le hx))
    field_simp
    ring
  have ht : 0 ≤ (3*x - 1 - 3/2/d)^2 := sq_nonneg _
  linear_combination 4 * h + 4 * hi + ht

private lemma local_bound (hf : ClawFree G) (hp : ∀ v, 0 < D G v) (u : V) :
    9*x G u + 4*incoming G u ≤ 5 + 4*(∑ w ∈ G.neighborFinset u, flow G u w) := by
  have hd := hp u
  have hx := x_bounds G hp u
  have he : (∑ w ∈ G.neighborFinset u, flow G u w) = cap G u * (D G u * x G u) := by
    simp only [flow, ← mul_sum, x, mul_div_cancel₀ _ hd.ne']
  rw [he]
  by_cases h : D G u = 1
  · have hc : x G u ≤ cap G u := by
      unfold cap q
      rw [h, ite_eq_left rfl]
      exact le_max_of_le_right (by linarith)
    rw [incoming_one G hp u h, h]
    nlinarith [hx.1, hx.2]
  apply local_aux _ _ _ _ hd hx.1
  · unfold cap q
    rw [ite_eq_right h]
    exact le_max_right _ _
  by_cases h2 : D G u = 2
  · have e := incoming_two G hp u h2
    rw [h2]
    linarith
  have h3 : 3 ≤ D G u := by
    unfold D at h h2 hd ⊢
    norm_cast at h h2 hd ⊢
    omega
  have e : 3/4/D G u + 9/16/D G u^2 ≤ 15/16/D G u := by
    field_simp
    linarith
  linarith only [e, incoming_large G hf hp u h3]

/-- Sharp lower bound, even without connectivity if there are no isolates. -/
theorem lower (hf : ClawFree G) (hp : ∀ v, 0 < G.degree v) :
    2/9 * (Fintype.card V : ℝ) ≤ randic G := by
  have hd : ∀ v, 0 < D G v := fun v => by unfold D; exact_mod_cast hp v
  have h := sum_le_sum (s := univ) (fun u _ => local_bound G hf hd u)
  simp only [incoming, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  rw [← reverse_sum G (flow G), sum_x G hd] at h
  linarith

/-! ## Layer construction

The level i has N i vertices, split by residue modulo P i. An entire
residue class is joined to the matching class one level up (i-1).
The moduli form a divisibility chain.
-/

namespace Layers

/-- At each level i from 0 to n:
N counts vertices, P counts residue classes, B is their common size and
A is the number of neighbors of a vertex one level up. -/
structure Profile where
  n : ℕ
  N : ℕ → ℕ
  P : ℕ → ℕ
  B : ℕ → ℕ
  A : ℕ → ℕ
  root : P 0 = 1
  chain : ∀ i, i < n → P i ∣ P (i+1)
  posP : ∀ i, i ≤ n → 0 < P i
  posB : ∀ i, i ≤ n → 0 < B i
  posA : ∀ i, i < n → 0 < A (i+1)
  zero : A 0 = 0
  level : ∀ i, i ≤ n → N i = P i * B i
  up : ∀ i, i < n → N i = P (i+1) * A (i+1)

variable (s : Profile)

abbrev Vertex := Σ i : Fin (s.n+1), Fin (s.N i.val)

variable {s} in
def lev (x : Vertex s) : ℕ := x.1.val

variable {s} in
def ix (x : Vertex s) : ℕ := x.2.val

variable {s} in
private lemma level_le (x : Vertex s) : lev x ≤ s.n := Nat.le_of_lt_succ x.1.isLt

variable {s} in
private lemma ext_v {x y : Vertex s} (h : lev x = lev y) (e : ix x = ix y) : x = y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  have hij : i = j := Fin.ext h
  subst j
  have : x = y := Fin.ext e
  subst y
  rfl

def graph : SimpleGraph (Vertex s) where
  Adj x y := x ≠ y ∧ lev x ≤ lev y + 1 ∧ lev y ≤ lev x + 1 ∧
    ix x ≡ ix y [MOD s.P (max (lev x) (lev y))]
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.2.1, h.2.1, by rw [max_comm]; exact h.2.2.2.symm⟩
  loopless := by constructor; intro x h; exact h.1 rfl

instance graphDec : DecidableRel (graph s).Adj := fun x y => by unfold graph; dsimp; infer_instance

private lemma same_side {x y z : Vertex s} (hy : (graph s).Adj x y)
    (hz : (graph s).Adj x z) (ne : y ≠ z) (he : (lev y ≤ lev x ↔ lev z ≤ lev x)) :
    (graph s).Adj y z := by
  obtain ⟨_, a, b, e⟩ := hy
  obtain ⟨_, c, d, f⟩ := hz
  refine ⟨ne, by omega, by omega, ?_⟩
  by_cases h : lev y ≤ lev x
  · rw [max_eq_left h] at e
    rw [max_eq_left (he.mp h)] at f
    apply Nat.ModEq.of_dvd _ (e.symm.trans f)
    by_cases h' : max (lev y) (lev z) = lev x
    · rw [h']
    · have hh : lev x = max (lev y) (lev z) + 1 := by omega
      exact hh.symm ▸ s.chain (max (lev y) (lev z)) (by have := level_le x; omega)
  · rw [show max (lev x) (lev y) = lev y by omega] at e
    rw [show max (lev x) (lev z) = lev y by omega] at f
    rw [show max (lev y) (lev z) = lev y by omega]
    exact e.symm.trans f

theorem free : ClawFree (graph s) := by
  intro x y z w hy hz hw h1 h2 h3
  by_cases h : (lev y ≤ lev x ↔ lev z ≤ lev x)
  · exact .inl (same_side s hy hz h1 h)
  by_cases e : (lev y ≤ lev x ↔ lev w ≤ lev x)
  · exact .inr (.inl (same_side s hy hw h2 e))
  exact .inr (.inr (same_side s hz hw h3 (by tauto)))

private def fiber (i m r : ℕ) :=
  univ.filter fun x : Vertex s => lev x = i ∧ ix x % m = r

private lemma fiber_card {i m r b : ℕ} (hi : i ≤ s.n) (hr : r < m)
    (e : s.N i = m * b) : #(fiber s i m r) = b := by
  have hm : 0 < m := by omega
  rw [← card_range b]
  apply card_bij (fun x _ => ix x / m)
  · intro x hx
    have h := (mem_filter.mp hx).2.1
    have h' : ix x < s.N (lev x) := x.2.isLt
    rw [h,e,mul_comm] at h'
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr h')
  · intro x hx y hy he
    obtain ⟨a,c⟩ := (mem_filter.mp hx).2
    obtain ⟨d,f⟩ := (mem_filter.mp hy).2
    refine ext_v (a.trans d.symm) ?_
    have t := Nat.mod_add_div (ix x) m
    rw [he, c, ← f, Nat.mod_add_div] at t
    exact t.symm
  · intro k hk
    have h : r + m*k < s.N i := by
      rw [e]
      have h1 := Nat.mul_le_mul_left m (mem_range.mp hk)
      rw [Nat.mul_succ] at h1
      omega
    let x : Vertex s := ⟨⟨i,Nat.lt_succ_of_le hi⟩,⟨r+m*k,h⟩⟩
    refine ⟨x, mem_filter.mpr ⟨mem_univ _,rfl,?_⟩,?_⟩
    · change (r + m*k) % m = r
      simp [Nat.mod_eq_of_lt hr]
    · change (r + m*k) / m = k
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, zero_add]

private def levelSet (i : ℕ) := univ.filter fun x : Vertex s => lev x = i

private lemma level_card (i : ℕ) (hi : i ≤ s.n) : #(levelSet s i) = s.N i := by
  have he : levelSet s i = fiber s i 1 0 := by ext; simp [levelSet,fiber,Nat.mod_one]
  rw [he]
  exact fiber_card s hi (by norm_num) (by simp)

private def side (x : Vertex s) :=
  ((graph s).neighborFinset x).filter fun y => lev y = lev x

private def above (x : Vertex s) :=
  ((graph s).neighborFinset x).filter fun y => lev y < lev x

private lemma side_card (x : Vertex s) : #(side s x) + 1 = s.B (lev x) := by
  let m := s.P (lev x)
  let L := fiber s (lev x) m (ix x % m)
  have he : insert x (side s x) = L := by
    ext y
    simp only [mem_insert, side, L, fiber, mem_filter, mem_univ, true_and, mem_neighborFinset]
    constructor
    · rintro (rfl|⟨h,e⟩)
      · exact ⟨rfl,rfl⟩
      · have f := h.2.2.2
        rw [e, max_self] at f
        exact ⟨e, f.symm⟩
    · rintro ⟨e,f⟩
      by_cases h : y = x
      · exact .inl h
      · refine .inr ⟨⟨Ne.symm h, by omega, by omega, ?_⟩,e⟩
        rw [e,max_self]
        exact Eq.symm f
  rw [← card_insert_of_notMem (show x ∉ side s x by simp [side]), he]
  exact fiber_card s (level_le x) (Nat.mod_lt _ (s.posP _ (level_le x))) (s.level _ (level_le x))

private lemma above_card (x : Vertex s) : #(above s x) = s.A (lev x) := by
  cases h : lev x with
  | zero => simp [above,h,s.zero]
  | succ i =>
    have hi : i < s.n := by have := level_le x; omega
    let m := s.P (i+1)
    have he : above s x = fiber s i m (ix x % m) := by
      ext y
      simp only [above,fiber,mem_filter,mem_univ,true_and,mem_neighborFinset]
      constructor
      · rintro ⟨hy,e⟩
        have h1 := hy.2.1
        have f := hy.2.2.2
        rw [max_eq_left e.le,h] at f
        exact ⟨by omega, f.symm⟩
      · rintro ⟨e,f⟩
        refine ⟨⟨fun hxy => by rw [hxy,e] at h; omega, by omega, by omega, ?_⟩,by omega⟩
        rw [max_eq_left (by omega),h]
        exact Eq.symm f
    rw [he]
    exact fiber_card s hi.le (Nat.mod_lt _ (s.posP _ hi)) (s.up _ hi)

private lemma deg (x : Vertex s) :
    (s.B (lev x) : ℝ) - 1 + s.A (lev x) ≤ D (graph s) x := by
  have h : side s x ∪ above s x ⊆ (graph s).neighborFinset x :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have t : Disjoint (side s x) (above s x) := by
    rw [Finset.disjoint_left]
    intro y hy hz
    exact (ne_of_lt (mem_filter.mp hz).2) (mem_filter.mp hy).2

  have a := card_le_card h
  rw [card_union_of_disjoint t,card_neighborFinset_eq_degree,above_card] at a
  rw [← side_card s x]
  unfold D
  push_cast
  linarith [show ((side s x).card:ℝ) + s.A (lev x) ≤ ((graph s).degree x : ℝ)
    by exact_mod_cast a]

private lemma connected : (graph s).Connected := by
  have hn : 0 < s.N 0 := by
    rw [s.level _ (Nat.zero_le _), s.root, one_mul]
    exact s.posB _ (Nat.zero_le _)
  let r : Vertex s := ⟨⟨0,Nat.succ_pos _⟩,⟨0,hn⟩⟩
  have h (x : Vertex s) : (graph s).Reachable x r := by
    induction he : lev x generalizing x with
    | zero =>
      by_cases h : x = r
      · rw [h]
      apply Adj.reachable
      have er : lev r = 0 := rfl
      refine ⟨h,by omega,by omega,?_⟩
      rw [er,he,max_self,s.root]
      simp [Nat.ModEq, Nat.mod_one]
    | succ i ih =>
      have hi : i < s.n := by have := level_le x; omega
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(above s x) by
        rw [above_card,he]; exact s.posA _ hi)
      obtain ⟨h1,h2⟩ := mem_filter.mp hy
      have a := (mem_neighborFinset ..).mp h1
      have h3 := a.2.1
      exact a.reachable.trans (ih y (by omega))
  have : Nonempty (Vertex s) := ⟨r⟩
  exact ⟨fun x y => (h x).trans (h y).symm⟩

private def total : ℝ := Fintype.card (Vertex s)
private def mass (i : ℕ) : ℝ := s.N i
private def prefixMass : ℝ := ∑ i ∈ range s.n, mass s i

private lemma levels (f : Vertex s → ℝ) :
    (∑ x, f x) = ∑ i ∈ range (s.n+1), ∑ x ∈ levelSet s i, f x := by
  simpa only [levelSet] using
    (sum_fiberwise_of_maps_to (s := (univ : Finset (Vertex s))) (t := range (s.n+1))
      (g := lev) (fun x _ => mem_range.mpr x.1.isLt) f).symm

private lemma total_eq : total s = prefixMass s + mass s s.n := by
  have ht := levels s (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at ht

  unfold total
  rw [ht]
  have he : (∑ i ∈ range (s.n+1), (#(levelSet s i):ℝ)) =
      ∑ i ∈ range (s.n+1), mass s i := by
    exact sum_congr rfl fun i hi => by rw [level_card s i (Nat.le_of_lt_succ (mem_range.mp hi))]; rfl
  rw [he,sum_range_succ]; rfl

/-- For 2R, charge both orientations of a cross edge to its deeper vertex. -/
private def budget (x : Vertex s) :=
  (∑ y ∈ side s x, wt (graph s) x y) + 2 * ∑ y ∈ above s x, wt (graph s) x y

private lemma sum_budget : 2 * randic (graph s) = ∑ x, budget s x := by
  let G := graph s
  let a := fun x y => if lev y < lev x then wt G x y else 0
  let b := fun x y => if lev y = lev x then wt G x y else 0
  have h (x y : Vertex s) : wt G x y = b x y + a x y + a y x := by
    have e : wt G y x = wt G x y := by unfold wt; rw [mul_comm]
    unfold b a
    rw [e]
    split_ifs <;> first | omega | ring
  have e : (∑ x, ∑ y ∈ G.neighborFinset x, wt G x y) =
      ∑ x, ∑ y ∈ G.neighborFinset x, (b x y + a x y + a y x) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => h x y
  have hb (x) : budget s x =
      (∑ y ∈ G.neighborFinset x, b x y) + 2 * ∑ y ∈ G.neighborFinset x, a x y := by
    simp only [budget,side,above,sum_filter,a,b,G]
  change 2 * randic G = _
  unfold randic
  rw [e]

  simp only [hb, sum_add_distrib, ← mul_sum]
  rw [← reverse_sum G a]
  ring

private lemma weight_le {a b k : ℝ} (hk : 0 < k) (h : k^2 ≤ a*b) :
    1 / Real.sqrt (a*b) ≤ 1 / k :=
  one_div_le_one_div_of_le hk ((Real.le_sqrt hk.le ((sq_nonneg _).trans h)).mpr h)

private lemma side_weight (x : Vertex s) (h : 1 < s.B (lev x)) :
    ∑ y ∈ side s x, wt (graph s) x y ≤
    ((s.B (lev x) : ℝ) - 1) / ((s.B (lev x) : ℝ) - 1 + s.A (lev x)) := by
  let k := (s.B (lev x) : ℝ) - 1 + s.A (lev x)
  have he : (1:ℝ) < s.B (lev x) := by exact_mod_cast h
  have hk : 0 < k := by unfold k; positivity
  have hw (y) (hy : y ∈ side s x) : wt (graph s) x y ≤ 1/k := by
    have e : k ≤ D (graph s) y := by
      have t := deg s y
      rw [(mem_filter.mp hy).2] at t
      exact t
    apply weight_le hk
    rw [sq]
    exact mul_le_mul (deg s x) e hk.le (hk.le.trans (deg s x))
  refine (sum_bound hw).trans ?_
  have hcard : ((side s x).card:ℝ) + 1 = s.B (lev x) := by exact_mod_cast side_card s x
  unfold k
  rw [eq_sub_of_add_eq hcard, ← mul_div_assoc, mul_one]

private lemma up_weight (x : Vertex s) (t : ℝ) (ht : 0 < t)
    (h : ∀ i, i < s.n → t^2 * s.A (i+1) ≤ (s.B i:ℝ) - 1) :
    ∑ y ∈ above s x, wt (graph s) x y ≤ 1/t := by
  by_cases hx : lev x = 0
  · have he : above s x = ∅ := by simp [above,hx]
    rw [he,sum_empty]
    positivity
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hx
  have hi' : i < s.n := by have := level_le x; omega
  let a : ℝ := s.A (i+1)
  have ha : 0 < a := by unfold a; exact_mod_cast s.posA i hi'
  have hb : (1:ℝ) ≤ s.B (lev x) := by
    exact_mod_cast (show 1 ≤ s.B (lev x) from s.posB _ (level_le x))
  have hd : a ≤ D (graph s) x := by
    refine le_trans ?_ (deg s x)
    unfold a
    rw [hi] at hb ⊢
    linarith

  have hw (y) (hy : y ∈ above s x) : wt (graph s) x y ≤ 1/(t*a) := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    have h3 := ((mem_neighborFinset ..).mp h1).2.1
    have e : lev y = i := by omega
    have hdy : t^2*a ≤ D (graph s) y := by
      refine le_trans (h i hi') (le_trans ?_ (deg s y))
      rw [e]; simp
    apply weight_le (by positivity)
    rw [show (t*a)^2 = a*(t^2*a) by ring]
    exact mul_le_mul hd hdy (by positivity) (ha.le.trans hd)
  refine (sum_bound hw).trans ?_
  rw [above_card,hi]
  change a * (1/(t*a)) ≤ 1/t
  exact le_of_eq (by field_simp)

private lemma same_sum (hn : 0 < s.n)
    (hb : ∀ i, i < s.n → 1 < s.B i) (hl : s.B s.n = 1)
    (ha : ∀ i, 0 < i → i < s.n → s.B i = 2*s.A i) :
    (∑ x, ∑ y ∈ side s x, wt (graph s) x y) ≤
      2/3 * prefixMass s + mass s 0 := by
  let f := fun x => ∑ y ∈ side s x, wt (graph s) x y
  have leaf : (∑ x ∈ levelSet s s.n, f x) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have h := side_card s x
    rw [(mem_filter.mp hx).2,hl] at h
    have he : side s x = ∅ := card_eq_zero.mp (by omega)
    simp [f, he]
  have bound (i : ℕ) (hi : i ∈ range s.n) :
      ∑ x ∈ levelSet s i, f x ≤ 2/3 * mass s i + (if i = 0 then mass s i else 0) := by
    have hi' := mem_range.mp hi
    have e (x) (hx : x ∈ levelSet s i) : f x ≤ 2/3 + (if i = 0 then 1 else 0) := by
      have he := (mem_filter.mp hx).2
      have h := hb i hi'
      have c := side_weight s x (by rw [he]; exact h)
      rw [he] at c
      refine c.trans ?_
      have ht : (1:ℝ) < s.B i := by exact_mod_cast h
      rw [div_le_iff₀ (by positivity)]
      split
      · linarith [Nat.cast_nonneg (α := ℝ) (s.A i)]

      · rename_i h0
        have h1 : (s.B i:ℝ) = 2*(s.A i:ℝ) := by exact_mod_cast ha i (by omega) hi'
        linarith
    refine (sum_bound e).trans ?_
    rw [level_card s i hi'.le]
    unfold mass
    split <;> exact le_of_eq (by ring)
  change (∑ x, f x) ≤ _
  rw [levels s f,sum_range_succ,leaf,add_zero]
  have h := sum_le_sum bound
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left (mem_range.mpr hn)] at h
  exact h

private lemma mass_rel (hn : 0 < s.n)
    (hd : ∀ i, i+1 < s.n → s.N (i+1) = 2 * s.N i)
    (hl : s.N s.n = s.N (s.n-1)) :
    prefixMass s + mass s 0 = 2 * mass s s.n := by
  let k := s.n - 1
  have he : s.n = k+1 := by unfold k; omega
  have e : (∑ i ∈ range k, mass s (i+1)) = 2 * ∑ i ∈ range k, mass s i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold mass
    exact_mod_cast hd i (by omega)
  have hk : mass s s.n = mass s k := by unfold k mass; rw [hl]
  rw [hk]
  unfold prefixMass
  rw [he]
  have h := sum_range_succ' (mass s) k
  rw [e] at h
  have t := sum_range_succ (mass s) k
  linarith

private lemma mass_le
    (hd : ∀ i, i+1 < s.n → s.N (i+1) = 2 * s.N i) :
    (s.n:ℝ) * mass s 0 ≤ total s := by
  have h (i) (hi : i < s.n) : mass s 0 ≤ mass s i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have hh := ih (by omega)
      have e : mass s (i+1) = 2 * mass s i := by unfold mass; exact_mod_cast hd i hi
      have ht : 0 ≤ mass s i := Nat.cast_nonneg _
      linarith
  have he := sum_le_sum (s := range s.n) (fun i hi => h i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul] at he
  rw [total_eq]
  exact he.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

private lemma estimate (hn : 2 ≤ s.n)
    (hb : ∀ i, i < s.n → 1 < s.B i) (hl : s.B s.n = 1)
    (ha : ∀ i, 0 < i → i < s.n → s.B i = 2*s.A i)
    (hd : ∀ i, i+1 < s.n → s.N (i+1) = 2 * s.N i)
    (he : s.N s.n = s.N (s.n-1))
    (hu : ∀ i, i < s.n → (s.n:ℝ)^2 * s.A (i+1) ≤ (s.B i:ℝ) - 1) :
    2 ≤ total s ∧ randic (graph s) / total s ≤ 2/9 + 3/(2*(s.n:ℝ)) := by
  have hp : 0 < s.n := by omega
  have ht : (0:ℝ) < s.n := by exact_mod_cast hp
  have hmass := mass_le s hd
  have h0 : 1 ≤ mass s 0 := by
    unfold mass
    rw [s.level _ (Nat.zero_le _),s.root,one_mul]
    exact_mod_cast (hb 0 hp).le
  have h2 : 2 ≤ total s := by
    have hh : (2:ℝ) ≤ s.n := by exact_mod_cast hn
    nlinarith
  refine ⟨h2,?_⟩
  have hsame := same_sum s hp hb hl ha
  have hup : (∑ x, ∑ y ∈ above s x, wt (graph s) x y) ≤ total s * (1/s.n) := by
    have h := sum_bound (S := univ) (fun x _ => up_weight s x s.n ht hu)
    rw [card_univ] at h
    exact h
  have hS : prefixMass s ≤ 2/3*total s := by
    linarith [mass_rel s hp hd he,total_eq s]
  have h : 2 * randic (graph s) ≤ 2/3 * prefixMass s + mass s 0 + 2 * (total s * (1/s.n)) := by
    rw [sum_budget]
    simp only [budget, sum_add_distrib, ← mul_sum]
    linarith
  have h0' : mass s 0 ≤ total s / s.n := (le_div_iff₀ ht).mpr (by rwa [mul_comm])
  rw [div_le_iff₀ (by linarith : 0 < total s)]
  rw [show (2/9 + 3/(2*(s.n:ℝ))) * total s = 2/9 * total s + 3/2 * (total s / s.n)
      by field_simp]
  rw [← mul_div_assoc, mul_one] at h
  linarith only [h,hS,h0']

private def r (h : ℕ) := 2*h^2

private def sizes (h i : ℕ) := r h ^ h * 2^i

private def width (h i : ℕ) := r h ^ (h-i) * 2^i

private lemma positive_r {h : ℕ} (hh : 2 ≤ h) : 1 < r h := by
  unfold r
  nlinarith

private lemma width_big {h : ℕ} (hh : 2 ≤ h) {i : ℕ} (hi : i < h) :
    r h ≤ width h i := by
  have h' := positive_r hh
  unfold width
  rw [show h-i = (h-i-1)+1 by omega, pow_succ]
  have e : 1 ≤ r h ^ (h-i-1) := Nat.one_le_pow _ _ (by omega)
  have f : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
  exact (le_mul_of_one_le_left' e).trans (le_mul_of_one_le_right' f)

private lemma widths {h i : ℕ} (hi : i+1 < h) :
    width h i = r h * (r h ^ (h-(i+1)) * 2^i) := by
  unfold width
  rw [show h-i = h-(i+1)+1 by omega,pow_succ]
  ring

/-- Double the population at each step except the final matching of leaves. -/
private def family (h : ℕ) (hh : 2 ≤ h) : Profile where
  n := h
  N i := if i < h then sizes h i else sizes h (h-1)
  P i := if i < h then r h ^ i else sizes h (h-1)
  B i := if i < h then width h i else 1
  A i := if i = 0 then 0 else if i < h then r h ^ (h-i) * 2^(i-1) else 1
  root := by simp [show 0 < h by omega]
  chain := by
    intro i hi
    rw [ite_eq_left hi]
    split
    · exact pow_dvd_pow _ (Nat.le_succ _)
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi.le) _
  posP := by
    intro i _
    have hr : 0 < r h := lt_trans Nat.zero_lt_one (positive_r hh)
    unfold sizes
    split <;> positivity
  posB := by
    intro i _
    have hr : 0 < r h := lt_trans Nat.zero_lt_one (positive_r hh)
    unfold width
    split <;> positivity
  posA := by
    intro i _
    have hr : 0 < r h := lt_trans Nat.zero_lt_one (positive_r hh)
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    split <;> positivity
  zero := by simp
  level := by
    intro i _
    by_cases hi : i < h
    · simp only [ite_eq_left hi,sizes,width,← mul_assoc,← pow_add,Nat.add_sub_of_le hi.le]
    · simp [hi]
  up := by
    intro i hi
    rw [ite_eq_left hi,ite_eq_right (Nat.succ_ne_zero i)]
    by_cases hi' : i+1 < h
    · simp only [ite_eq_left hi',Nat.add_sub_cancel,sizes,← mul_assoc,← pow_add,
        Nat.add_sub_of_le hi'.le]
    · rw [ite_eq_right hi',ite_eq_right hi',mul_one,show h-1 = i by omega]

/-- Explicit approach from above with error at most 3/(2h). -/
theorem construction (h : ℕ) (hh : 2 ≤ h) :
    ∃ z ∈ ratios, z ≤ 2/9 + 3/(2*(h:ℝ)) := by
  let s := family h hh
  have bound : 2 ≤ total s ∧ randic (graph s) / total s ≤ 2/9 + 3/(2*(h:ℝ)) := by
    apply estimate s hh
    · intro i hi
      change i < h at hi
      simpa only [s, family, ite_eq_left hi] using (positive_r hh).trans_le (width_big hh hi)
    · simp [s,family]
    · intro i hi hi'
      change i < h at hi'
      simp only [s,family,ite_eq_left hi',ite_eq_right hi.ne',width]
      rw [show 2^i = 2^(i-1)*2 by rw [← pow_succ, Nat.sub_add_cancel hi]]
      ring
    · intro i hi
      change i+1 < h at hi
      simp only [s,family,ite_eq_left hi,ite_eq_left (show i < h by omega),sizes,pow_succ]
      ring
    · simp [s,family,show h-1 < h by omega]
    · intro i hi
      change i < h at hi
      have hr : 0 < r h := lt_trans Nat.zero_lt_one (positive_r hh)
      simp only [s,family,ite_eq_left hi,ite_eq_right (Nat.succ_ne_zero i)]
      by_cases he : i+1 < h
      · rw [ite_eq_left he,widths he,Nat.add_sub_cancel]
        have h1 : (1:ℝ) ≤ r h ^ (h-(i+1)) * 2^i := by
          exact_mod_cast (show 1 ≤ r h ^ (h-(i+1)) * 2^i by
            exact Nat.succ_le_of_lt (by positivity))
        have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
        have h3 := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ h^2 by nlinarith) h1
        rw [show (r h * (r h ^ (h - (i+1)) * 2^i) : ℕ) =
            2*h^2 * (r h ^ (h-(i+1)) * 2^i) from rfl]
        push_cast
        linarith
      · rw [ite_eq_right he]
        have h1 : (2:ℝ)*h^2 ≤ width h i := by exact_mod_cast width_big hh hi
        have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
        push_cast
        nlinarith
  refine ⟨_, ?_, bound.2⟩
  exact ⟨Vertex s, inferInstance, inferInstance, graph s, graphDec s, connected s,
    by have h2 := bound.1; unfold total at h2; exact_mod_cast h2, free s, rfl⟩

end Layers

/-- Ilić Problem 3.5 (first question), excluding the isolated singleton. -/
theorem sharp : IsGLB ratios (2/9) := by
  constructor
  · intro r hr
    rcases hr with ⟨W,F,E,H,A,hc,hn,hf,rfl⟩
    have hpos : (0:ℝ) < Fintype.card W := by
      exact_mod_cast (show 0 < Fintype.card W by omega)
    rw [le_div_iff₀ hpos]
    apply lower H hf
    intro v
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨w, hw⟩ := exists_ne v
    apply (H.degree_pos_iff_exists_adj v).mpr
    obtain ⟨p⟩ := hc v w
    cases p with
    | nil => exact False.elim (hw rfl)
    | cons h _ => exact ⟨_,h⟩
  · intro b hb
    by_contra! h
    obtain ⟨k,hk⟩ := exists_nat_gt (3/(2*(b-2/9)))
    obtain ⟨z,hz,hz'⟩ := Layers.construction (k+2) (by omega)
    have e : 3/(2*((k+2:ℕ):ℝ)) < b-2/9 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by linarith : 0 < 2*(b-2/9))] at hk
      push_cast
      linarith
    linarith [hb hz]

end RandicClawFree
