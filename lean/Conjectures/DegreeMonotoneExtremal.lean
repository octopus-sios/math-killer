import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-monotone extremal graphs: two uniform equalities fail

Caro–Lauri–Zarb (arXiv:1405.1812v1, §5) and Caro–Tuza
(arXiv:2612.16388v1, §6, first question). See `family` and `witness93`.
The two sources interchange the letters f and g. We use `pathMax` for the
unrestricted graph extremum, indexed by the largest allowed path order r.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace DegreeMonotoneExtremal

/-- All degree-monotone paths have at most r vertices. -/
def PathBound {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ (m : ℕ) (p : Fin m → V), Function.Injective p →
    (∀ i j : Fin m, i.val + 1 = j.val → G.Adj (p i) (p j)) →
    (Monotone (fun i => G.degree (p i)) ∨ Antitone (fun i => G.degree (p i))) →
    m ≤ r

/-- CLZ f(n,r+1), or CT g(n,r+1). -/
def pathMax (n r : ℕ) : ℕ := sSup {e : ℕ |
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ PathBound G r ∧ G.edgeFinset.card = e}

theorem le_pathMax {V : Type} [Fintype V] (G : SimpleGraph V)
    {n r : ℕ} (hn : Fintype.card V = n) (hp : PathBound G r) :
    G.edgeFinset.card ≤ pathMax n r := by
  unfold pathMax
  refine le_csSup ?_ ?_
  · exact ⟨n * n, by
      rintro _ ⟨W, inst, H, hc, _, rfl⟩
      have h : 2 * H.edgeFinset.card ≤ n * n := by
        rw [← H.sum_degrees_eq_twice_card_edges]
        calc
          _ ≤ ∑ _ : W, n := sum_le_sum fun v _ => (H.degree_lt_card_verts v).le.trans_eq hc
          _ = _ := by simp [hc]
      omega⟩
  · exact ⟨V, inferInstance, G, hn, hp, rfl⟩

/-- The t ordinary classes have sizes 3 through t+2. The two
exceptional classes are each marked with two halves. -/
abbrev Vertex (t d : ℕ) :=
  (Σ i : Fin t, Fin (i.val + 3)) ⊕ ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin (d + 1)))

variable {t d : ℕ}

def linked : Vertex t d → Vertex t d → Prop
  | .inl x, .inl y => x.1 ≠ y.1
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inr _), .inr (.inr _) => False
  | .inr (.inl x), .inr (.inr y) => x.1 ≠ y.1
  | .inr (.inr x), .inr (.inl y) => x.1 ≠ y.1

def graph (t d : ℕ) : SimpleGraph (Vertex t d) where
  Adj := linked
  symm := by
    constructor
    rintro (x | (x | x)) (y | (y | y)) <;> simp [linked, ne_comm]
  loopless := by
    constructor
    rintro (x | (x | x)) <;> simp [linked]

def label : Vertex t d → Fin (t + 2)
  | .inl x => ⟨x.1.val, by omega⟩
  | .inr (.inl _) => ⟨t, by omega⟩
  | .inr (.inr _) => ⟨t + 1, by omega⟩

theorem label_ne {v w : Vertex t d} (h : (graph t d).Adj v w) : label v ≠ label w := by
  rcases v with x | (x | x) <;> rcases w with y | (y | y) <;>
    simp [graph, linked, label, Fin.ext_iff] at h ⊢ <;> omega

private theorem count_nonadj {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.degree v + (∑ w, if ¬ G.Adj v w then 1 else 0) = Fintype.card V := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,
    card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  exact (sum_const_nat (m := 1) fun w _ => by by_cases h : G.Adj v w <;> simp [h]).trans
    (by simp)

theorem deficit (ht : t + 2 = 3 * d) (v : Vertex t d) :
    (graph t d).degree v + (label v).val + 3 = Fintype.card (Vertex t d) := by
  rw [add_assoc, ← count_nonadj (graph t d) v]
  congr 1
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, Fin.sum_univ_two]
  rcases v with x | (⟨b, y⟩ | ⟨b, y⟩)
  · simp [graph, linked, label, -Finset.sum_boole]
  · fin_cases b <;> simp [graph, linked, label] <;> omega
  · fin_cases b <;> simp [graph, linked, label] <;> omega

theorem path_bound (ht : t + 2 = 3 * d) : PathBound (graph t d) (t + 2) := by
  intro m p _ hadj hmono
  have sep : ∀ i j, i < j → label (p i) ≠ label (p j) := by
    intro i j hij he
    let k : Fin m := ⟨i.val + 1, by omega⟩
    have hik : i ≤ k := by simp [k, Fin.le_def]
    have hkj : k ≤ j := by simp [k, Fin.le_def]; omega
    apply label_ne (hadj i k rfl)
    apply Fin.ext
    have h1 := deficit ht (p i)
    have h2 := deficit ht (p k)
    have h3 := deficit ht (p j)
    rw [← he] at h3
    rcases hmono with h | h <;> have ha := h hik <;> have hb := h hkj <;>
      dsimp only at ha hb <;> omega
  have inj : Function.Injective (fun i => label (p i)) := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => sep _ _ h he.symm)
      (le_of_not_gt fun h => sep _ _ h he)
  simpa using Fintype.card_le_of_injective _ inj

theorem order_graph (t d : ℕ) :
    Fintype.card (Vertex t d) = (∑ i ∈ range t, (i + 3)) + 2 * d + 2 * (d + 1) := by
  simp [Vertex, Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => i + 3), add_assoc]

theorem edge_identity (ht : t + 2 = 3 * d) :
    2 * (graph t d).edgeFinset.card + ((∑ i ∈ range t, (i + 3)^2) +
      2 * d * (3 * d + 1) + 2 * (d + 1) * (3 * d + 2)) =
      (Fintype.card (Vertex t d))^2 := by
  have total : (∑ v : Vertex t d, ((label v).val + 3)) =
      (∑ i ∈ range t, (i + 3)^2) + 2 * d * (3 * d + 1) + 2 * (d + 1) * (3 * d + 2) := by
    have h : (∑ i : Fin t, (i.val + 3) * (i.val + 3)) =
        ∑ i ∈ range t, (i + 3)^2 := by
      simp only [sq]
      exact Fin.sum_univ_eq_sum_range (fun i => (i + 3) * (i + 3)) t
    simp [Fintype.sum_sum_type, Fintype.sum_sigma, label, Fintype.card_prod, h]
    rw [show t + 3 = 3 * d + 1 by omega, show t + 1 + 3 = 3 * d + 2 by omega]
    ring
  rw [← total, ← (graph t d).sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
  exact (sum_const_nat (m := Fintype.card (Vertex t d)) fun v _ => by
    rw [← add_assoc, deficit ht]).trans (by simp [sq])

/-- Even if connectedness is required, the examples qualify. -/
theorem connected (h : 2 ≤ t) (d : ℕ) : (graph t d).Connected := by
  let i : Fin t := ⟨0, by omega⟩
  let j : Fin t := ⟨1, by omega⟩
  let a : Vertex t d := .inl ⟨i, 0⟩
  let b : Vertex t d := .inl ⟨j, 0⟩
  have ab : (graph t d).Adj a b := by
    change i ≠ j
    simp [i, j]
  have reach (x : Vertex t d) : (graph t d).Reachable a x := by
    rcases x with x | x
    · by_cases hi : i = x.1
      · have hb : (graph t d).Adj b (.inl x) := by
          change j ≠ x.1
          rw [← hi]
          simp [i, j]
        exact ab.reachable.trans hb.reachable
      · exact Adj.reachable (show (graph t d).Adj a (.inl x) from hi)
    · exact Adj.reachable (show (graph t d).Adj a (.inr x) from trivial)
  exact (connected_iff_exists_forall_reachable _).mpr ⟨a, reach⟩

/-! ## The two distinct-part objectives -/

variable {n r : ℕ}

def Parts (n : ℕ) (a : Fin r → ℕ) : Prop :=
  (∀ i, 1 ≤ a i) ∧ StrictMono a ∧ ∑ i, a i = n

def cross (a : Fin r → ℕ) : ℕ := ∑ i, ∑ j, if i < j then a i * a j else 0
def inside (a : Fin r → ℕ) : ℕ := ∑ i, (a i).choose 2

/-- CLZ g(n,r+1). -/
def partMax (n r : ℕ) : ℕ :=
  sSup {e | ∃ a : Fin r → ℕ, Parts n a ∧ cross a = e}

/-- CT Q_r(n); their f(n,r+1) is n.choose 2 - Q n r. -/
def Q (n r : ℕ) : ℕ :=
  sInf {e | ∃ a : Fin r → ℕ, Parts n a ∧ inside a = e}

theorem cross_id {a : Fin r → ℕ} (h : Parts n a) :
    2 * cross a + ∑ i, (a i)^2 = n^2 := by
  let f := fun i j : Fin r => if i < j then a i * a j else 0
  have hc : cross a = ∑ i, ∑ j, f i j := rfl
  have hr : cross a = ∑ i, ∑ j, f j i := by rw [sum_comm]; rfl
  have diag : ∀ i, (a i)^2 = ∑ j, if i = j then (a i)^2 else 0 := by
    intro i
    simp
  rw [two_mul]
  calc
    _ = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) + ∑ i, (a i)^2 := by rw [← hr, ← hc]
    _ = ∑ i, ∑ j, a i * a j := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [diag i, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hij | hij | hij
      · simp [f, hij, hij.ne, not_lt.mpr hij.le]
      · simp [f, hij, sq]
      · simp [f, hij, hij.ne', not_lt.mpr hij.le, mul_comm]
    _ = n^2 := by rw [sq, ← h.2.2, sum_mul]; simp_rw [mul_sum]

private theorem choose_id (x : ℕ) : 2 * x.choose 2 + x = x^2 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem inside_id {a : Fin r → ℕ} (h : Parts n a) :
    2 * inside a + n = ∑ i, (a i)^2 := by
  unfold inside
  rw [mul_sum, ← h.2.2, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => choose_id _

/-! ## A single crossing proves optimality -/

/-- The list 2,...,r+2 with c+2 missing (for c ≤ r), indexed from zero. -/
def sizes (r c : ℕ) (i : Fin r) : ℕ := if i.val < c then i.val + 2 else i.val + 3

theorem sizes_strict (r c : ℕ) : StrictMono (sizes r c) := by
  intro i j hij
  unfold sizes
  split_ifs <;> omega

theorem sum_sizes (r c : ℕ) (hc : c ≤ r) (F : ℕ → ℕ) :
    (∑ i, F (sizes r c i)) + F (c + 2) =
      F 2 + ∑ i ∈ range r, F (i + 3) := by
  let f := fun i : ℕ => F (if i < c then i + 2 else i + 3)
  have aux : ∀ m, (∑ i ∈ range m, f i) + F (min c m + 2) =
      F 2 + ∑ i ∈ range m, F (i + 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ]
      by_cases h : m < c
      · rw [min_eq_right h.le] at ih
        rw [min_eq_right h, show f m = F (m + 2) by simp [f, h],
          show m + 1 + 2 = m + 3 by omega]
        omega
      · rw [min_eq_left (le_of_not_gt h)] at ih
        simp only [f, ite_eq_right h, min_eq_left (show c ≤ m + 1 by omega)] at *
        omega
  change (∑ i : Fin r, f i.val) + _ = _
  rw [Fin.sum_univ_eq_sum_range f]
  simpa only [min_eq_left hc] using aux r

private theorem offset_mono {a : Fin r → ℕ} (ha : StrictMono a) :
    Monotone (fun i => a i - i.val) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ r =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have := ha (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

private theorem tangent {x y z : ℕ} (h : x ≤ y ∧ y ≤ z ∨ z ≤ y ∧ y ≤ x) :
    y^2 + 2 * z * x ≤ x^2 + 2 * z * y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h2
    nlinarith
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h2
    nlinarith

theorem min_squares {a : Fin r → ℕ} (ha : StrictMono a) (c : ℕ)
    (he : ∑ i, a i = ∑ i, sizes r c i) :
    ∑ i, (sizes r c i)^2 ≤ ∑ i, (a i)^2 := by
  let b := sizes r c
  have hb : StrictMono b := sizes_strict r c
  let s := univ.filter fun i => a i < b i
  by_cases hs : s.Nonempty
  · let k := s.max' hs
    have hk : a k < b k := (mem_filter.mp (s.max'_mem hs)).2
    have single (i : Fin r) : a i ≤ b i ∧ b i ≤ b k ∨ b k ≤ b i ∧ b i ≤ a i := by
      by_cases h : i ≤ k
      · refine Or.inl ⟨?_, hb.monotone h⟩
        have h' : a i - i.val ≤ a k - k.val := offset_mono ha h
        unfold b sizes at hk ⊢
        split_ifs at hk ⊢ <;> omega
      · refine Or.inr ⟨hb.monotone (le_of_not_ge h), le_of_not_gt fun hi => h ?_⟩
        exact s.le_max' i (mem_filter.mpr ⟨mem_univ _, hi⟩)
    have hsum : (∑ i, ((b i)^2 + 2 * b k * a i)) ≤
        ∑ i, ((a i)^2 + 2 * b k * b i) :=
      sum_le_sum fun i _ => tangent (single i)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, he] at hsum
    exact Nat.le_of_add_le_add_right hsum
  · refine sum_le_sum fun i _ => Nat.pow_le_pow_left (le_of_not_gt fun hi => hs ?_) 2
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

theorem optimal {c : ℕ} (hn : ∑ i, sizes r c i = n) :
    partMax n r = cross (sizes r c) ∧ n.choose 2 - Q n r = cross (sizes r c) := by
  have hb : Parts n (sizes r c) :=
    ⟨fun i => by unfold sizes; split <;> omega, sizes_strict r c, hn⟩
  have hx := cross_id hb
  have hy := inside_id hb
  have cmp (a : Fin r → ℕ) (ha : Parts n a) :
      cross a ≤ cross (sizes r c) ∧ inside (sizes r c) ≤ inside a := by
    have := min_squares ha.2.1 c (ha.2.2.trans hn.symm)
    have h1 := cross_id ha
    have h2 := inside_id ha
    omega
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨_, hb, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (cmp a ha).1
  · have hq : Q n r = inside (sizes r c) := by
      apply IsLeast.csInf_eq
      refine ⟨⟨_, hb, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact (cmp a ha).2
    have := choose_id n
    omega

/-! ## Comparing the graph with the optimum -/

private theorem triangular (t : ℕ) :
    (∑ i ∈ range t, (i + 3)) + 3 = (t + 3).choose 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [sum_range_succ, show t.succ + 3 = (t + 3) + 1 by omega,
      Nat.choose_succ_succ, Nat.choose_one_right]
    change _ = t + 3 + (t + 3).choose 2
    omega

/-- Order of the shifted example. -/
def N (d : ℕ) := (3 * d + 1).choose 2 + 4 * d - 1

theorem order_eq (ht : t + 2 = 3 * d) : Fintype.card (Vertex t d) = N d := by
  rw [order_graph, N, ← show t + 3 = 3 * d + 1 by omega, ← triangular]
  omega

theorem threshold (hd : 4 ≤ d) :
    (3 * d) * (3 * d + 3) ≤ 2 * N d ∧ (3 * d + 1).choose 2 ≤ N d := by
  have h := choose_id (3 * d + 1)
  unfold N
  constructor
  · have h' : (3 * d) * (3 * d + 3) = 2 * (3 * d + 1).choose 2 + 6 * d := by
      linarith
    omega
  · omega

private theorem compare_sums (ht : t + 2 = 3 * d) (hd : 4 ≤ d) (F : ℕ → ℕ) :
    (∑ i, F (sizes (t + 2) (2 * d + 1) i)) + F (2 * d + 3) =
      F 2 + ((∑ i ∈ range t, F (i + 3)) + F (3 * d + 1) + F (3 * d + 2)) := by
  have h := sum_sizes (t + 2) (2 * d + 1) (by omega) F
  rw [sum_range_succ, sum_range_succ, show t + 3 = 3 * d + 1 by omega,
    show t + 1 + 3 = 3 * d + 2 by omega] at h
  exact h

theorem gap (ht : t + 2 = 3 * d) (hd : 4 ≤ d) :
    partMax (N d) (3 * d) = (N d).choose 2 - Q (N d) (3 * d) ∧
    (graph t d).edgeFinset.card + 3 * d + 2 = partMax (N d) (3 * d) + d^2 := by
  have hn : ∑ i, sizes (t + 2) (2 * d + 1) i = N d := by
    have h := compare_sums ht hd (fun x => x)
    rw [← order_eq ht, order_graph]
    omega
  obtain ⟨hm, hq⟩ := optimal hn
  have crossEq := cross_id (show Parts (N d) (sizes (t + 2) (2 * d + 1)) from
    ⟨fun i => by unfold sizes; split <;> omega, sizes_strict _ _, hn⟩)
  have he := edge_identity ht
  rw [order_eq ht] at he
  have hsq := compare_sums ht hd (fun x => x^2)
  constructor
  · rw [← ht]
    exact hm.trans hq.symm
  · rw [← ht, hm]
    linarith only [crossEq, he, hsq, ht]

/-- Every d ≥ 4 supplies an example in both ranges. In particular
the gap over the complete distinct-part maximum is d² − 3d − 2. -/
theorem family (d : ℕ) (hd : 4 ≤ d) :
    (3 * d) * (3 * d + 3) ≤ 2 * N d ∧ (3 * d + 1).choose 2 ≤ N d ∧
    Fintype.card (Vertex (3 * d - 2) d) = N d ∧
    (graph (3 * d - 2) d).Connected ∧ PathBound (graph (3 * d - 2) d) (3 * d) ∧
    partMax (N d) (3 * d) = (N d).choose 2 - Q (N d) (3 * d) ∧
    (graph (3 * d - 2) d).edgeFinset.card + 3 * d + 2 = partMax (N d) (3 * d) + d^2 ∧
    partMax (N d) (3 * d) + (d^2 - 3 * d - 2) ≤ pathMax (N d) (3 * d) ∧
    partMax (N d) (3 * d) < pathMax (N d) (3 * d) := by
  have ht : 3 * d - 2 + 2 = 3 * d := by omega
  have hp := path_bound ht
  rw [ht] at hp
  obtain ⟨h1, h2⟩ := threshold hd
  obtain ⟨h3, h4⟩ := gap ht hd
  refine ⟨h1, h2, order_eq ht, connected (by omega) d, hp, h3, h4, ?_⟩
  have h := le_pathMax _ (order_eq ht) hp
  have hsq : 3 * d + 2 < d^2 := by nlinarith
  omega

theorem witness93 :
    Fintype.card (Vertex 10 4) = 93 ∧ PathBound (graph 10 4) 12 ∧
    (graph 10 4).edgeFinset.card = 3880 ∧
    partMax 93 12 = 3878 ∧ (93 : ℕ).choose 2 - Q 93 12 = 3878 ∧
    3880 ≤ pathMax 93 12 := by
  have ho : Fintype.card (Vertex 10 4) = 93 := (order_eq (t := 10) (d := 4) rfl).trans
    (by decide)
  have hp : PathBound (graph 10 4) 12 := path_bound (d := 4) (t := 10) rfl
  have he : (graph 10 4).edgeFinset.card = 3880 := by
    have h := edge_identity (d := 4) (t := 10) rfl
    rw [ho, show (∑ i ∈ range 10, (i + 3)^2) = 645 by decide] at h
    exact (show ∀ x : ℕ, 2 * x + 889 = 8649 → x = 3880 by intro x hx; omega) _ h
  obtain ⟨h1, h2⟩ := gap (d := 4) (t := 10) rfl (by decide)
  rw [show N 4 = 93 by decide, show 3 * 4 = 12 by decide] at h1 h2
  rw [he] at h2
  have hl := le_pathMax _ ho hp
  rw [he] at hl
  have hm : partMax 93 12 = 3878 := by omega
  exact ⟨ho, hp, he, hm, h1.symm.trans hm, hl⟩

/-- CLZ §5: k is the forbidden number of vertices. -/
theorem not_caro_lauri_zarb :
    ¬ ∀ k n : ℕ, 3 ≤ k → (k - 1)*(k + 2) ≤ 2 * n →
      pathMax n (k - 1) = partMax n (k - 1) := by
  intro h
  have hh : pathMax 93 12 = partMax 93 12 := h 13 93 (by decide) (by decide)
  obtain ⟨_, _, _, h1, _, h2⟩ := witness93
  omega

/-- CT §6(1): no uniform equality down to the triangular number. -/
theorem not_caro_tuza :
    ¬ ∀ r n : ℕ, 2 ≤ r → (r + 1).choose 2 ≤ n →
      pathMax n r = n.choose 2 - Q n r := by
  intro h
  have hh : pathMax 93 12 = (93 : ℕ).choose 2 - Q 93 12 := h 12 93 (by decide) (by decide)
  obtain ⟨_, _, _, _, h1, h2⟩ := witness93
  omega

end DegreeMonotoneExtremal
