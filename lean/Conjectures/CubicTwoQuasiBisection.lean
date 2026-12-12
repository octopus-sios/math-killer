import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Noncentral gaps in black spectra

Counterexamples to the first assertion of Hao, Luo and Máčajová, arXiv:2612.10042,
Conjecture 4.1. On a cycle of length 2m (m ≥ 2) add the antipodal matching.
Subdivide the cycle edges, attaching a once-subdivided K₃,₃ to each new vertex.
The eight auxiliary vertices per cycle edge always split four and four.
The remaining core cannot have exactly one vertex of either colour.
-/

namespace CubicTwoQuasiBisection

open SimpleGraph Finset

section Definitions

variable {V : Type*} [Fintype V]

/-- Spanning graph retaining exactly the monochromatic edges. -/
def mono (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ c w = c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- All monochromatic components have order at most two. -/
def Valid (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ v, {w | (mono G c).Reachable v w}.ncard ≤ 2

def black (c : V → Bool) : ℕ := #{v | c v = true}

def spectrum (G : SimpleGraph V) : Set ℕ := {b | ∃ c, Valid G c ∧ black c = b}

def IntervalExceptMiddle (G : SimpleGraph V) : Prop :=
  ∀ a ∈ spectrum G, ∀ b ∈ spectrum G, ∀ k : ℕ, a < k → k < b →
    k ≠ Fintype.card V / 2 → k ∈ spectrum G

theorem valid_iff (G : SimpleGraph V) (c : V → Bool) :
    Valid G c ↔ ∀ v x y, G.Adj v x → G.Adj v y → c x = c v → c y = c v → x = y := by
  let M := mono G c
  constructor
  · intro h v x y hx hy cx cy
    by_contra hxy
    have hsub : ({v, x, y} : Set V) ⊆ {w | M.Reachable v w} := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact Reachable.rfl
      · exact (show M.Adj v w from ⟨hx, cx⟩).reachable
      · exact (show M.Adj v w from ⟨hy, cy⟩).reachable
    have h3 := (Set.ncard_le_ncard hsub).trans (h v)
    rw [Set.ncard_insert_of_notMem (by simp [hx.ne, hy.ne]), Set.ncard_pair hxy] at h3
    omega
  · intro h v
    have unique {a b d} (hab : M.Adj a b) (had : M.Adj a d) : b = d :=
      h a b d hab.1 had.1 hab.2 had.2
    have near : ∀ w, M.Reachable v w → w = v ∨ M.Adj v w := by
      intro w hw
      rw [reachable_iff_reflTransGen] at hw
      induction hw with
      | refl => exact Or.inl rfl
      | tail _ he ih =>
        rcases ih with rfl | ha
        · exact Or.inr he
        · exact Or.inl (unique he ha.symm)
    by_cases hn : ∃ x, M.Adj v x
    · obtain ⟨x, hx⟩ := hn
      have sub : {w | M.Reachable v w} ⊆ ({v, x} : Set V) := by
        intro w hw
        exact (near w hw).imp_right fun hw' => unique hw' hx
      exact (Set.ncard_le_ncard sub).trans (Set.ncard_pair hx.ne).le
    · have sub : {w | M.Reachable v w} ⊆ ({v} : Set V) := by
        intro w hw
        exact (near w hw).resolve_right (fun he => hn ⟨w, he⟩)
      exact (Set.ncard_le_ncard sub).trans (by simp)

theorem valid_neg {G : SimpleGraph V} {c : V → Bool} (hc : Valid G c) :
    Valid G (fun v => !c v) := by
  rw [valid_iff] at *
  intro v x y hx hy h₁ h₂
  exact hc v x y hx hy (by simpa using h₁) (by simpa using h₂)

theorem black_add_neg (c : V → Bool) :
    black c + black (fun v => !c v) = Fintype.card V := by
  simpa [black] using card_filter_add_card_filter_not (s := univ) (fun v => c v = true)

end Definitions

inductive Role
  | core | sub | root | a | a₁ | a₂ | b | b₁ | b₂
  deriving DecidableEq

open Role

instance : Fintype Role where
  elems := {core, sub, root, a, a₁, a₂, b, b₁, b₂}
  complete r := by cases r <;> simp

abbrev Idx (m : ℕ) := Fin (2*m)
abbrev Vertex (m : ℕ) := Idx m × Role

theorem order (m : ℕ) : Fintype.card (Vertex m) = 18*m := by
  rw [Fintype.card_prod, Fintype.card_fin, show Fintype.card Role = 9 by decide]
  omega

variable {m : ℕ}

def nxt (i : Idx m) : Idx m :=
  ⟨if i.val + 1 < 2*m then i.val + 1 else 0, by split <;> omega⟩

def prv (i : Idx m) : Idx m :=
  ⟨if i.val = 0 then 2*m - 1 else i.val - 1, by split <;> omega⟩

def mate (i : Idx m) : Idx m :=
  ⟨if i.val < m then i.val + m else i.val - m, by split <;> omega⟩

@[simp] theorem nxt_prv (i : Idx m) : nxt (prv i) = i := by
  apply Fin.ext; simp only [nxt, prv]; split_ifs <;> omega

@[simp] theorem prv_nxt (i : Idx m) : prv (nxt i) = i := by
  apply Fin.ext
  by_cases h : i.val + 1 < 2*m
  · simp [nxt, prv, h]
  · simp [nxt, prv, h]; omega

@[simp] theorem mate_mate (i : Idx m) : mate (mate i) = i := by
  apply Fin.ext; simp only [mate]; split_ifs <;> omega

@[simp] theorem ne_mate (i : Idx m) : i ≠ mate i := by
  simp only [ne_eq, Fin.ext_iff, mate]; split_ifs <;> omega

@[simp] theorem ne_nxt (i : Idx m) : i ≠ nxt i := by
  simp only [ne_eq, Fin.ext_iff, nxt]; split_ifs <;> omega

@[simp] theorem ne_prv (i : Idx m) : i ≠ prv i := by
  simp only [ne_eq, Fin.ext_iff, prv]; split_ifs <;> omega

/-- The cycle segment is core(i) — sub(i) — core(i+1).
The root subdivides a—b in K₃,₃ and is joined to sub(i). -/
def nbrs : Vertex m → Vertex m × Vertex m × Vertex m
  | (i, core) => ((mate i, core), (i, sub), (prv i, sub))
  | (i, sub)  => ((i, core), (nxt i, core), (i, root))
  | (i, root) => ((i, sub), (i, a), (i, b))
  | (i, a)    => ((i, root), (i, b₁), (i, b₂))
  | (i, a₁)   => ((i, b), (i, b₁), (i, b₂))
  | (i, a₂)   => ((i, b), (i, b₁), (i, b₂))
  | (i, b)    => ((i, root), (i, a₁), (i, a₂))
  | (i, b₁)   => ((i, a), (i, a₁), (i, a₂))
  | (i, b₂)   => ((i, a), (i, a₁), (i, a₂))

def hits (v w : Vertex m) : Prop :=
  w = (nbrs v).1 ∨ w = (nbrs v).2.1 ∨ w = (nbrs v).2.2

def graph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj := hits
  symm := by
    constructor
    rintro ⟨i, r⟩ w h
    cases r <;> simp only [hits, nbrs] at h <;> rcases h with rfl | rfl | rfl <;>
      simp [hits, nbrs]
  loopless := by
    constructor
    rintro ⟨i, r⟩
    cases r <;> simp [hits, nbrs]

instance (m : ℕ) : DecidableRel (graph m).Adj := fun v w => by
  change Decidable (hits v w)
  unfold hits
  infer_instance

private theorem distinct (v : Vertex m) :
    (nbrs v).1 ≠ (nbrs v).2.1 ∧ (nbrs v).1 ≠ (nbrs v).2.2 ∧
    (nbrs v).2.1 ≠ (nbrs v).2.2 := by
  obtain ⟨i, r⟩ := v
  cases r <;> simp [nbrs]

theorem cubic (m : ℕ) : (graph m).IsRegularOfDegree 3 := by
  intro v
  have eq : (graph m).neighborFinset v = {(nbrs v).1, (nbrs v).2.1, (nbrs v).2.2} := by
    ext w
    rw [mem_neighborFinset]
    simp [graph, hits]
  obtain ⟨h, h', h''⟩ := distinct v
  rw [degree, eq]
  simp [h, h', h'']

theorem connected (hm : 2 ≤ m) : (graph m).Connected := by
  let start : Vertex m := (⟨0, by omega⟩, core)
  have path (k : ℕ) (hk : k < 2*m) :
      (graph m).Reachable start (⟨k, hk⟩, core) := by
    induction k with
    | zero => exact Reachable.rfl
    | succ k ih =>
      let i : Idx m := ⟨k, by omega⟩
      have h : nxt i = ⟨k+1, hk⟩ := by apply Fin.ext; simp [nxt, i, hk]
      rw [← h]
      exact ((ih (by omega)).trans (show (graph m).Adj (i, core) (i, sub)
        from Or.inr (Or.inl rfl)).reachable).trans
          (show (graph m).Adj (i, sub) (nxt i, core) from Or.inr (Or.inl rfl)).reachable
  apply (graph m).connected_iff_exists_forall_reachable.mpr
  refine ⟨start, ?_⟩
  rintro ⟨i, r⟩
  have step {s t : Role} (h : (graph m).Reachable start (i, s))
      (e : hits (i, s) (i, t)) : (graph m).Reachable start (i, t) :=
    h.trans (show (graph m).Adj _ _ from e).reachable
  have hc := path i.val i.isLt
  have hs := step (t := sub) hc (Or.inr (Or.inl rfl))
  have hr := step (t := root) hs (Or.inr (Or.inr rfl))
  have ha := step (t := a) hr (Or.inr (Or.inl rfl))
  have hb := step (t := b) hr (Or.inr (Or.inr rfl))
  cases r
  · exact hc
  · exact hs
  · exact hr
  · exact ha
  · exact step hb (Or.inr (Or.inl rfl))
  · exact step hb (Or.inr (Or.inr rfl))
  · exact hb
  · exact step ha (Or.inr (Or.inl rfl))
  · exact step ha (Or.inr (Or.inr rfl))

/-- Pair the cores across the cycle, use all sub–root bridges, and
match the six remaining vertices within each copy of K₃,₃ minus one edge. -/
def partner : Vertex m → Vertex m
  | (i, core) => (mate i, core)
  | (i, sub) => (i, root)
  | (i, root) => (i, sub)
  | (i, a) => (i, b₁)
  | (i, b₁) => (i, a)
  | (i, a₁) => (i, b)
  | (i, b) => (i, a₁)
  | (i, a₂) => (i, b₂)
  | (i, b₂) => (i, a₂)

def matching (m : ℕ) : (graph m).Subgraph where
  verts := Set.univ
  Adj v w := w = partner v
  adj_sub := by
    rintro ⟨i, r⟩ _ rfl
    cases r <;> simp [graph, hits, nbrs, partner]
  edge_vert := fun _ => Set.mem_univ _
  symm := by
    constructor
    rintro ⟨i, r⟩ _ rfl
    cases r <;> simp [partner]

theorem perfect (m : ℕ) : (matching m).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr fun v => ⟨partner v, rfl, fun _ h => h⟩

/-- The vertex with colour x has at most one neighbour of colour x. -/
def OK (x p q r : Bool) : Prop :=
  (p = x → q ≠ x) ∧ (p = x → r ≠ x) ∧ (q = x → r ≠ x)

instance (x p q r : Bool) : Decidable (OK x p q r) := by
  unfold OK
  infer_instance

theorem ok_iff (c : Vertex m → Bool) : Valid (graph m) c ↔
    ∀ v, OK (c v) (c (nbrs v).1) (c (nbrs v).2.1) (c (nbrs v).2.2) := by
  rw [valid_iff]
  constructor
  · intro h v
    obtain ⟨hpq, hpr, hqr⟩ := distinct v
    have hp : (graph m).Adj v (nbrs v).1 := Or.inl rfl
    have hq : (graph m).Adj v (nbrs v).2.1 := Or.inr (Or.inl rfl)
    have hr : (graph m).Adj v (nbrs v).2.2 := Or.inr (Or.inr rfl)
    exact ⟨fun h₁ h₂ => hpq (h _ _ _ hp hq h₁ h₂),
      fun h₁ h₂ => hpr (h _ _ _ hp hr h₁ h₂),
      fun h₁ h₂ => hqr (h _ _ _ hq hr h₁ h₂)⟩
  · intro h v x y hx hy cx cy
    obtain ⟨hpq, hpr, hqr⟩ := h v
    change hits v x at hx
    change hits v y at hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | rfl | solve_by_elim [False.elim]

private def bit (x : Bool) : ℕ := if x = true then 1 else 0

/-- Only eight Boolean variables, with no hypothesis at the subdivider s. -/
private theorem four : ∀ s r x y z u v w : Bool,
    OK r s x u → OK x r v w → OK y u v w → OK z u v w →
    OK u r y z → OK v x y z → OK w x y z →
    bit s + bit r + bit x + bit y + bit z + bit u + bit v + bit w = 4 := by
  decide

private theorem cell (c : Vertex m → Bool) (hc : Valid (graph m) c) (i : Idx m) :
    (∑ r : Role, bit (c (i, r))) = bit (c (i, core)) + 4 := by
  have h := (ok_iff c).mp hc
  have h4 := four (c (i, sub)) (c (i, root)) (c (i, a)) (c (i, a₁))
    (c (i, a₂)) (c (i, b)) (c (i, b₁)) (c (i, b₂)) (h (i, root))
    (h (i, a)) (h (i, a₁)) (h (i, a₂)) (h (i, b)) (h (i, b₁)) (h (i, b₂))
  rw [show (univ : Finset Role) = {core, sub, root, a, a₁, a₂, b, b₁, b₂} from rfl]
  simp
  omega

private theorem sum_bit {V : Type*} [Fintype V] (c : V → Bool) :
    (∑ v, bit (c v)) = black c := by
  simp [bit, black]

theorem count (c : Vertex m → Bool) (hc : Valid (graph m) c) :
    black c = black (fun i : Idx m => c (i, core)) + 8*m := by
  rw [← sum_bit, Fintype.sum_prod_type]
  simp_rw [cell c hc]
  rw [sum_add_distrib, sum_bit, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- With one black core, the cores immediately before and after it are
white with white mates. This forces both intervening subdividers black. -/
theorem not_one (hm : 2 ≤ m) (c : Vertex m → Bool) (hc : Valid (graph m) c) :
    black (fun i : Idx m => c (i, core)) ≠ 1 := by
  intro h1
  obtain ⟨i, hi⟩ := card_eq_one.mp h1
  have f (j : Idx m) : c (j, core) = true ↔ j = i := by
    have h := Finset.ext_iff.mp hi j
    simpa using h
  have tr := (f i).mpr rfl
  have wh (j : Idx m) (hj : j ≠ i) : c (j, core) = false := by
    simpa using mt (f j).mp hj
  have hn : mate (nxt i) ≠ i := by
    simp only [ne_eq, Fin.ext_iff, mate, nxt]; split_ifs <;> omega
  have hp : mate (prv i) ≠ i := by
    simp only [ne_eq, Fin.ext_iff, mate, prv]; split_ifs <;> omega
  have h := (ok_iff c).mp hc
  have hR := h (nxt i, core)
  have hL := h (prv i, core)
  simp only [nbrs, prv_nxt, wh _ hn, wh _ (ne_nxt i).symm] at hR
  simp only [nbrs, wh _ hp, wh _ (ne_prv i).symm] at hL
  have h₁ : c (i, sub) = true := by simpa using hR.2.1 rfl
  have h₂ : c (prv i, sub) = true := by simpa using hL.1 rfl
  exact (h (i, core)).2.2 (h₁.trans tr.symm) (h₂.trans tr.symm)

/-- Make the subdivider white if each core is black, black otherwise. -/
def extend (d : Idx m → Bool) : Vertex m → Bool
  | (i, core) => d i
  | (i, sub) => !(d i && d (nxt i))
  | (i, root) => d i && d (nxt i)
  | (_, a) | (_, a₁) | (_, a₂) => true
  | (_, b) | (_, b₁) | (_, b₂) => false

private theorem core_ok : ∀ x y z u : Bool,
    (x = true → y = false ∧ (z = true ∨ u = true)) →
    OK x y (!(x && z)) (!(u && x)) := by decide

private theorem extend_valid (d : Idx m → Bool)
    (hd : ∀ i, d i = true → d (mate i) = false ∧ (d (nxt i) = true ∨ d (prv i) = true)) :
    Valid (graph m) (extend d) := by
  rw [ok_iff]
  rintro ⟨i, r⟩
  cases r
  · simp only [nbrs, extend, nxt_prv]
    exact core_ok _ _ _ _ (hd i)
  all_goals
    simp only [nbrs, extend]
    cases d i <;> cases d (nxt i) <;> decide

/-- A contiguous block of k black cores, no longer than half the cycle. -/
theorem block (k : ℕ) (hk : k ≤ m) (hne : k ≠ 1) :
    8*m + k ∈ spectrum (graph m) := by
  let d : Idx m → Bool := fun i => decide (i.val < k)
  have hd : Valid (graph m) (extend d) := by
    apply extend_valid
    intro i hi
    simp only [d, decide_eq_true_eq, decide_eq_false_iff_not, nxt, prv, mate] at *
    split_ifs <;> omega
  have hb : black d = k := by
    simp only [black, d, decide_eq_true_eq]
    exact Fin.card_filter_val_lt.trans (min_eq_right (by omega))
  refine ⟨extend d, hd, ?_⟩
  rw [count _ hd]
  change black d + 8*m = _
  omega

/-- Exact spectrum for all parameters, including the 36-vertex example. -/
theorem spectrum_iff (hm : 2 ≤ m) (k : ℕ) :
    k ∈ spectrum (graph m) ↔
      8*m ≤ k ∧ k ≤ 10*m ∧ k ≠ 8*m + 1 ∧ k + 1 ≠ 10*m := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    have p := count c hc
    have q := count _ (valid_neg hc)
    have h := black_add_neg c
    rw [order] at h
    have hx := not_one hm c hc
    have hy := not_one hm _ (valid_neg hc)
    omega
  · rintro ⟨lo, hi, h₁, h₂⟩
    by_cases h : k ≤ 9*m
    · have h' := block (m := m) (k - 8*m) (by omega) (by omega)
      rwa [show 8*m + (k - 8*m) = k by omega] at h'
    · obtain ⟨c, hc, hb⟩ := block (m := m) (10*m - k) (by omega) (by omega)
      refine ⟨fun v => !c v, valid_neg hc, ?_⟩
      have h' := black_add_neg c
      rw [order] at h'
      omega

theorem counterexamples (hm : 2 ≤ m) :
    Fintype.card (Vertex m) = 18*m ∧ (graph m).Connected ∧
    (graph m).IsRegularOfDegree 3 ∧ (matching m).IsPerfectMatching ∧
    9*m ∈ spectrum (graph m) ∧ ¬IntervalExceptMiddle (graph m) := by
  refine ⟨order m, connected hm, cubic m, perfect m, (spectrum_iff hm _).mpr (by omega), ?_⟩
  intro h
  have ha := (spectrum_iff hm (8*m)).mpr (by omega)
  have hb := (spectrum_iff hm (8*m+2)).mpr (by omega)
  have hg := h _ ha _ hb (8*m+1) (by omega) (by omega) (by rw [order]; omega)
  have := (spectrum_iff hm _).mp hg
  omega

theorem example36 : Fintype.card (Vertex 2) = 36 ∧ (graph 2).Connected ∧
    (graph 2).IsRegularOfDegree 3 ∧ spectrum (graph 2) = {16, 18, 20} ∧
    ¬IntervalExceptMiddle (graph 2) := by
  obtain ⟨h, p, q, _, _, r⟩ := counterexamples (m := 2) (by decide)
  refine ⟨h, p, q, ?_, r⟩
  ext k
  rw [spectrum_iff (by decide)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end CubicTwoQuasiBisection
