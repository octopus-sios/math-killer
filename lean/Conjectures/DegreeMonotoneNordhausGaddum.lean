import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Degree-monotone paths: the sharp asymptotic Nordhaus–Gaddum constant

Caro–Lauri–Zarb, arXiv:1405.1812, §§4–5. Paths count vertices.
The construction pairs main cliques and gives them complementary sets
of helper neighbors. Every helper sees exactly one clique per pair.
-/

open SimpleGraph Finset Filter
open scoped Classical Topology

noncomputable section
namespace DegreeMonotoneNordhausGaddum

section Paths

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- A list of distinct vertices with consecutive edges, with degrees
weakly monotone in either direction. We allow the empty list for order 0. -/
def DMP (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧
    (p.Pairwise (fun x y => G.degree x ≤ G.degree y) ∨
     p.Pairwise (fun x y => G.degree y ≤ G.degree x))

/-- The order of a longest degree-monotone path. -/
def mp : ℕ := sSup {k | ∃ p, DMP G p ∧ p.length = k}

private theorem bounded :
    BddAbove {k | ∃ p, DMP G p ∧ p.length = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨p, hp, rfl⟩
  exact hp.1.length_le_card

theorem le_mp {p : List V} (hp : DMP G p) : p.length ≤ mp G :=
  le_csSup (bounded G) ⟨p, hp, rfl⟩

theorem mp_le {r : ℕ} (h : ∀ p, DMP G p → p.length ≤ r) : mp G ≤ r := by
  have hn : Set.Nonempty {k | ∃ p, DMP G p ∧ p.length = k} :=
    ⟨0, [], ⟨by simp, by simp, .inl (by simp)⟩, rfl⟩
  obtain ⟨p, hp, he⟩ := Nat.sSup_mem hn (bounded G)
  exact he.symm.le.trans (h p hp)

/-! ## Lower bound by a grid injection -/

/-- Break ties by an arbitrary numbering. -/
private def key (x : V) : ℕ :=
  G.degree x * Fintype.card V + (Fintype.equivFin V x).val

private theorem key_lt {x y : V} (h : G.degree x < G.degree y) :
    key G x < key G y := by
  have he := Nat.mul_le_mul_right (Fintype.card V) h
  rw [Nat.succ_mul] at he
  unfold key
  have := (Fintype.equivFin V x).isLt
  omega

private theorem key_le {x y : V} (h : key G x ≤ key G y) :
    G.degree x ≤ G.degree y :=
  le_of_not_gt fun h' => h.not_gt (key_lt G h')

private theorem key_inj : Function.Injective (key G) := by
  intro x y he
  have e := le_antisymm (key_le G he.le) (key_le G he.ge)
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  unfold key at he
  rw [e] at he
  omega

/-- Count vertices *after* x, so ranks start at zero. -/
private def tails (x : V) : Set ℕ := {k | ∃ p : List V,
  (x :: p).IsChain G.Adj ∧ (x :: p).Pairwise (fun u v => key G u < key G v) ∧
  p.length = k}

private theorem tail_lt (x : V) {k : ℕ} (hk : k ∈ tails G x) : k < mp G := by
  obtain ⟨p, hc, ho, rfl⟩ := hk
  have hp : DMP G (x :: p) :=
    ⟨List.nodup_iff_pairwise_ne.mpr (ho.imp fun h he => h.ne (congrArg _ he)),
     hc, .inl (ho.imp fun h => key_le G h.le)⟩
  exact le_mp G hp

private theorem tails_bdd (x : V) : BddAbove (tails G x) :=
  ⟨mp G, fun _ hk => (tail_lt G x hk).le⟩

private theorem max_tail (x : V) : sSup (tails G x) ∈ tails G x :=
  Nat.sSup_mem ⟨0, [], by simp⟩ (tails_bdd G x)

private def rank (x : V) : Fin (mp G) := ⟨_, tail_lt G x (max_tail G x)⟩

private theorem extend {x y : V} (he : G.Adj x y) (hk : key G x < key G y) :
    rank G y < rank G x := by
  obtain ⟨p, hc, ho, hl⟩ := max_tail G y
  have h : (y :: p).length ∈ tails G x := by
    refine ⟨y :: p, List.isChain_cons_cons.mpr ⟨he, hc⟩, List.pairwise_cons.mpr ⟨?_, ho⟩, rfl⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hk
    · exact hk.trans (List.pairwise_cons.mp ho |>.1 z hz)
  have hext := le_csSup (tails_bdd G x) h
  rw [List.length_cons, hl] at hext
  exact hext

private theorem rank_ne {x y : V} (h : G.Adj x y) : rank G x ≠ rank G y := by
  rcases lt_or_gt_of_ne ((key_inj G).ne h.ne) with e | e
  · exact (extend G h e).ne'
  · exact (extend G h.symm e).ne

theorem product_bound : Fintype.card V ≤ mp G * mp Gᶜ := by
  let f := fun x => (rank G x, rank Gᶜ x)
  have hinj : Function.Injective f := by
    intro x y he
    by_contra h
    by_cases hxy : G.Adj x y
    · exact rank_ne G hxy (congrArg Prod.fst he)
    · exact rank_ne Gᶜ ((G.compl_adj x y).mpr ⟨h, hxy⟩) (congrArg Prod.snd he)
  simpa using Fintype.card_le_of_injective f hinj

theorem lower : 2 * √(Fintype.card V : ℝ) ≤ ((mp G + mp Gᶜ : ℕ) : ℝ) := by
  have h : (Fintype.card V : ℝ) ≤ (mp G : ℝ) * mp Gᶜ := by
    exact_mod_cast product_bound G
  push_cast
  have hs : √(Fintype.card V : ℝ) ≤ ((mp G : ℝ) + mp Gᶜ) / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ((mp G : ℝ) - mp Gᶜ)]
  linarith

end Paths

/-! ## Partition the helpers into cliques

Use the smallest triangular number covering t and delete its excess.
An omitted size is represented by an empty class. -/

private def tri (q : ℕ) := ∑ i : Fin q, (i.val + 1)

private theorem tri_succ (q : ℕ) : tri (q+1) = tri q + (q+1) := by
  unfold tri
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem twice_tri (q : ℕ) : 2 * tri q = q * (q+1) := by
  induction q with
  | zero => simp [tri]
  | succ q ih => rw [tri_succ]; nlinarith

private theorem parts {t : ℕ} (ht : 0 < t) :
    ∃ (q : ℕ) (w : Fin q → ℕ), (∑ i, w i) = t ∧
      (∀ i, w i = 0 ∨ w i = i.val + 1) ∧ q*q < 2*t + q := by
  have hex : ∃ q, t ≤ tri q := ⟨t, by nlinarith [twice_tri t]⟩
  let q := Nat.find hex
  have hu : t ≤ tri q := Nat.find_spec hex
  have hq : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega] at hu
    simp [tri] at hu
    omega
  have hl : tri (q-1) < t :=
    lt_of_not_ge (Nat.find_min hex (show q-1 < q by omega))
  have hs : tri q = tri (q-1) + q := by
    simpa [Nat.sub_add_cancel hq] using tri_succ (q-1)
  let d := tri q - t
  have hd : d < q := by unfold d; omega
  let w := fun i : Fin q => if i.val + 1 = d then 0 else i.val + 1
  refine ⟨q, w, ?_, ?_, by nlinarith [twice_tri q]⟩
  · have lost : (∑ i : Fin q, if i.val + 1 = d then d else 0) = d := by
      by_cases h : d = 0
      · simp [h]
      let j : Fin q := ⟨d-1, by omega⟩
      have e (i : Fin q) : i.val + 1 = d ↔ i = j := by
        rw [Fin.ext_iff]
        simp only [j]
        omega
      simp [e]
    have total : (∑ i, w i) + d = tri q := by
      conv_lhs => rhs; rw [← lost]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        unfold w
        split <;> omega
    unfold d at total
    omega
  · intro i
    unfold w
    split <;> simp

/-! ## The graph and its degrees -/

abbrev Helpers {q : ℕ} (w : Fin q → ℕ) := Σ i : Fin q, Fin (w i)
abbrev Main (a m : ℕ) := (Fin a × Bool) × Fin m
abbrev Vertex (a m : ℕ) {q : ℕ} (w : Fin q → ℕ) := Main a m ⊕ Helpers w

section Graph

variable {a m q : ℕ} {w : Fin q → ℕ}

private def sees (i : Fin a × Bool) (y : Helpers w) : Prop :=
  if i.2 then (Fintype.equivFin (Helpers w) y).val < i.1.val + 1
  else ¬ (Fintype.equivFin (Helpers w) y).val < i.1.val + 1

/-- Adjacency with loops included for degree counts. -/
private def link : Vertex a m w → Vertex a m w → Prop
  | .inl x, .inl y => x.1 = y.1
  | .inl x, .inr y => sees x.1 y
  | .inr y, .inl x => sees x.1 y
  | .inr x, .inr y => x.1 = y.1

def graph (a m : ℕ) {q : ℕ} (w : Fin q → ℕ) : SimpleGraph (Vertex a m w) where
  Adj x y := x ≠ y ∧ link x y
  symm := by
    constructor
    rintro (x | x) (y | y) <;> simp [link, eq_comm]
  loopless := by constructor; simp

private theorem closed_degree (x : Vertex a m w) :
    (graph a m w).degree x + 1 = ∑ y, if link x y then 1 else 0 := by
  have one : 1 = ∑ y, if x = y then (1 : ℕ) else 0 := by simp
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_eq_sum_ones, sum_filter]
  conv_lhs => rhs; rw [one]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · subst y
    have hr : link x x := by cases x <;> simp [link]
    simp [hr]
  · simp [graph, h]

private theorem prefix_count (i : Fin a) (ht : 2*a < Fintype.card (Helpers w)) :
    (∑ y : Helpers w, if sees (i, true) y then 1 else 0) = i.val + 1 := by
  let j : Fin (Fintype.card (Helpers w)) := ⟨i.val + 1, by omega⟩
  let f := fun z => if z < j then (1 : ℕ) else 0
  trans ∑ z, f z
  · exact Fintype.sum_equiv (Fintype.equivFin (Helpers w)) _ f fun y => by
      simp [sees, f, Fin.lt_def, j]
  · have eq : univ.filter (fun z => z < j) = Iio j := by ext; simp
    simp [f, sum_boole, eq, j]

private theorem pair_count (i : Fin a) (y : Helpers w) :
    (if sees (i, true) y then 1 else 0) + (if sees (i, false) y then 1 else 0) = 1 := by
  unfold sees
  split_ifs <;> simp_all

private theorem main_degree (ht : 2*a < Fintype.card (Helpers w)) (x : Main a m) :
    (graph a m w).degree (.inl x) + 1 = m +
      if x.1.2 then x.1.1.val + 1 else Fintype.card (Helpers w) - (x.1.1.val + 1) := by
  rw [closed_degree, Fintype.sum_sum_type]
  have own : (∑ z : Main a m, if link (.inl x : Vertex a m w) (.inl z) then 1 else 0) = m := by
    rw [Fintype.sum_prod_type]
    trans ∑ i : Fin a × Bool, if x.1 = i then m else 0
    · refine sum_congr rfl fun i _ => ?_
      by_cases h : x.1 = i <;> simp [link, h]
    · simp
  rw [own]
  congr 1
  rcases x with ⟨⟨i, b⟩, k⟩
  have hp := prefix_count i ht
  cases b
  · have he := sum_congr (s₁ := univ) rfl (fun y _ => pair_count i (w := w) y)
    rw [sum_add_distrib, hp] at he
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at he
    simp only [link, Bool.false_eq_true, ↓reduceIte]
    exact Nat.eq_sub_of_add_eq' he
  · exact hp

private theorem helper_degree (y : Helpers w) :
    (graph a m w).degree (.inr y) + 1 = a*m + w y.1 := by
  rw [closed_degree, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    change (∑ i : Fin a, ∑ b : Bool, ∑ _ : Fin m, if sees (i, b) y then 1 else 0) = a*m
    simp only [Fintype.sum_bool, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, ← mul_add, pair_count, mul_one]
  · rw [Fintype.sum_sigma]
    trans ∑ i : Fin q, if y.1 = i then w i else 0
    · refine sum_congr rfl fun i _ => ?_
      by_cases h : y.1 = i <;> simp [link, h]
    · simp

private def label : Vertex a m w → (Fin a × Bool) ⊕ Fin q
  | .inl x => .inl x.1
  | .inr y => .inr y.1

private theorem width_eq (hw : ∀ i, w i = 0 ∨ w i = i.val + 1) (y : Helpers w) :
    w y.1 = y.1.val + 1 :=
  (hw y.1).resolve_left (by have := y.2.isLt; omega)

private theorem separate (ht : 2*a < Fintype.card (Helpers w))
    (ha : m + Fintype.card (Helpers w) ≤ a*m) (x : Main a m) (y : Helpers w) :
    (graph a m w).degree (.inl x) < (graph a m w).degree (.inr y) := by
  have hx := main_degree ht x
  have hy := helper_degree (a := a) (m := m) y
  have := y.2.isLt
  split at hx <;> omega

private theorem degree_class (ht : 2*a < Fintype.card (Helpers w))
    (ha : m + Fintype.card (Helpers w) ≤ a*m)
    (hw : ∀ i, w i = 0 ∨ w i = i.val + 1) (x y : Vertex a m w) :
    (graph a m w).degree x = (graph a m w).degree y ↔ label x = label y := by
  rcases x with x | x <;> rcases y with y | y
  · have hx := main_degree ht x
    have hy := main_degree ht y
    rcases x with ⟨⟨i, b⟩, k⟩
    rcases y with ⟨⟨j, c⟩, l⟩
    cases b <;> cases c <;> simp [label, Fin.ext_iff] at ht hx hy ⊢ <;> omega
  · simp [label, (separate ht ha x y).ne]
  · simp [label, (separate ht ha y x).ne']
  · have hx := helper_degree (a := a) (m := m) x
    have hy := helper_degree (a := a) (m := m) y
    rw [width_eq hw x] at hx
    rw [width_eq hw y] at hy
    simp [label, Fin.ext_iff]
    omega

/-! ## Path bounds via a code that cannot repeat -/

private theorem lift_chain {V : Type} {A B R : V → V → Prop} {p : List V}
    (h : ∀ x y, A x y → B x y → R x y)
    (ha : p.IsChain A) (hb : p.IsChain B) : p.IsChain R := by
  rw [List.isChain_iff_getElem] at ha hb ⊢
  exact fun i hi => h _ _ (ha i hi) (hb i hi)

private theorem code_bound {V C : Type} [Fintype V] [Fintype C]
    (G : SimpleGraph V) (code : V → C) (R : V → V → Prop)
    (ht : ∀ x y z, R x y → R y z → R x z)
    (he : ∀ x y, G.Adj x y → G.degree x ≤ G.degree y → R x y)
    (hs : ∀ x y, R x y → x ≠ y → code x ≠ code y) : mp G ≤ Fintype.card C := by
  apply mp_le
  rintro p ⟨hn, hc, ho⟩
  have nd := List.nodup_iff_pairwise_ne.mp hn
  have h : (p.map code).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    rcases ho with h | h
    · let _ : Trans R R R := ⟨fun {x y z} => ht x y z⟩
      have hh := (lift_chain he hc h.isChain).pairwise
      exact (hh.and nd).imp fun t => hs _ _ t.1 t.2
    · let S := fun x y => R y x
      let _ : Trans S S S := ⟨fun {x y z} h₁ h₂ => ht z y x h₂ h₁⟩
      have hh : p.IsChain S := lift_chain (fun x y hxy hle => he y x hxy.symm hle) hc h.isChain
      exact (hh.pairwise.and nd).imp fun t => (hs _ _ t.1 (Ne.symm t.2)).symm
  simpa using h.length_le_card

/-- On an increasing path in G, the only way to change cliques
is to go from a main clique to a helper clique. -/
private def forward : Vertex a m w → Vertex a m w → Prop
  | .inl x, .inl y => x.1 = y.1
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr x, .inr y => x.1 = y.1

private def position (hw : ∀ i, w i = 0 ∨ w i = i.val + 1) :
    Vertex a m w → Fin m ⊕ Fin q
  | .inl x => .inl x.2
  | .inr y => .inr ⟨y.2.val, by
      have hy := y.2.isLt
      have := width_eq hw y
      omega⟩

private theorem mp_graph (ht : 2*a < Fintype.card (Helpers w))
    (ha : m + Fintype.card (Helpers w) ≤ a*m)
    (hw : ∀ i, w i = 0 ∨ w i = i.val + 1) :
    mp (graph a m w) ≤ m + q := by
  suffices mp (graph a m w) ≤ Fintype.card (Fin m ⊕ Fin q) by simpa
  apply code_bound _ (position hw) forward
  · rintro (x | x) (y | y) (z | z) <;> simp [forward] <;> exact Eq.trans
  · rintro (x | x) (y | y) he hd
    · exact he.2
    · trivial
    · exact (not_le_of_gt (separate ht ha y x) hd).elim
    · exact he.2
  · rintro (x | ⟨i,k⟩) (y | ⟨j,l⟩) hr hn eq
    · exact hn (congrArg Sum.inl (Prod.ext hr (Sum.inl.inj eq)))
    · cases eq
    · cases eq
    · change i = j at hr
      subst j
      simp [position, Fin.ext_iff] at eq
      have e : k = l := Fin.ext eq
      exact hn (by rw [e])

private theorem mp_compl (ht : 2*a < Fintype.card (Helpers w))
    (ha : m + Fintype.card (Helpers w) ≤ a*m)
    (hw : ∀ i, w i = 0 ∨ w i = i.val + 1) :
    mp (graph a m w)ᶜ ≤ 2*a + q := by
  let G := graph a m w
  have cls (x y) : Gᶜ.degree x = Gᶜ.degree y ↔ label x = label y := by
    rw [← degree_class ht ha hw, G.degree_compl, G.degree_compl]
    change _ ↔ G.degree x = G.degree y
    have hx := G.degree_lt_card_verts x
    have hy := G.degree_lt_card_verts y
    omega
  suffices mp Gᶜ ≤ Fintype.card ((Fin a × Bool) ⊕ Fin q) by
    simpa [G, mul_comm] using this
  apply code_bound _ label (fun x y => Gᶜ.degree x < Gᶜ.degree y)
  · exact fun _ _ _ => lt_trans
  · intro x y he hd
    apply lt_of_le_of_ne hd
    intro eq
    obtain ⟨hne, hn⟩ := (G.compl_adj x y).mp he
    apply hn
    refine ⟨hne, ?_⟩
    have hl := (cls x y).mp eq
    rcases x with x | x <;> rcases y with y | y <;> simp [label, link] at hl ⊢ <;> exact hl
  · intro x y h _ e
    exact h.ne ((cls x y).mpr e)

end Graph

/-! ## All orders n ≥ 144 -/

/-- A single graph gives both bounds at each n, with the same error q. -/
theorem construction {n : ℕ} (hn : 144 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (q : ℕ),
      Fintype.card V = n ∧ q*q ≤ 9 * n.sqrt ∧
      mp G ≤ n.sqrt + q ∧ mp Gᶜ ≤ n.sqrt + q := by
  let m := n.sqrt
  let a := (m-1)/2
  let t := n - 2*a*m
  have hm : 12 ≤ m := Nat.le_sqrt.mpr hn
  have ha : 5 ≤ a := by unfold a; omega
  have h₁ : 2*a + 1 ≤ m := by unfold a; omega
  have h₂ : m ≤ 2*a + 2 := by unfold a; omega
  have hmin : 2*a*m + m ≤ n := by
    calc
      _ = (2*a+1)*m := by ring
      _ ≤ m*m := Nat.mul_le_mul_right _ h₁
      _ ≤ n := Nat.sqrt_le n
  have hmax : n ≤ 2*a*m + 4*m := by
    have hu : n < (m+1)*(m+1) := Nat.lt_succ_sqrt n
    nlinarith [Nat.mul_le_mul_right m h₂]
  have ht : m ≤ t := by unfold t; omega
  have ht' : t ≤ 4*m := by unfold t; omega
  obtain ⟨q, w, hw, hw', hq⟩ := parts (show 0 < t by omega)
  have hc : Fintype.card (Helpers w) = t := by simp [Helpers, Fintype.card_sigma, hw]
  have small : q ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul_right q (show 12 ≤ q by omega)
    omega
  have ht₀ : 2*a < Fintype.card (Helpers w) := by omega
  have ha₀ : m + Fintype.card (Helpers w) ≤ a*m := by
    have := Nat.mul_le_mul_right m ha
    omega
  refine ⟨Vertex a m w, inferInstance, graph a m w, q, ?_, ?_,
    mp_graph ht₀ ha₀ hw', (mp_compl ht₀ ha₀ hw').trans (Nat.add_le_add_right (by omega) _)⟩
  · rw [Fintype.card_sum, hc]
    simp only [Main, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      show a*2 = 2*a by ring]
    unfold t
    omega
  · change q*q ≤ 9*m
    omega

/-! ## The minimum sum and its limit -/

/-- Minimum of the sum over all graphs of order n. -/
def S (n : ℕ) : ℕ := sInf {z | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
  Fintype.card V = n ∧ mp G + mp Gᶜ = z}

theorem S_lower (n : ℕ) : 2 * √(n : ℝ) ≤ S n := by
  have hn : Set.Nonempty {z | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = n ∧ mp G + mp Gᶜ = z} :=
    ⟨_, Fin n, inferInstance, ⊥, Fintype.card_fin n, rfl⟩
  obtain ⟨V, inst, G, hV, he⟩ := Nat.sInf_mem hn
  unfold S
  rw [← he, ← hV]
  exact lower G

theorem S_upper {n : ℕ} (hn : 144 ≤ n) :
    (S n : ℝ) ≤ 2 * √(n : ℝ) + 6 * √(√(n : ℝ)) := by
  obtain ⟨V, inst, G, q, hv, hq, h, h'⟩ := construction hn
  have hs : S n ≤ mp G + mp Gᶜ :=
    Nat.sInf_le ⟨V, inst, G, hv, rfl⟩
  have hsum : (S n : ℝ) ≤ 2 * ((n.sqrt : ℝ) + q) := by
    exact_mod_cast (show S n ≤ 2 * (n.sqrt + q) by omega)
  have hm : (n.sqrt : ℝ) ≤ √(n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have hq' : (q : ℝ) * q ≤ 9 * (n.sqrt : ℝ) := by exact_mod_cast hq
  have hsqrt : (q : ℝ) ≤ 3 * √(√(n : ℝ)) := by
    have hsq := Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ))
    nlinarith [Real.sqrt_nonneg (√(n : ℝ))]
  linarith

/-- The lower bound of CLZ Proposition 4.1 is asymptotically sharp. -/
theorem sharp_constant :
    Tendsto (fun n : ℕ => (S n : ℝ) / √(n : ℝ)) atTop (𝓝 2) := by
  have hu : Tendsto (fun n : ℕ => 2 + 6 / √(√(n : ℝ))) atTop (𝓝 2) := by
    have hz : Tendsto (fun n : ℕ => √(√(n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (hz.const_div_atTop 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 144] with n hn
    have hn' : 0 < n := by omega
    exact (le_div_iff₀ (by positivity : 0 < √(n : ℝ))).mpr (S_lower n)
  · filter_upwards [eventually_ge_atTop 144] with n hn
    have hn' : 0 < n := by omega
    have hp : 0 < √(√(n : ℝ)) := by positivity
    apply (div_le_iff₀ (by positivity : 0 < √(n : ℝ))).mpr
    apply (S_upper hn).trans
    have he := Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ))
    field_simp
    nlinarith

/-! ## Two-color consequence (Caro–Yuster–Zarb, arXiv:1503.07891)

The two spanning color graphs of a complete graph are exactly a graph
and its complement. Require the property at *every* order ≥ N. -/

def Forces (k N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → k ≤ mp G ∨ k ≤ mp Gᶜ

def M₂ (k : ℕ) : ℕ := sInf {N | Forces k N}

theorem forces_upper (k : ℕ) : Forces k ((k-1)^2 + 1) := by
  intro V inst G hn
  by_contra! h
  have ha := Nat.mul_le_mul (show mp G ≤ k-1 by omega) (show mp Gᶜ ≤ k-1 by omega)
  rw [sq] at hn
  exact (not_lt_of_ge ((product_bound G).trans ha)) hn

theorem ramsey_bounds {k : ℕ} (hk : 64 ≤ k) :
    (k - 3*(k.sqrt+1))^2 + 1 ≤ M₂ k ∧ M₂ k ≤ (k-1)^2 + 1 := by
  refine ⟨?_, Nat.sInf_le (show (k-1)^2 + 1 ∈ {N | Forces k N} from forces_upper k)⟩
  have hforce : Forces k (M₂ k) :=
    Nat.sInf_mem (s := {N | Forces k N}) ⟨_, forces_upper k⟩
  let d := 3 * (k.sqrt+1)
  let m := k - d
  have h8 : 8 ≤ k.sqrt := Nat.le_sqrt.mpr hk
  have hsize := (Nat.mul_le_mul_right k.sqrt h8).trans (Nat.sqrt_le k)
  have hm : 12 ≤ m := by unfold m d; omega
  obtain ⟨V, inst, G, q, hv, hq, h, h'⟩ :=
    construction (n := m*m) (Nat.mul_le_mul hm hm)
  rw [Nat.sqrt_eq] at hq h h'
  have hqd : q < d := by
    by_contra! hge
    have hu := Nat.lt_succ_sqrt k
    have hdd := Nat.mul_le_mul hge hge
    unfold d at hdd
    nlinarith [show m ≤ k by unfold m; omega]
  have hsum : m + q < k := by unfold m; omega
  rw [sq]
  change m*m < M₂ k
  by_contra! hle
  rw [← hv] at hle
  rcases hforce V G hle with hG | hG <;> omega

end DegreeMonotoneNordhausGaddum
