import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# An open-neighbourhood unique-maximum counterexample (Fabrici et al., 9.1(c))

We work with simple graphs and *no* properness condition. The rotation,
not the colouring or a SAT instance, supplies the graph.
-/

namespace UniqueMaximumPlanar

/-- Fin k represents the ordered palette 1,...,k, shifted down by one. -/
def UM {V : Type*} {k : ℕ} (G : SimpleGraph V) (c : V → Fin k) : Prop :=
  ∀ v, ∃ w, G.Adj v w ∧ ∀ u, G.Adj v u → u ≠ w → c u < c w

def HasUM {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop := ∃ c : V → Fin k, UM G c

section Rotation

variable {n : ℕ}

/-- Successor of x in a cyclic list with wrap-around to a.
Only used with a the first entry and x present. -/
def after (a x : ℕ) : List ℕ → ℕ
  | [] => a
  | y :: ys => if y = x then ys.headD a else after a x ys

/-- Follow one side of an edge, turning to the next neighbour. -/
def step (r : ℕ → List ℕ) (d : ℕ × ℕ) : ℕ × ℕ :=
  let l := r d.2
  (d.2, after (l.headD d.1) d.1 l)

def key (n : ℕ) (d : ℕ × ℕ) := n * d.1 + d.2

/-- One representative per face: the least dart in the orbit. -/
def First (n : ℕ) (r : ℕ → List ℕ) (d : ℕ × ℕ) : Prop :=
  ∀ i : ℕ, key n d ≤ key n ((step r)^[i] d)

open Classical in
noncomputable def faces (n : ℕ) (r : ℕ → List ℕ) : ℕ :=
  ((List.range n).map fun v => (r v).countP fun w => decide (First n r (v,w))).sum

def darts (n : ℕ) (r : ℕ → List ℕ) : ℕ :=
  ((List.range n).map fun v => (r v).length).sum

/-- Combinatorial sphere embedding for a connected nontrivial simple graph:
a cyclic order at each vertex, with Euler characteristic two.
The dart order used for counting is lexicographic (base n). -/
def Spherical (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∃ r : ℕ → List ℕ,
    (∀ v : Fin n, (r v).Nodup ∧ (∀ w ∈ r v, w < n) ∧ ∀ w : Fin n, G.Adj v w ↔ w.val ∈ r v) ∧
    2 * (n + faces n r) = darts n r + 4

/-- Planarity, allowing disconnected graphs: components may be joined
by extra edges to give a connected spherical map. -/
def Planar (G : SimpleGraph (Fin n)) : Prop :=
  n ≤ 1 ∨ ∃ H, G ≤ H ∧ Spherical H

variable {α : Type} (f : α → α) (a : α)

/-- Check for a return to a in the next b steps. -/
def closes [DecidableEq α] : ℕ → α → Bool
  | 0, _ => false
  | b+1, x => decide (f x = a) || closes b (f x)

def small (g : α → ℕ) : ℕ → α → Bool
  | 0, _ => true
  | b+1, x => decide (g a ≤ g (f x)) && small g b (f x)

theorem closed [DecidableEq α] {b : ℕ} {x : α} (h : closes f a b x = true) :
    ∃ k, 0 < k ∧ k ≤ b ∧ f^[k] x = a := by
  induction b generalizing x with
  | zero => simp [closes] at h
  | succ b ih =>
    simp only [closes, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with e|e
    · exact ⟨1, by omega, by omega, e⟩
    obtain ⟨k, hk, hl, he⟩ := ih e
    exact ⟨k+1, by omega, by omega, he⟩

theorem small_spec (g : α → ℕ) (b : ℕ) (x : α) :
    small f a g b x = true ↔ ∀ i, 0 < i → i ≤ b → g a ≤ g (f^[i] x) := by
  induction b generalizing x with
  | zero => simp [small]; intros; omega
  | succ b ih =>
    rw [small, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h, h'⟩ (_|i) hi hb
      · omega
      rw [Function.iterate_succ_apply]
      by_cases e : i = 0
      · simpa [e] using h
      exact h' i (by omega) (by omega)
    · intro h
      exact ⟨h 1 (by omega) (by omega), fun i _ hi => h (i+1) (by omega) (by omega)⟩

theorem least_iff [DecidableEq α] (g : α → ℕ) {b : ℕ} (h : closes f a b a = true) :
    small f a g b a = true ↔ ∀ i, g a ≤ g (f^[i] a) := by
  rw [small_spec]
  refine ⟨fun hm i => ?_, fun hm i _ _ => hm i⟩
  obtain ⟨k, hk, hl, he⟩ := closed f a h
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i ≤ b
    · by_cases hi' : i = 0
      · simp [hi']
      exact hm i (by omega) hi
    have e : f^[i] a = f^[i-k] a := by
      conv => lhs; rw [show i = i-k+k by omega, Function.iterate_add_apply, he]
    rw [e]
    exact ih _ (by omega)

def count (n : ℕ) (r : ℕ → List ℕ) (b : ℕ) : ℕ :=
  ((List.range n).map fun v => (r v).countP fun w => small (step r) (v,w) (key n) b (v,w)).sum

theorem count_eq (n : ℕ) (r : ℕ → List ℕ) (b : ℕ)
    (h : ∀ v < n, ∀ w ∈ r v, closes (step r) (v,w) b (v,w) = true) :
    count n r b = faces n r := by
  classical
  unfold faces count
  congr 1
  apply List.map_congr_left
  intro v hv
  apply List.countP_congr
  intro w hw
  rw [decide_eq_true_eq]
  exact least_iff _ _ _ (h v (List.mem_range.mp hv) w hw)

end Rotation

abbrev V := Fin 394

/-- Indices from verify.py: roots 0..7, tests 8..25; then sixteen
copies of the same 23-vertex branch. -/
def graft (i : ℕ) (l : List ℕ) : List ℕ :=
  [14,18,11,4,19,10,3,17,7,0,15,9,2,16,21,13,6,22,12,5,20,8,1].map
    (fun j : ℕ => 26 + 23*i + j) ++ l

def localRow : ℕ → List ℕ
  | 0 => [7, 17, 3, 4, 18, 14, 1, 2, 15]
  | 1 => [8, 20, 5, 6, 21, 16, 2, 0, 14]
  | 2 => [9, 15, 0, 1, 16]
  | 3 => [10, 19, 4, 0, 17]
  | 4 => [11, 18, 0, 3, 19]
  | 5 => [12, 22, 6, 1, 20]
  | 6 => [13, 21, 1, 5, 22]
  | 7 => [0]
  | 8 => [1]
  | 9 => [2]
  | 10 => [3]
  | 11 => [4]
  | 12 => [5]
  | 13 => [6]
  | 14 => [1, 0]
  | 15 => [0, 2]
  | 16 => [2, 1]
  | 17 => [3, 0]
  | 18 => [0, 4]
  | 19 => [4, 3]
  | 20 => [5, 1]
  | 21 => [1, 6]
  | 22 => [6, 5]
  | _ => []

/-- The cyclic orders from data/rotation.json. -/
def row (v : ℕ) : List ℕ :=
  match v with
  | 0 => [1, 10, 3, 9] ++ graft 1 ([2, 8] ++ graft 0 ([]))
  | 1 => [0, 8] ++ graft 3 ([11, 2, 13, 4, 12, 3] ++ graft 2 ([]))
  | 2 => [0, 9, 14, 3, 16, 5, 15, 4] ++ graft 5 ([1] ++ graft 4 ([11]))
  | 3 => [0] ++ graft 6 ([10, 1] ++ graft 7 ([12, 17, 4, 19, 6, 18, 5, 2, 14]))
  | 4 => [1] ++ graft 8 ([13, 2] ++ graft 9 ([15, 20, 5, 22, 7, 21, 6, 3, 17]))
  | 5 => [2] ++ graft 11 ([16] ++ graft 10 ([3, 18, 23, 6, 24, 7, 4, 20]))
  | 6 => [3] ++ graft 13 ([19] ++ graft 12 ([4, 21, 25, 7, 5, 23]))
  | 7 => [4] ++ graft 15 ([22] ++ graft 14 ([5, 24, 6, 25]))
  | 8 => [0, 1]
  | 9 => [0, 2]
  | 10 => [0, 3]
  | 11 => [1, 2]
  | 12 => [1, 3]
  | 13 => [1, 4]
  | 14 => [2, 3]
  | 15 => [2, 4]
  | 16 => [2, 5]
  | 17 => [3, 4]
  | 18 => [3, 5]
  | 19 => [3, 6]
  | 20 => [4, 5]
  | 21 => [4, 6]
  | 22 => [4, 7]
  | 23 => [5, 6]
  | 24 => [5, 7]
  | 25 => [6, 7]
  | x =>
    let t := (x-26) / 23
    (t/2) :: (localRow ((x-26)%23)).map
      (fun j => 26 + 23*t + j)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096


theorem rows_ok : ∀ v ∈ List.range 394, (row v).Nodup ∧ v ∉ row v ∧
    (∀ w ∈ row v, w < 394 ∧ v ∈ row w) ∧ (v = 0 ∨ ∃ w ∈ row v, w < v) := by
  decide +kernel

theorem dart_total : darts 394 row = 1932 := by decide +kernel
theorem short_faces : ∀ v ∈ List.range 394, ∀ w ∈ row v,
    closes (step row) (v,w) 8 (v,w) = true := by
  decide +kernel
theorem face_total : faces 394 row = 574 := by
  rw [← count_eq _ _ 8 (fun v hv => short_faces v (List.mem_range.mpr hv))]
  decide +kernel

theorem valid (v : V) : (row v).Nodup ∧ v.val ∉ row v ∧
    (∀ w ∈ row v, w < 394 ∧ v.val ∈ row w) ∧ (v.val = 0 ∨ ∃ w ∈ row v, w < v.val) :=
  rows_ok _ (List.mem_range.mpr v.isLt)

def graph : SimpleGraph V where
  Adj v w := w.val ∈ row v
  symm := ⟨fun v w h => ((valid v).2.2.1 w.val h).2⟩
  loopless := ⟨fun v => (valid v).2.1⟩

theorem connected : graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, fun v => ?_⟩
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases (valid v).2.2.2 with h | ⟨w, hw, hlt⟩
    · rw [show v = 0 from Fin.ext h]
    let u : V := ⟨w, lt_trans hlt v.isLt⟩
    have hu : graph.Adj v u := hw
    exact (ih u hlt).trans hu.symm.reachable

theorem sphere : Spherical graph := by
  refine ⟨connected, row, fun v => ⟨(valid v).1, fun w hw =>
    ((valid v).2.2.1 w hw).1, fun w => Iff.rfl⟩, ?_⟩
  rw [dart_total, face_total]

theorem planar : Planar graph := Or.inr ⟨graph, le_rfl, sphere⟩

/-- Palette shifted by one: top colour on the four matching tests. -/
def six (v : ℕ) : ℕ :=
  if v < 8 then 1 + v % 4 else if v ∈ [8,14,20,25] then 5 else 0

def colours (v : V) : Fin 6 :=
  ⟨six v, by unfold six; split_ifs <;> omega⟩

theorem six_ok : ∀ v ∈ List.range 394,
    ∃ w ∈ row v, ∀ u ∈ row v, u ≠ w → six u < six w := by decide +kernel

theorem has_six : HasUM graph 6 := by
  refine ⟨colours, fun v => ?_⟩
  obtain ⟨w, hw, hm⟩ := six_ok v (List.mem_range.mpr v.isLt)
  exact ⟨⟨w, ((valid v).2.2.1 w hw).1⟩, hw, fun u hu he =>
    hm u hu (fun e => he (Fin.ext e))⟩

/-- A tie between distinct neighbours requires a strictly higher neighbour. -/
def Safe (c : ℕ → ℕ) (l : List ℕ) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∃ z ∈ l, c x < c z

lemma pair_ne {c : ℕ → ℕ} {x y : ℕ} (h : Safe c [x,y]) (hne : x ≠ y) : c x ≠ c y := by
  intro e
  obtain ⟨z, hz, ht⟩ := h x (by simp) y (by simp) hne e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl <;> omega

lemma to_safe (f : V → Fin 5) (hf : UM graph f) :
    ∃ c : ℕ → ℕ, (∀ x, c x ≤ 4) ∧ ∀ v < 394, Safe c (row v) := by
  let c := fun x : ℕ => (f ⟨x % 394, by omega⟩).val
  have eq (x : V) : c x.val = (f x).val := by
    simp [c, Nat.mod_eq_of_lt x.isLt]
  refine ⟨c, fun x => Nat.le_of_lt_succ (f _).isLt, ?_⟩
  intro v hv x hx y hy hne he
  let a : V := ⟨v,hv⟩
  let b : V := ⟨x, ((valid a).2.2.1 x hx).1⟩
  let d : V := ⟨y, ((valid a).2.2.1 y hy).1⟩
  obtain ⟨w, hw, hmax⟩ := hf a
  refine ⟨w.val, hw, ?_⟩
  rw [eq w]
  by_cases e : b = w
  · have hn : d ≠ w := fun hd => hne (congrArg Fin.val (e.trans hd.symm))
    rw [he, show c y = _ from eq d]
    exact hmax d hy hn
  · rw [show c x = _ from eq b]
    exact hmax b hx e

/-- In a triangle of three different colours from 1,2,3 (shifted
palette), either the base vertex or one of its two neighbours is 3. -/
lemma triangle {x y z : ℕ} (hx : 1 ≤ x ∧ x ≤ 3) (hy : 1 ≤ y ∧ y ≤ 3)
    (hz : 1 ≤ z ∧ z ≤ 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hn : x ≠ 3) :
    y = 3 ∨ z = 3 := by omega

lemma double {c : ℕ → ℕ} {l : List ℕ} {a b d e : ℕ}
    (hs : Safe c l) (hb : ∀ j ∈ l, c j ≤ 3)
    (hm : a ∈ l ∧ b ∈ l ∧ d ∈ l ∧ e ∈ l)
    (hd : a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e)
    (h₁ : c a = 3 ∨ c b = 3) (h₂ : c d = 3 ∨ c e = 3) : False := by
  have aux (x) (hx : x ∈ l) (y) (hy : y ∈ l) (hn : x ≠ y)
      (ex : c x = 3) (ey : c y = 3) : False := by
    obtain ⟨z, hz, ht⟩ := hs _ hx _ hy hn (ex.trans ey.symm)
    have := hb z hz
    omega
  obtain ⟨ha,hb',hd',he⟩ := hm
  obtain ⟨had,hae,hbd,hbe⟩ := hd
  rcases h₁ with ha'|hb'' <;> rcases h₂ with hd''|he'
  · exact aux _ ha _ hd' had ha' hd''
  · exact aux _ ha _ he hae ha' he'
  · exact aux _ hb' _ hd' hbd hb'' hd''
  · exact aux _ hb' _ he hbe hb'' he'

lemma branch_impossible (c : ℕ → ℕ) (hb : ∀ i < 23, c i ≤ 3)
    (hp : ∀ i < 7, 1 ≤ c i) (hs : ∀ i < 23, Safe c (localRow i)) : False := by
  have site (i) (hi : i < 7) := And.intro (hp i hi) (hb i (by omega))
  have ab : c 0 ≠ c 1 := (pair_ne (x := 1) (y := 0) (hs 14 (by decide)) (by decide)).symm
  have ac : c 0 ≠ c 2 := pair_ne (x := 0) (y := 2) (hs 15 (by decide)) (by decide)
  have bc : c 1 ≠ c 2 := (pair_ne (x := 2) (y := 1) (hs 16 (by decide)) (by decide)).symm
  by_cases h : c 0 = 3
  · have hn : c 1 ≠ 3 := fun e => ab (h.trans e.symm)
    have bf : c 1 ≠ c 5 := (pair_ne (x := 5) (y := 1) (hs 20 (by decide)) (by decide)).symm
    have bh : c 1 ≠ c 6 := pair_ne (x := 1) (y := 6) (hs 21 (by decide)) (by decide)
    have fh : c 5 ≠ c 6 := (pair_ne (x := 6) (y := 5) (hs 22 (by decide)) (by decide)).symm
    exact double (hs 1 (by decide)) (fun j hj => hb j
      ((by decide : ∀ j ∈ localRow 1, j < 23) j hj)) (by decide) (by decide)
      (a := 0) (b := 2) (Or.inl h)
      (triangle (site 1 (by decide)) (site 5 (by decide)) (site 6 (by decide)) bf bh fh hn)
  · have ad : c 0 ≠ c 3 := (pair_ne (x := 3) (y := 0) (hs 17 (by decide)) (by decide)).symm
    have ae : c 0 ≠ c 4 := pair_ne (x := 0) (y := 4) (hs 18 (by decide)) (by decide)
    have de : c 3 ≠ c 4 := (pair_ne (x := 4) (y := 3) (hs 19 (by decide)) (by decide)).symm
    exact double (hs 0 (by decide)) (fun j hj => hb j
      ((by decide : ∀ j ∈ localRow 0, j < 23) j hj)) (by decide) (by decide)
      (triangle (site 0 (by decide)) (site 1 (by decide)) (site 2 (by decide)) ab ac bc h)
      (triangle (site 0 (by decide)) (site 3 (by decide)) (site 4 (by decide)) ad ae de h)

def atBranch (b i j : ℕ) := 26 + 23 * (2*b+i) + j

lemma branch_rows : ∀ b ∈ List.range 8, ∀ i ∈ List.range 2, ∀ j ∈ List.range 23,
    row (atBranch b i j) = b :: (localRow j).map (atBranch b i) ∧
    atBranch b i j ∈ row b ∧ ∀ x ∈ localRow j, x < 23 := by decide +kernel

/-- If the root is bottom, some neighbour in this branch is top.
Delete the bottom root from each local row: ties still require
a higher neighbour, and the guards forbid bottom at the sites. -/
lemma branch_top (c : ℕ → ℕ) (hb : ∀ x, c x ≤ 4) (hs : ∀ x < 394, Safe c (row x))
    {b i : ℕ} (h : b < 8) (hi : i < 2) (e : c b = 0) :
    ∃ j < 23, c (atBranch b i j) = 4 := by
  by_contra hn
  let f := atBranch b i
  have br (j) (hj : j < 23) : Safe c (b :: (localRow j).map f) := by
    have he := (branch_rows b (List.mem_range.mpr h) i (List.mem_range.mpr hi) j
      (List.mem_range.mpr hj)).1
    rw [show b :: (localRow j).map f = _ from he.symm]
    exact hs _ (by unfold atBranch; omega)
  apply branch_impossible (c ∘ f)
  · intro j hj
    have : c (f j) ≠ 4 := fun he => hn ⟨j,hj,he⟩
    have := hb (f j)
    simp only [Function.comp_apply]
    omega
  · intro j hj
    have hguard : ∀ k ∈ List.range 7, localRow (k+7) = [k] := by decide
    have ha := br (j+7) (by omega)
    rw [hguard j (List.mem_range.mpr hj), List.map_singleton] at ha
    have := pair_ne ha (by unfold f atBranch; omega)
    simp only [Function.comp_apply]
    omega
  · intro j hj x hx y hy hne hxy
    have mem (k) (hk : k ∈ localRow j) : f k ∈ b :: (localRow j).map f :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem hk)
    obtain ⟨z, hz, hgt⟩ := br j hj (f x) (mem x hx) (f y) (mem y hy)
      (by unfold f atBranch; omega) hxy
    rcases List.mem_cons.mp hz with rfl|hz'
    · omega
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz'
    exact ⟨w, hw, hgt⟩

lemma root_pos (c : ℕ → ℕ) (hb : ∀ x, c x ≤ 4) (hs : ∀ x < 394, Safe c (row x))
    (b : ℕ) (h : b < 8) : 1 ≤ c b := by
  by_contra! h₀
  obtain ⟨j,hj,ej⟩ := branch_top c hb hs h (show 0 < 2 by decide) (by omega)
  obtain ⟨k,hk,ek⟩ := branch_top c hb hs h (show 1 < 2 by decide) (by omega)
  have mem (i) (hi : i < 2) (l) (hl : l < 23) :=
    (branch_rows b (List.mem_range.mpr h) i (List.mem_range.mpr hi) l (List.mem_range.mpr hl)).2.1
  obtain ⟨z,_,hz⟩ := hs b (by omega) _ (mem 0 (by decide) j hj) _ (mem 1 (by decide) k hk)
    (by unfold atBranch; omega) (ej.trans ek.symm)
  have := hb z
  omega

lemma test_rows : ∀ i ∈ List.range 8, ∀ j ∈ List.range 8,
    i < j → j ≤ i+3 → ∃ t ∈ List.range 26, row t = [i,j] := by decide +kernel

lemma common_rows : ∀ i ∈ List.range 8, ∀ j ∈ List.range 8,
    i < j → j ≤ i+4 → ∃ t ∈ List.range 8, i ∈ row t ∧ j ∈ row t := by decide +kernel

lemma four {x y z w : ℕ} (hx : 1 ≤ x ∧ x ≤ 4) (hy : 1 ≤ y ∧ y ≤ 4)
    (hz : 1 ≤ z ∧ z ≤ 4) (hw : 1 ≤ w ∧ w ≤ 4) (hxy : x ≠ y) (hxz : x ≠ z)
    (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    x = 4 ∨ y = 4 ∨ z = 4 ∨ w = 4 := by omega

lemma window (c : ℕ → ℕ) (hb : ∀ x, c x ≤ 4) (hs : ∀ x < 394, Safe c (row x))
    (i : ℕ) (h : i ≤ 4) : ∃ j, i ≤ j ∧ j ≤ i+3 ∧ c j = 4 := by
  have ne (a b) (ha : a < b) (hb : b < 8) (hab : b ≤ a+3) : c a ≠ c b := by
    obtain ⟨t, ht, he⟩ := test_rows a (List.mem_range.mpr (by omega)) b
      (List.mem_range.mpr hb) ha hab
    have := List.mem_range.mp ht
    have ht' := hs t (by omega)
    rw [he] at ht'
    exact pair_ne ht' ha.ne
  have r (a) (ha : a < 8) := And.intro (root_pos c hb hs a ha) (hb a)
  rcases four (r i (by omega)) (r (i+1) (by omega)) (r (i+2) (by omega)) (r (i+3) (by omega))
      (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
      (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
      (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
      with e | e | e | e
  · exact ⟨i, by omega, by omega, e⟩
  · exact ⟨i+1, by omega, by omega, e⟩
  · exact ⟨i+2, by omega, by omega, e⟩
  · exact ⟨i+3, by omega, by omega, e⟩

/-- Look first in 0..3, then at the four roots immediately following
the first occurrence found. The two top colours have a common neighbour. -/
theorem not_five : ¬ HasUM graph 5 := by
  rintro ⟨f, hf⟩
  obtain ⟨c, hb, hs⟩ := to_safe f hf
  obtain ⟨i, _, hi, ei⟩ := window c hb hs 0 (by decide)
  obtain ⟨j, hj, hj', ej⟩ := window c hb hs (i+1) (by omega)
  obtain ⟨t, ht, hi', hj''⟩ := common_rows i (List.mem_range.mpr (by omega)) j
    (List.mem_range.mpr (by omega)) (by omega) (by omega)
  have := List.mem_range.mp ht
  obtain ⟨z, _, hz⟩ := hs t (by omega) i hi' j hj'' (by omega) (ei.trans ej.symm)
  have := hb z
  omega

theorem exact_six : IsLeast {k | HasUM graph k} 6 := by
  refine ⟨has_six, ?_⟩
  rintro k ⟨c,hc⟩
  by_contra! h
  apply not_five
  refine ⟨fun v => ⟨(c v).val, by omega⟩, fun v => ?_⟩
  obtain ⟨w, hw, hm⟩ := hc v
  exact ⟨w,hw,hm⟩

/-- Counterexample to the class maximum in Conjecture 9.1(c).
The non-isolation clause is explicit, as in SOURCE.tex. -/
theorem counterexample : ∃ G : SimpleGraph (Fin 394), G.Connected ∧ Planar G ∧
    (∀ v, ∃ w, G.Adj v w) ∧ IsLeast {k | HasUM G k} 6 ∧ ¬ HasUM G 5 := by
  refine ⟨graph, connected, planar, fun v => ?_, exact_six, not_five⟩
  obtain ⟨c, hc⟩ := has_six
  obtain ⟨w, hw, _⟩ := hc v
  exact ⟨w, hw⟩

end UniqueMaximumPlanar
