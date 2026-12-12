import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
Mojallal, Question 6.3. We use the all-forts formulations of §2:
zero forcing sets are transversals, and fractional zero forcing sets are
nonnegative real covers. All subsets are represented by Boolean predicates.
-/

namespace FractionalZeroForcingGaps

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

inductive N where
  | a | x1 | x2 | x3 | x4 | x5 | c | b | y5 | y4 | y3 | y2 | y1 | p | q
  deriving DecidableEq

open N

instance : Fintype N where
  elems := {a,x1,x2,x3,x4,x5,c,b,y5,y4,y3,y2,y1,p,q}
  complete v := by cases v <;> decide

def inside : N → List N
  | a => [x1, c, b, p]
  | x1 => [a, x2]
  | x2 => [x1, x3]
  | x3 => [x2, x4]
  | x4 => [x3, x5]
  | x5 => [x4, c]
  | c => [a, x5, b, y5]
  | b => [a, c, y1, q]
  | y5 => [c, y4]
  | y4 => [y5, y3]
  | y3 => [y4, y2]
  | y2 => [y3, y1]
  | y1 => [b, y2]
  | p => [a]
  | q => [b]

def S : List N := [x1, x2, x4, y4, y2, y1, p, q]
def C : List N := [x3, b, y4]

def tags (z g : Bool) (v : N) : List Bool :=
  (if v ∈ S then [z] else []) ++ (if v ∈ C then [g] else [])

def Here (f : N → Bool) (z g : Bool) : Prop :=
  ∀ v, f v = true ∨ ((inside v).map f ++ tags z g v).count true ≠ 1

private theorem nodes (P : N → Prop) : (∀ v, P v) ↔
    P a ∧ P x1 ∧ P x2 ∧ P x3 ∧ P x4 ∧ P x5 ∧ P c ∧ P b ∧ P y5 ∧ P y4 ∧ P y3 ∧ P y2 ∧ P y1 ∧ P p ∧ P q := by
  constructor
  · intro h; exact ⟨h a, h x1, h x2, h x3, h x4, h x5, h c, h b, h y5, h y4, h y3, h y2, h y1, h p, h q⟩
  · rintro ⟨ha, hx1, hx2, hx3, hx4, hx5, hc, hb, hy5, hy4, hy3, hy2, hy1, hp, hq⟩ v; cases v <;> assumption

private theorem step (b : Bool) (l : List Bool) :
    ((b :: l).count true ≠ 1) ↔
      (b = true → true ∈ l) ∧ (b = false → l.count true ≠ 1) := by
  cases b <;> simp [List.count_eq_zero]

theorem localStart (f : N → Bool) (h : Here f false false)
    (hp : f p = false) (hx : f x1 = false) : ∀ v, f v = false := by
  simp [Here, nodes, tags, inside, S, C, step] at h ⊢
  grind

theorem localPair (f r : N → Bool) (hf : Here f false false)
    (hr : Here r false false)
    (hd : ∀ v, f v = true → r v = false)
    (hn : ¬ ∀ v, f v = false) : ∀ v, r v = false := by
  by_contra hm
  have H (w : N → Bool) (hw : Here w false false) (nn : ¬ ∀ v, w v = false) :
      w p = true ∨ w x1 = true := by
    by_contra! h
    exact nn (localStart w hw (by simpa using h.1) (by simpa using h.2))
  have g := H f hf hn
  have t := H r hr hm
  clear H hn hm
  simp [Here, nodes, tags, inside, S, C, step] at hf hr hd
  rcases g with g|g <;> rcases t with t|t <;> grind (splits := 25)

theorem barrier (f r : N → Bool) (hf : Here f false false)
    (hr : Here r true false)
    (hd : ∀ v, f v = true → r v = false)
    (hc : (C.map f).count true ≠ 1) : ∀ v, f v = false := by
  by_contra hn
  simp [Here, nodes, tags, inside, S, C, step] at hf hr hd hn hc
  have ha : f a = false := by grind
  have hb : f b = false := by grind
  have hx : f x1 = true := by grind
  have hy : f y1 = true := by grind
  have ex : f x3 = true → f y4 = false := by grind
  have ey : f y3 = true → f x4 = false := by grind
  have nx : f x4 = false → f x3 = true := by grind
  have ny : f y4 = false → f y3 = true := by grind
  clear hf hr hd hn
  cases ht : f x3 <;> grind

abbrev Site := Bool × Bool
abbrev Block := Site × Bool

def opp (i : Site) : Site := (i.1, !i.2)

inductive V where
  | hub
  | tip (t : Bool)
  | gate (i : Site)
  | leaf (i : Site)
  | tile (d : Block) (n : N)
  deriving DecidableEq, Fintype

open V

def blocks : List Block :=
  [((false, false), false),
   ((false, false), true),
   ((false, true), false),
   ((false, true), true),
   ((true, false), false),
   ((true, false), true),
   ((true, true), false),
   ((true, true), true)]

def nbr : V → List V
  | hub => tip false :: tip true :: blocks.flatMap fun d => C.map (tile d)
  | tip _ => [hub]
  | gate i => leaf i :: gate (opp i) ::
      (S.map (tile (i,false)) ++ S.map (tile (i,true)))
  | leaf i => [gate i]
  | tile d v => (inside v).map (tile d) ++
      ((if v ∈ S then [gate d.1] else []) ++ (if v ∈ C then [hub] else []))

def Simple : Prop := (∀ v, v ∉ nbr v ∧ (nbr v).Nodup) ∧
  ∀ v w, w ∈ nbr v ↔ v ∈ nbr w

theorem simple : Simple := by
  unfold Simple
  decide +kernel

def Fort (F : V → Bool) : Prop :=
  (∃ v, F v = true) ∧ ∀ v, F v = true ∨ ((nbr v).map F).count true ≠ 1

def trace (F : V → Bool) (d : Block) : N → Bool := fun u => F (tile d u)

theorem here {F : V → Bool} (h : Fort F) (d : Block) :
    Here (trace F d) (F (gate d.1)) (F hub) := by
  unfold trace
  intro u
  by_cases hs : u ∈ S <;> by_cases hc : u ∈ C <;>
    simpa [nbr, trace, tags, Function.comp_def, hs, hc] using h.2 (tile d u)

inductive Label where
  | localF (d : Block) (j : Fin 4)
  | field (i : Site)
  | guardF (k : Bool)
  deriving DecidableEq, Fintype

open Label

def mark (j : Fin 4) : List N :=
  match j.val with
  | 0 => [a, x2, x4, x5, p, q]
  | 1 => [b, y5, y4, y2, p, q]
  | 2 => [x1, x3, x5, c, y4, y2, y1]
  | _ => [x1, x2, x4, c, y5, y3, y1]

def pack : Label → V → Bool
  | localF d j, tile e v => decide (d = e ∧ v ∈ mark j)
  | field i, tile d v => decide (i = d.1 ∧ v ∈ [a, x3, b, y3])
  | field i, gate j => decide (i = j)
  | field i, leaf j => decide (i.1 = j.1)
  | guardF _, tip _ => true
  | _, _ => false

theorem packed : ∀ k, Fort (pack k) := by
  unfold Fort
  decide +kernel

theorem capacity : ∀ v, (Finset.univ.filter fun k => pack k v = true).card ≤ 2 := by
  decide +kernel

theorem labels : Fintype.card Label = 38 := by decide +kernel

/-- Hub arithmetic for a set confined to one block and possibly the tips. -/
theorem hubCount (F : V → Bool) (d : Block)
    (hz : ∀ e, e ≠ d → ∀ v, trace F e v = false) :
    ((nbr hub).map F).count true =
      (F (tip false)).toNat + (F (tip true)).toNat + (C.map (trace F d)).count true := by
  have hh : ∀ e v, F (tile e v) = if e = d then trace F d v else false := by
    intro e v
    split
    · subst e; rfl
    · exact hz _ ‹_› v
  rcases d with ⟨⟨i,j⟩,k⟩
  cases i <;> cases j <;> cases k <;>
    simp [nbr, blocks, C, hh, List.count_cons, Bool.toNat] <;> omega

theorem leafRule {F : V → Bool} (h : Fort F) (i : Site)
    (hz : F (gate i) = false) (hb : ∀ j v, trace F (i,j) v = false) :
    F (leaf i) = F (gate (opp i)) := by
  have e : ∀ j v, F (tile (i,j) v) = false := hb
  have z := h.2 (gate i)
  cases u : F (leaf i) <;> cases t : F (gate (opp i)) <;>
    simp [nbr, S, e, hz, u, t] at z ⊢

theorem gateLeaf {F : V → Bool} (h : Fort F) (i : Site)
    (hl : F (leaf i) = false) : F (gate i) = false := by
  have x := h.2 (leaf i)
  cases t : F (gate i) <;> simp [nbr, hl, t] at *

def start : V → Bool
  | tip t => !t
  | leaf i => !i.2
  | tile _ v => decide (v = p ∨ v = x1)
  | _ => false

def Hits (B : V → Bool) : Prop :=
  ∀ F, Fort F → ∃ v, B v = true ∧ F v = true

theorem forcing : Hits start := by
  intro F h
  by_contra! hzero
  have h0 : ∀ v, start v = true → F v = false := by simpa using hzero
  have tips : F (tip false) = false := h0 _ rfl
  have hg : F hub = false := by
    have e := h.2 (tip false)
    cases t : F hub <;> simp [nbr, tips, t] at e ⊢
  have left : ∀ i, F (leaf (i,false)) = false := fun i => h0 _ rfl
  have gz : ∀ i, F (gate (i,false)) = false :=
    fun i => gateLeaf h _ (left i)
  have emptyBlock : ∀ d : Block, F (gate d.1) = false → ∀ u, trace F d u = false := by
    intro d hz
    have e := here h d
    rw [hz, hg] at e
    exact localStart _ e (h0 (tile d p) rfl) (h0 (tile d x1) rfl)
  have guards : ∀ i, F (gate i) = false := by
    rintro ⟨i,_|_⟩
    · exact gz i
    · exact (leafRule h (i,false) (gz i)
        (fun j => emptyBlock ((i,false),j) (gz i))).symm.trans (left i)
  have empty : ∀ d u, trace F d u = false :=
    fun d => emptyBlock d (guards _)
  have tips' : F (tip true) = false := by
    have x := h.2 hub
    rw [hubCount F ((false,false),false) (fun d _ => empty d)] at x
    cases t : F (tip true) <;> simp [hg, tips, t, C, empty] at x ⊢
  obtain ⟨v,hv⟩ := h.1
  revert hv
  suffices F v = false by simp [this]
  cases v with
  | hub => exact hg
  | tip t => cases t; exact tips; exact tips'
  | leaf i => exact (leafRule h i (guards i) (fun j => empty _)).trans (guards _)
  | gate i => exact guards i
  | tile d u => exact empty d u

/-- The accounting below applies to arbitrary disjoint forts, not just
the displayed half-packing. Each gate receives two blocks of credit. -/
def Plain (F : V → Bool) : Prop :=
  F hub = false ∧ ∀ i, F (gate i) = false

def Uses (F : V → Bool) (d : Block) : Prop :=
  Plain F ∧ ¬ ∀ u, trace F d u = false

def Cross (F : V → Bool) (i : Site) : Prop :=
  F hub = false ∧ F (gate i) = true

def Apart (F R : V → Bool) : Prop :=
  ∀ v, F v = true → R v = false

theorem plainHere {F : V → Bool} (h : Fort F) (hp : Plain F) (d : Block) :
    Here (trace F d) false false := by
  have y := here h d
  rwa [hp.1, hp.2] at y

theorem exclusive {F R : V → Bool} (h : Fort F) (k : Fort R)
    (a' : Apart F R) (d : Block) (u : Uses F d) (v : Uses R d) : False :=
  v.2 (localPair _ _ (plainHere h u.1 d) (plainHere k v.1 d)
    (fun n => a' (tile d n)) u.2)

theorem noSolo {F R : V → Bool} (h : Fort F) (k : Fort R)
    (a' : Apart F R) (d : Block) (u : Uses F d)
    (hx : Cross R d.1) (ht : ∀ t, F (tip t) = false)
    (hz : ∀ e, e ≠ d → ∀ v, trace F e v = false) : False := by
  have hc := (h.2 hub).resolve_left (by simp [u.1.1])
  rw [hubCount F d hz] at hc
  simp only [ht, Bool.toNat_false, zero_add] at hc
  have hr := here k d
  rw [hx.1, hx.2] at hr
  exact u.2 (barrier _ _ (plainHere h u.1 d) hr
    (fun n => a' (tile d n)) hc)

noncomputable section
open Classical Finset

def coin (P : Prop) : ℕ := if P then 1 else 0
theorem paid {P : Prop} (h : P) : coin P = 1 := ite_eq_left h

theorem oneCoin {I : Type} [Fintype I] (P : I → Prop)
    (h : ∀ i j, P i → P j → i = j) :
    ∑ i, coin (P i) ≤ 1 := by
  by_cases a' : ∃ i, P i
  · obtain ⟨i,hi⟩ := a'
    rw [sum_eq_single i, paid hi]
    · intro j _ hj
      exact ite_eq_right (fun x => hj (h j i x hi))
    · simp
  · push Not at a'
    simp [coin, a']

variable {I : Type} [Fintype I] (M : I → V → Bool)

def Matching : Prop :=
  (∀ i, Fort (M i)) ∧ ∀ i j, i ≠ j → Apart (M i) (M j)

def toll (i : Site) : ℕ := if ∃ j, Cross (M j) i then 1 else 2

def charge (F : V → Bool) : ℕ :=
  (∑ t, coin (F (tip t) = true)) +
  (∑ i, 2 * coin (Cross F i)) +
  ∑ d : Block, toll M d.1 * coin (Uses F d)

theorem chargeLower (hm : Matching M) (j : I) : 2 ≤ charge M (M j) := by
  let F := M j
  have h : Fort F := hm.1 j
  let ts := ∑ t, coin (F (tip t) = true)
  let cs := ∑ i, 2 * coin (Cross F i)
  let w := fun d : Block => toll M d.1 * coin (Uses F d)
  let ws := ∑ d, w d
  change 2 ≤ ts + cs + ws
  have both (hx : ∀ t, F (tip t) = true) : 2 ≤ ts := by
    simp [ts, hx, coin]
  by_cases hg : F hub = true
  · have x := both (by
      intro t
      have m := h.2 (tip t)
      simpa [nbr, hg] using m)
    omega
  have hzero : F hub = false := by simpa using hg
  by_cases hh : ∃ i, F (gate i) = true
  · obtain ⟨i,hi⟩ := hh
    have hc : 2 * coin (Cross F i) ≤ cs :=
      single_le_sum (f := fun i => 2 * coin (Cross F i))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [paid (show Cross F i from ⟨hzero, hi⟩)] at hc
    omega
  have hp : Plain F := ⟨hzero, by simpa using hh⟩
  have mono (d : Block) : w d ≤ ws :=
    single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ d)
  have pay (d : Block) (u : Uses F d) : w d = toll M d.1 := by
    simp [w, paid u]
  have pos (d : Block) (u : Uses F d) : 1 ≤ w d := by
    rw [pay _ u]; unfold toll; split <;> decide
  by_cases used : ∃ d, Uses F d
  · obtain ⟨d,u⟩ := used
    have lo := mono d
    have wd := pos d u
    by_cases second : ∃ e, e ≠ d ∧ Uses F e
    · obtain ⟨e,he,ve⟩ := second
      have le : ∑ i ∈ ({e,d} : Finset Block), w i ≤ ws :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert (by simpa using he), sum_singleton] at le
      have we := pos e ve
      omega
    by_cases leafUsed : ∃ t, F (tip t) = true
    · obtain ⟨t,ht⟩ := leafUsed
      have tl : coin (F (tip t) = true) ≤ ts :=
        single_le_sum (f := fun t => coin (F (tip t) = true))
          (fun _ _ => Nat.zero_le _) (mem_univ t)
      rw [paid ht] at tl
      omega
    have hz : ∀ e, e ≠ d → ∀ v, trace F e v = false := by
      intro e he
      by_contra hn
      exact second ⟨e,he,hp,hn⟩
    rw [pay _ u] at lo
    unfold toll at lo
    split at lo
    · obtain ⟨k,hk⟩ := ‹∃ k, Cross (M k) d.1›
      have ne : j ≠ k := by
        intro he
        subst k
        exact Bool.false_ne_true ((hp.2 d.1).symm.trans hk.2)
      exact (noSolo h (hm.1 k) (hm.2 j k ne) d u hk (by simpa using leafUsed) hz).elim
    · omega
  · have hz : ∀ e v, trace F e v = false := by
      intro e
      by_contra hn
      exact used ⟨e,hp,hn⟩
    have hl : ∀ i, F (leaf i) = false :=
      fun i => (leafRule h i (hp.2 i) (fun b => hz _)).trans (hp.2 _)
    have htip : ∃ t, F (tip t) = true := by
      obtain ⟨v,hv⟩ := h.1
      cases v with
      | tip t => exact ⟨t,hv⟩
      | hub => simp [hzero] at hv
      | gate i => simp [hp.2] at hv
      | leaf i => simp [hl] at hv
      | tile d v => exact (Bool.false_ne_true ((hz d v).symm.trans hv)).elim
    have ht := (h.2 hub).resolve_left (by simp [hzero])
    rw [hubCount F ((false,false),false) (fun e _ => hz e)] at ht
    simp [C, hz] at ht
    have hboth : 2 ≤ ts := both (by
      obtain ⟨t,ht'⟩ := htip
      intro s
      cases s <;> cases t <;> cases e : F (tip false) <;> cases l : F (tip true) <;>
        simp_all only [Bool.toNat_false, Bool.toNat_true, Nat.reduceAdd, not_true_eq_false,
          Bool.false_eq_true])
    omega

theorem matchingBound (hm : Matching M) : Fintype.card I ≤ 9 := by
  have ht (t : Bool) : ∑ j, coin (M j (tip t) = true) ≤ 1 := by
    apply oneCoin
    intro i j hi hj
    by_contra hn
    exact Bool.false_ne_true ((hm.2 i j hn _ hi).symm.trans hj)
  have hc (s : Site) : ∑ j, coin (Cross (M j) s) ≤ 1 := by
    apply oneCoin
    intro i j hi hj
    by_contra hn
    exact Bool.false_ne_true ((hm.2 i j hn _ hi.2).symm.trans hj.2)
  have hd (d : Block) : ∑ j, coin (Uses (M j) d) ≤ 1 := by
    apply oneCoin
    intro i j hi hj
    by_contra hn
    exact exclusive (hm.1 i) (hm.1 j) (hm.2 i j hn) d hi hj
  have per (s : Site) :
      (∑ j, 2 * coin (Cross (M j) s)) +
        (∑ b : Bool, ∑ j, toll M s * coin (Uses (M j) (s,b))) ≤ 4 := by
    have pay (b : Bool) : ∑ j, toll M s * coin (Uses (M j) (s,b)) ≤ toll M s := by
      rw [← mul_sum]
      simpa using Nat.mul_le_mul_left (toll M s) (hd (s,b))
    have h : (∑ b : Bool, ∑ j, toll M s * coin (Uses (M j) (s,b))) ≤ 2 * toll M s := by
      simpa using (sum_le_sum (s := univ) (fun b _ => pay b))
    rw [← mul_sum]
    by_cases h' : ∃ j, Cross (M j) s
    · have eq : toll M s = 1 := ite_eq_left h'
      have x := hc s
      omega
    · push Not at h'
      have eq : toll M s = 2 := ite_eq_right (by simpa using h')
      rw [eq] at h
      simp only [coin, h', ite_false, mul_zero, sum_const_zero, zero_add]
      simpa only [coin, eq] using h
  have lower : 2 * Fintype.card I ≤ ∑ j, charge M (M j) := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := univ) (fun j _ => chargeLower M hm j))
  have top : (∑ t, ∑ j, coin (M j (tip t) = true)) ≤ 2 := by
    simpa using (sum_le_sum (s := univ) (fun t _ => ht t))
  have rest : (∑ s, ∑ j, 2 * coin (Cross (M j) s)) +
      (∑ d : Block, ∑ j, toll M d.1 * coin (Uses (M j) d)) ≤ 16 := by
    conv =>
      lhs
      rhs
      rw [Fintype.sum_prod_type]
    rw [← sum_add_distrib]
    simpa using sum_le_sum (s := univ) (fun s _ => per s)
  unfold charge at lower
  rw [sum_add_distrib, sum_add_distrib] at lower
  conv at lower =>
    rhs
    lhs
    lhs
    rw [sum_comm]
  conv at lower =>
    rhs
    lhs
    rhs
    rw [sum_comm]
  conv at lower =>
    rhs
    rhs
    rw [sum_comm]
  omega

def Cover (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ F, Fort F → 1 ≤ ∑ v, if F v = true then w v else 0

theorem coverBound {w : V → ℝ} (h : Cover w) : 19 ≤ ∑ v, w v := by
  have per (v : V) :
      (∑ k, if pack k v = true then w v else 0) ≤ 2 * w v := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast capacity v) (h.1 v)
  have total : (∑ _k : Label, (1 : ℝ)) ≤ ∑ k, ∑ v, if pack k v = true then w v else 0 :=
    sum_le_sum (fun k _ => h.2 _ (packed k))
  rw [sum_const, card_univ, labels, sum_comm] at total
  have t := total.trans (sum_le_sum (s := univ) (fun v _ => per v))
  rw [← mul_sum] at t
  norm_num at t
  linarith

def ind (B : V → Bool) (v : V) : ℝ := if B v = true then 1 else 0
def size (B : V → Bool) : ℕ := (univ.filter fun v => B v = true).card

theorem indCover {B : V → Bool} (h : Hits B) : Cover (ind B) := by
  refine ⟨fun v => by unfold ind; split <;> norm_num, ?_⟩
  intro F hf
  obtain ⟨v,hb,hv⟩ := h F hf
  have t := single_le_sum (f := fun u => if F u = true then ind B u else 0)
    (fun u (_ : u ∈ (univ : Finset V)) => by unfold ind; split_ifs <;> norm_num) (mem_univ v)
  simpa only [hv, ite_true, ind, hb] using t

theorem indSum (B : V → Bool) : ∑ v, ind B v = (size B : ℝ) := by
  unfold ind size
  rw [← sum_filter]
  simp

theorem startSize : size start = 19 := by unfold size; decide +kernel

def nine : Option Block → V → Bool
  | none => pack (guardF false)
  | some d => pack (localF d 0)

/-- One local fort per block and the two tips attain the bound. -/
theorem nine_match : Matching nine := by
  constructor
  · intro j
    cases j with
    | none => exact packed (guardF false)
    | some d => exact packed (localF d 0)
  · unfold Apart
    decide +kernel

/-- All three conclusions for the same finite simple undirected graph.
The last inequality is the disjoint-fort bound (no restriction to positive forts). -/
theorem counterexample :
    Simple ∧ Fintype.card V = 131 ∧
    IsLeast {k : ℕ | ∃ B, Hits B ∧ size B = k} 19 ∧
    IsLeast {r : ℝ | ∃ w, Cover w ∧ ∑ v, w v = r} 19 ∧
    (Fintype.card (Option Block) = 9 ∧ Matching nine) ∧
    (∀ n : ℕ, ∀ R : Fin n → V → Bool, Matching R → 2 * n < 19) := by
  refine ⟨simple, by decide +kernel, ⟨⟨start, forcing, startSize⟩, ?_⟩,
    ⟨⟨ind start, indCover forcing, ?_⟩, ?_⟩, ⟨by decide +kernel, nine_match⟩, ?_⟩
  · rintro k ⟨B,h,rfl⟩
    have a' := coverBound (indCover h)
    rw [indSum] at a'
    exact_mod_cast a'
  · rw [indSum, startSize]; norm_num
  · rintro r ⟨w,h,rfl⟩
    exact coverBound h
  · intro n R h
    have x := matchingBound R h
    rw [Fintype.card_fin] at x
    omega

end
end FractionalZeroForcingGaps
