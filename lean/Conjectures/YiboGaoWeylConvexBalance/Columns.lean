import Conjectures.YiboGaoWeylConvexBalance.Interlace

/-! # Counting ideals of alternating heaps on a path

The index type X is linearly ordered by the chosen word. E is given
by all dependencies, not by their transitive closure. The initial
column has at most one point (alternation with the empty column 0).
-/

namespace YiboGaoWeylConvexBalance.Path

open Walls Ideals Finset
noncomputable section
open Classical

variable {X : Type} [LinearOrder X]

variable [Fintype X]

def col (L : X → ℕ) (t : ℕ) := Finset.univ.filter fun x => L x = t

omit [LinearOrder X] in
@[simp] lemma mem_col {L : X → ℕ} {t : ℕ} {x : X} : x ∈ col L t ↔ L x = t := by simp [col]

structure Strip (E : Edges X) (L : X → ℕ) (q : ℕ) : Prop where
  limits : ∀ x, 0 < L x ∧ L x ≤ q
  full : ∀ t, 0 < t → t ≤ q → (col L t).Nonempty
  deps : ∀ x y, E x y = true ↔ x < y ∧ L x ≤ L y + 1 ∧ L y ≤ L x + 1
  left : ∀ t < q, Sep (col L t) (col L (t+1))
  right : ∀ t < q, Sep (col L (t+1)) (col L t)

def base (L : X → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => base L n + jump (col L n) (col L (n+1))

def walls (L : X → ℕ) : Walls := ⟨base L,fun t => base L t + (col L t).card⟩

def state (L : X → ℕ) (P : X → Prop) [DecidablePred P] (t : ℕ) :=
  base L t + ((col L t).filter P).card

namespace Strip

variable {E : Edges X} {L : X → ℕ} {q : ℕ} (h : Strip E L q)
include h

lemma empty : col L 0 = ∅ := by
  ext x
  simp [(h.limits x).1.ne']

lemma unit_step {t : ℕ} (ht : t < q) (P : X → Prop) [DecidablePred P]
    (hp : Begins (col L t ∪ col L (t+1)) P) :
    state L P t ≤ state L P (t+1) ∧ state L P (t+1) ≤ state L P t + 1 := by
  have dis : Disjoint (col L t) (col L (t+1)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    simp only [mem_col] at *
    omega
  have := initial_step _ _ (h.left t ht) (h.right t ht) dis P hp
  simp only [state,base]
  omega

lemma valid : (walls L).Valid q where
  lo_zero := rfl
  hi_zero := by simp [walls,base,h.empty]
  step_lo t _ := by
    simp only [walls,base,jump]
    split <;> omega
  step_hi t ht := by
    simpa [state,walls] using h.unit_step ht (fun _ => True) (by intro _ _ _ _ _ _; trivial)
  wide t pos ht := by simp [walls,card_pos.mpr (h.full _ pos ht)]

lemma begins (I : Ideal E) (t : ℕ) :
    Begins (col L t ∪ col L (t+1)) (fun x => I.val x = true) := by
  intro x hx y hy lt
  simp only [mem_union,mem_col] at hx hy
  exact I.property x y ((h.deps x y).mpr ⟨lt,by omega,by omega⟩)

def traceIdeal (I : Ideal E) : Walk (walls L) q where
  atTime t := if t ≤ q then state L (fun x => I.val x = true) t else 0
  start := by simp [state,base,h.empty]
  step t ht := by
    simpa [ht,ht.le] using h.unit_step ht _ (h.begins I t)
  room t ht := by
    simp only [ht,ite_true,state,walls]
    exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (card_filter_le _ _) _⟩
  stop t ht := by simp [ht.not_ge]

lemma time (I : Ideal E) {t : ℕ} (ht : t ≤ q) :
    (h.traceIdeal I).atTime t = state L (fun x => I.val x = true) t := ite_eq_left ht

lemma threshold (I : Ideal E) (x : X) :
    I.val x = true ↔ base L (L x) + idx (col L (L x)) x < (h.traceIdeal I).atTime (L x) := by
  rw [h.time I (h.limits x).2,state,Nat.add_lt_add_iff_left]
  apply idx_begins (P := fun z => I.val z = true) _ (mem_col.mpr rfl)
  intro a ha b hb
  exact h.begins I (L x) a (mem_union_left _ ha) b (mem_union_left _ hb)

/-- Compare a walk p with the legal state obtained by cutting the word
just before y. If y is chosen, p must also exceed that state at any
earlier dependent letter x, by the unit-step rule. -/
lemma earlier (p : Walk (walls L) q) (x y : X) (dep : E x y = true)
    (hy : base L (L y) + idx (col L (L y)) y < p.atTime (L y)) :
    base L (L x) + idx (col L (L x)) x < p.atTime (L x) := by
  obtain ⟨lt,xy,yx⟩ := (h.deps x y).mp dep
  let f := state L (fun z => z < y)
  have ys : f (L y) < p.atTime (L y) := hy
  have xs : base L (L x) + idx (col L (L x)) x < f (L x) :=
    Nat.add_lt_add_left (idx_strict (mem_col.mpr rfl) lt) _
  have rule (t) (ht : t < q) : f t ≤ f (t+1) ∧ f (t+1) ≤ f t + 1 :=
    h.unit_step ht _ (fun _ _ _ _ ab by' => ab.trans by')
  have := (h.limits x).2
  have := (h.limits y).2
  rcases lt_trichotomy (L x) (L y) with l|e|g
  · have := rule (L x) (by omega)
    have := p.step (L x) (by omega)
    rw [show L y = L x + 1 by omega] at ys; omega
  · rw [← e] at ys; omega
  · have := rule (L y) (by omega)
    have := p.step (L y) (by omega)
    rw [show L x = L y + 1 by omega] at xs ⊢
    omega

def readWalk (p : Walk (walls L) q) : Ideal E :=
  ⟨fun x => decide (base L (L x) + idx (col L (L x)) x < p.atTime (L x)), by
    intro x y he
    simp only [decide_eq_true_eq]
    exact h.earlier p x y he⟩

lemma read_time (p : Walk (walls L) q) (t : ℕ) :
    (h.traceIdeal (h.readWalk p)).atTime t = p.atTime t := by
  by_cases ht : t ≤ q
  · rw [h.time _ ht,state]
    obtain ⟨lo,hi⟩ := p.room t ht
    simp only [walls] at lo hi
    have e : (col L t).filter (fun x => (h.readWalk p).val x = true) =
        (col L t).filter (fun x => idx (col L t) x < p.atTime t - base L t) := by
      apply filter_congr
      intro x hx
      simp only [readWalk,mem_col.mp hx,decide_eq_true_eq]
      omega
    rw [e,idx_filter _ (by omega)]; omega
  · rw [Walk.stop _ _ (by omega),Walk.stop _ _ (by omega)]

def idealWalk : Ideal E ≃ Walk (walls L) q where
  toFun := h.traceIdeal
  invFun := h.readWalk
  left_inv I := by
    apply Subtype.ext; funext x
    apply Bool.eq_iff_iff.mpr
    simp only [readWalk,decide_eq_true_eq,h.threshold]
  right_inv p := by ext t; exact h.read_time p t


/-- The gap hypothesis on *actual* ideals, in cross-multiplied form.
No equality witness is needed, so this restricts to each component. -/
def Sparse {Y : Type} (G : Edges Y) := ∀ y, score G y ≤ total G

lemma total_count : total E = (walls L).front q Cap.plain.weight := by
  rw [total,Nat.card_eq_fintype_card,Fintype.card_congr h.idealWalk,
    ← Walk.sum_front h.valid]
  simp [Cap.weight,Cap.ideals]

lemma cut_count (t k : ℕ) (ht : t ≤ q) :
    (walls L).cut q Cap.plain.weight t k =
      ∑ I : Ideal E, if (h.traceIdeal I).atTime t ≤ k then 1 else 0 := by
  rw [← Walk.sum_cut h.valid _ ht]
  symm
  apply Fintype.sum_equiv h.idealWalk
  intro I
  have one (i) : Cap.plain.weight i = 1 := by unfold Cap.weight; split <;> rfl
  simp only [one]
  rfl

lemma gaps (hs : Sparse E) : (walls L).Gap q Cap.plain.weight := by
  intro t ht k
  rw [← h.total_count,h.cut_count t k ht]
  by_cases low : k < base L t
  · have no (I : Ideal E) : ¬ (h.traceIdeal I).atTime t ≤ k := by
      have := ((h.traceIdeal I).room t ht).1
      simp only [walls] at this
      omega
    left; simp [no]
  by_cases high : base L t + (col L t).card ≤ k
  · have yes (I : Ideal E) : (h.traceIdeal I).atTime t ≤ k :=
      ((h.traceIdeal I).room t ht).2.trans high
    right; simp [yes,total,Nat.card_eq_fintype_card]; omega
  obtain ⟨x,hx,he⟩ := mem_image.mp (show k-base L t ∈ (col L t).image (idx (col L t)) by
    rw [image_idx,mem_range]; omega)
  have cut (I : Ideal E) : (h.traceIdeal I).atTime t ≤ k ↔ I.val x = false := by
    rw [← Bool.not_eq_true,h.threshold,mem_col.mp hx,he]
    omega
  have eq : (∑ I : Ideal E, if (h.traceIdeal I).atTime t ≤ k then 1 else 0) = side E x false := by
    simp only [cut,side,Nat.card_eq_fintype_card,Side,Fintype.card_subtype,sum_boole,Nat.cast_id]
  have sum : side E x true + side E x false = total E := by
    simp only [side,total,Side,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simpa using card_filter_add_card_filter_not (s := univ) (fun I : Ideal E => I.val x = true)
  rw [eq]
  have s := hs x
  unfold score at s
  unfold Outside
  omega

theorem short (hs : Sparse E) : q ≤ 3 :=
  atMostThreeColumns h.valid (b := Cap.plain) (.inl rfl) (h.gaps hs)
    (fun _ hd => False.elim hd)

end Strip
end

end YiboGaoWeylConvexBalance.Path
