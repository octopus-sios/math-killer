import Mathlib.Dynamics.PeriodicPts.Lemmas
import Conjectures.UniqueMaximumPlanar.Closure

/-!
# Cutting edges in spherical rotations

Keep the original dart set and orders, but make reversal fix the darts
of each cut edge. Such a dart merely advances the rotation in the face
walk. The Euler inequality for these partial pairings is sharp whenever
it is sharp for a larger pairing.
-/

namespace UniqueMaximumPlanar.Closure.Rotation

noncomputable section

open Classical Fintype

set_option linter.unusedSectionVars false

variable {D : Type} [Fintype D]

/-- Count labels that occur, without imposing a type on labels. -/
def num {A : Type} (l : D → A) := card (Set.range l)

lemma num_le {A B : Type} {l : D → A} {m : D → B}
    (h : ∀ i j, l i = l j → m i = m j) : num m ≤ num l := by
  let f (x : Set.range l) : Set.range m :=
    ⟨m x.property.choose, _, rfl⟩
  apply card_le_of_surjective f
  rintro ⟨_,i,rfl⟩
  exact ⟨⟨l i,i,rfl⟩,Subtype.ext (h _ i (Exists.choose_spec (show ∃ j, l j = l i from ⟨i,rfl⟩)))⟩

lemma num_eq {A B : Type} {l : D → A} {m : D → B}
    (h : ∀ i j, l i = l j ↔ m i = m j) : num m = num l :=
  le_antisymm (num_le fun i j => (h i j).mp) (num_le fun i j => (h i j).mpr)

lemma num_surj {A : Type} [Fintype A] {l : D → A} (h : Function.Surjective l) :
    num l = card A := by
  exact card_congr (Equiv.ofBijective (fun x : Set.range l => x.val)
    ⟨Subtype.val_injective, fun a => ⟨⟨a,h a⟩,rfl⟩⟩)

/-- Identify exactly two labels. -/
def glue {A : Type} (x y a : A) := if a = x then y else a

lemma num_glue {A : Type} (l : D → A) (x y : D) (hne : l x ≠ l y) :
    num (fun i => glue (l x) (l y) (l i)) + 1 = num l := by
  let m i := glue (l x) (l y) (l i)
  have miss (a : Set.range m) : a.val ≠ l x := by
    obtain ⟨a,i,rfl⟩ := a
    change glue (l x) (l y) (l i) ≠ _
    unfold glue
    split
    · exact hne.symm
    · assumption
  have sub (a : Set.range m) : a.val ∈ Set.range l := by
    obtain ⟨a,i,rfl⟩ := a
    change glue (l x) (l y) (l i) ∈ Set.range l
    unfold glue
    split
    · exact ⟨y,rfl⟩
    · exact ⟨i,rfl⟩
  let f : Option (Set.range m) → Set.range l
    | none => ⟨l x,x,rfl⟩
    | some a => ⟨a,sub a⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (_|a) (_|b) he
      · rfl
      · exact (miss b (congrArg Subtype.val he.symm)).elim
      · exact (miss a (congrArg Subtype.val he)).elim
      · have he' : a.val = b.val := congrArg (fun z : Set.range l => z.val) he
        exact congrArg some (Subtype.ext he')
    · rintro ⟨_,i,rfl⟩
      by_cases hi : l i = l x
      · exact ⟨none,Subtype.ext hi.symm⟩
      · exact ⟨some ⟨m i,i,rfl⟩,Subtype.ext (ite_eq_right hi)⟩
  change card (Set.range m) + 1 = _
  rw [← card_option]
  exact card_congr (Equiv.ofBijective f hf)

def Inv (p : D → D) (s : D → Prop) := ∀ i, s (p i) ↔ s i

def cls (p q : D → D) (i : D) : Set (D → Prop) :=
  {s | Inv p s ∧ Inv q s ∧ s i}

variable {p q r : D → D}

lemma cls_iff {i j : D} :
    cls p q i = cls p q j ↔ ∀ s, Inv p s → Inv q s → (s i ↔ s j) := by
  constructor
  · intro h s a b
    exact ⟨fun hi => (show s ∈ cls p q j from h ▸ (show s ∈ cls p q i from ⟨a,b,hi⟩)).2.2,
      fun hj => (show s ∈ cls p q i from h.symm ▸ (show s ∈ cls p q j from ⟨a,b,hj⟩)).2.2⟩
  · intro h
    ext s
    exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,(h s a b).mp c⟩,fun ⟨a,b,c⟩ => ⟨a,b,(h s a b).mpr c⟩⟩

lemma cl (p q : D → D) (i : D) : cls p q (p i) = cls p q i :=
  cls_iff.mpr fun _ a _ => a i

lemma cr (p q : D → D) (i : D) : cls p q (q i) = cls p q i :=
  cls_iff.mpr fun _ _ b => b i

def parts (p q : D → D) := num (cls p q)
def cyc (p : D → D) := parts id p

lemma cycles_num {A : Type} [Fintype A] {l : D → A} (h : Cycles p l) :
    cyc p = card A := by
  rw [← num_surj h.onto]
  apply num_eq
  intro i j
  constructor
  · intro he
    exact h.single (fun k => cls id p i = cls id p k) (fun k => by simp only [cr]) i j he rfl
  · intro he
    exact ((cls_iff.mp he) (fun k => l i = l k) (fun _ => Iff.rfl) (fun k => by simp only [h.same])).mp rfl

lemma glue_inv {x y : D} {s : D → Prop} (hp : Inv p s) (hq : Inv q s) (he : s x ↔ s y) (i) :
    (∃ j, glue (cls p q x) (cls p q y) (cls p q i) = cls p q j ∧ (s j ↔ s i)) := by
  by_cases e : cls p q i = cls p q x
  · exact ⟨y,ite_eq_left e,(he.symm.trans (cls_iff.mp e s hp hq).symm)⟩
  · exact ⟨i,ite_eq_right e,Iff.rfl⟩

lemma glued {x y : D} (h : ∀ s, Inv p s → Inv r s → Inv q s ∧ (s x ↔ s y))
    {i j} (hg : glue (cls p q x) (cls p q y) (cls p q i) =
      glue (cls p q x) (cls p q y) (cls p q j)) :
    cls p r i = cls p r j := by
  refine cls_iff.mpr fun s hp hr => ?_
  obtain ⟨hq,he⟩ := h s hp hr
  obtain ⟨a,ha,sa⟩ := glue_inv hp hq he i
  obtain ⟨b,hb,sb⟩ := glue_inv hp hq he j
  exact sa.symm.trans ((cls_iff.mp (ha.symm.trans (hg.trans hb)) s hp hq).trans sb)

lemma joined {x y : D} (hne : cls p q x ≠ cls p q y)
    (h : ∀ s, Inv p s → (Inv r s ↔ Inv q s ∧ (s x ↔ s y))) :
    parts p r + 1 = parts p q := by
  unfold parts
  rw [← num_glue _ x y hne]
  congr 1
  apply num_eq
  intro i j
  refine ⟨glued (fun s a => (h s a).mp),fun he => ?_⟩
  let m k := glue (cls p q x) (cls p q y) (cls p q k)
  let s k := m i = m k
  have hp : Inv p s := fun k => by simp only [s,m,cl]
  have hq : Inv q s := fun k => by simp only [s,m,cr]
  have hs : s x ↔ s y := by simp [s,m,glue,hne.symm]
  exact (cls_iff.mp he s hp ((h s hp).mpr ⟨hq,hs⟩)).mp rfl

lemma unchanged {x y : D} (he : cls p q x = cls p q y)
    (h : ∀ s, Inv p s → (Inv r s ↔ Inv q s ∧ (s x ↔ s y))) :
    parts p r = parts p q := by
  have a (s) (hp : Inv p s) : Inv r s ↔ Inv q s :=
    (h s hp).trans ⟨And.left,fun hq => ⟨hq,cls_iff.mp he s hp hq⟩⟩
  apply num_eq
  intro i j
  rw [cls_iff,cls_iff]
  exact ⟨fun u s b c => u s b ((a s b).mp c),fun u s b c => u s b ((a s b).mpr c)⟩


/-- Precompose q by exchanging two inputs. -/
structure Switch (q r : D → D) (x y : D) : Prop where
  left : r x = q y
  right : r y = q x
  rest : ∀ i, i ≠ x → i ≠ y → r i = q i

namespace Switch

variable {x y : D} (h : Switch q r x y)
include h

lemma post (p : D → D) : Switch (p ∘ q) (p ∘ r) x y :=
  ⟨congrArg p h.left,congrArg p h.right,fun i a b => congrArg p (h.rest i a b)⟩

lemma symmetry : Switch r q x y :=
  ⟨h.right.symm,h.left.symm,fun i a b => (h.rest i a b).symm⟩

lemma inv {s : D → Prop} (hq : Inv q s) (he : s x ↔ s y) : Inv r s := by
  intro i
  by_cases a : i = x
  · subst i
    rw [h.left]
    exact (hq y).trans he.symm
  by_cases b : i = y
  · subst i
    rw [h.right]
    exact (hq x).trans he
  rw [h.rest i a b]
  exact hq i

lemma fixed {s : D → Prop} (hy : q y = y) : Inv r s ↔ Inv q s ∧ (s x ↔ s y) := by
  refine ⟨fun hr => ?_,fun ⟨a,b⟩ => h.inv a b⟩
  have he := hr x
  rw [h.left,hy] at he
  exact ⟨h.symmetry.inv hr he.symm,he.symm⟩

lemma bound : cyc r ≤ cyc q + 1 := by
  by_cases e : cls id r x = cls id r y
  · have le : cyc r ≤ cyc q := by
      apply num_le
      intro i j he
      refine cls_iff.mpr fun s hi hr => ?_
      exact cls_iff.mp he s hi (h.symmetry.inv hr (cls_iff.mp e s hi hr))
    omega
  · unfold cyc parts
    rw [← num_glue _ x y e]
    apply Nat.add_le_add_right
    apply num_le
    intro i j he
    let m k := glue (cls id r x) (cls id r y) (cls id r k)
    let s k := m i = m k
    have hr : Inv r s := fun k => by simp only [s,m,cr]
    have hs : s x ↔ s y := by simp [s,m,glue,Ne.symm e]
    exact (cls_iff.mp he s (fun _ => Iff.rfl) (h.symmetry.inv hr hs)).mp rfl

/-- If the inputs are in different cycles, the exchange merges them.
Follow the old cycle of y up to its return, avoiding x. -/
lemma merge (hq : Function.Injective q) (e : cls id q x ≠ cls id q y) :
    cyc r + 1 = cyc q := by
  apply joined e
  intro s _
  refine ⟨fun hr => ?_,fun ⟨a,b⟩ => h.inv a b⟩
  have atY : s (q y) ↔ s x := by rw [← h.left]; exact hr x
  have follows (k : ℕ) : s (q^[k+1] y) ↔ s x := by
    induction k with
    | zero => exact atY
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases hy : q^[k+1] y = y
      · rw [hy]
        exact atY
      have hx : q^[k+1] y ≠ x := by
        intro a
        apply e
        rw [← a]
        generalize k+1 = n
        induction n with
        | zero => rfl
        | succ n ih' => rw [Function.iterate_succ_apply', cr, ih']
      exact ((show s (q (q^[k+1] y)) ↔ s (q^[k+1] y) by
        rw [← h.rest _ hx hy]; exact hr _)).trans ih
  obtain ⟨k,hk,hk'⟩ := hq.mem_periodicPts y
  cases k with
  | zero => omega
  | succ k =>
    have he := follows k
    change q^[k+1] y = y at hk'
    rw [hk'] at he
    exact ⟨h.symmetry.inv hr he.symm,he.symm⟩

end Switch


variable (p t : D → D)

/-- On unused darts, partial reversal is the identity. -/
def mask (S : Finset D) (i : D) : D := if i ∈ S then t i else i

def Closed (S : Finset D) := ∀ i ∈ S, t i ∈ S

lemma inv_mask (ht : Function.Involutive t) {S : Finset D} (hs : Closed t S) :
    Function.Involutive (mask t S) := by
  intro i
  by_cases hi : i ∈ S
  · simp [mask,hi,hs i hi,ht i]
  · simp [mask,hi]

lemma monotone_step (hp : Function.Injective p) (hq : Function.Injective q)
    {x y : D} (h : Switch q r x y) (hy : q y = y) :
    cyc (p ∘ r) + 2 * parts p q ≤ cyc (p ∘ q) + 1 + 2 * parts p r := by
  have hh (s) (_ : Inv p s) : Inv r s ↔ Inv q s ∧ (s x ↔ s y) := h.fixed hy
  by_cases he : cls p q x = cls p q y
  · rw [unchanged he hh]
    have := (h.post p).bound
    omega
  · have ne : cls id (p ∘ q) x ≠ cls id (p ∘ q) y := by
      intro a
      apply he
      refine cls_iff.mpr fun s b c => ?_
      exact cls_iff.mp a s (fun _ => Iff.rfl) (fun i => (b _).trans (c i))
    have := (h.post p).merge (hp.comp hq) ne
    have := joined he hh
    omega

lemma monotone (hp : Function.Injective p) (ht : Function.Involutive t)
    (hn : ∀ i, t i ≠ i) {S T : Finset D} (hs : Closed t S) (hu : Closed t T) (hle : S ⊆ T) :
    2 * cyc (p ∘ mask t T) + 4 * parts p (mask t S) + S.card ≤
    2 * cyc (p ∘ mask t S) + 4 * parts p (mask t T) + T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T ⊆ S
    · rw [Finset.Subset.antisymm hle h]
    obtain ⟨x,hx,hxs⟩ := Finset.not_subset.mp h
    let R := (T.erase x).erase (t x)
    have mem (i) : i ∈ R ↔ i ≠ t x ∧ i ≠ x ∧ i ∈ T := by simp only [R,Finset.mem_erase]
    have hR : Closed t R := by
      intro i hi
      obtain ⟨a,b,c⟩ := (mem i).mp hi
      exact (mem _).mpr ⟨fun e => b (ht.injective e),
        fun e => a ((ht i).symm.trans (congrArg t e)),hu i c⟩
    have hr : S ⊆ R := by
      intro i hi
      exact (mem i).mpr ⟨fun e => hxs (by have a := hs i hi; rw [e,ht] at a; exact a),
        fun e => hxs (e ▸ hi), hle hi⟩
    have lt : R ⊂ T := ⟨fun i a => ((mem i).mp a).2.2,fun e => ((mem x).mp (e hx)).2.1 rfl⟩
    have cardR : R.card + 2 = T.card := by
      have a : t x ∈ T.erase x := Finset.mem_erase.mpr ⟨hn x,hu x hx⟩
      have := Finset.card_erase_add_one hx
      have := Finset.card_erase_add_one a
      unfold R
      omega
    have sw : Switch (mask t R) (mask t T) x (t x) := by
      constructor
      · simp [mask,hx,mem]
      · simp [mask,hu x hx,mem,ht x]
      · intro i a b
        simp [mask,mem,a,b]
    have hy : mask t R (t x) = t x := by simp [mask,mem]
    have step := monotone_step p hp (inv_mask t ht hR).injective sw hy
    have := ih R lt hR hr
    omega

/-- A sharp Euler count descends to any subpairing. -/
theorem restrict_euler (hp : Function.Injective p) (ht : Function.Involutive t)
    (hn : ∀ i, t i ≠ i) (he : 2 * (cyc p + cyc (p ∘ t)) = card D + 4 * parts p t)
    {S : Finset D} (hs : Closed t S) :
    2 * (cyc p + cyc (p ∘ mask t S)) = S.card + 4 * parts p (mask t S) := by
  have up := monotone p t hp ht hn hs (T := Finset.univ) (by simp [Closed]) (Finset.subset_univ S)
  have dn := monotone p t hp ht hn (S := ∅) (by simp [Closed]) hs (Finset.empty_subset S)
  have all : mask t Finset.univ = t := by ext i; simp [mask]
  have none : mask t ∅ = id := by ext i; simp [mask]
  have ae : parts p id = cyc p := by
    apply num_eq
    intro i j
    rw [cls_iff,cls_iff]
    exact ⟨fun h s a b => h s b a,fun h s a b => h s b a⟩
  rw [all,Finset.card_univ] at up
  rw [none,ae,Function.comp_id,Finset.card_empty] at dn
  omega

end
end UniqueMaximumPlanar.Closure.Rotation
