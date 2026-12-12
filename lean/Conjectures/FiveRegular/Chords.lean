import Mathlib.Tactic.Abel
import Conjectures.FiveRegular.Cubic

/-!
Switch the cycle of the eight doubles to a path. Coordinates 1–3
give the three cycles in the core; coordinate 6 sees the triple.
-/

namespace FiveRegular.Voltage

open Cyclic (Vert Edge)

structure Six (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  deriving DecidableEq

variable {K : Type} [AddCommGroup K]

def potential (s : Edge → K) (v : Vert) : K :=
  let w7 := s 1 + s 12
  let w9 := w7 + s 7
  let w4 := w9 - s 14
  let w3 := w4 - s 3
  let w8 := w3 + s 13
  [-s 0,0,s 1,w3,w4,w7-s 5,w8-s 6,w7,w8,w9].getD v.val 0

def switched (s : Edge → K) (e : Edge) : K :=
  potential s (Cyclic.src e) + s e - potential s (Cyclic.dst e)

def signature (s : Edge → K) : Six K :=
  ⟨switched s 11, switched s 2, switched s 9,
   switched s 4, switched s 8, switched s 10⟩

def expand (x : Six K) (e : Edge) : K :=
  [0,0,x.b,0,x.d,0,0,0,x.e,x.c,x.f,x.a,0,0,0].getD e.val 0

theorem tree (s : Edge → K) (e : Edge) (h : e.val < 15) :
    switched s e = expand (signature s) e := by
  have H := (show ∀ x : Edge, x.val < 15 →
    x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨
    x=11 ∨ x=12 ∨ x=13 ∨ x=14 by decide) e h
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
  · change (-s 0) + s 0 - (0 : K) = 0
    abel
  · change (0 : K) + s 1 - s 1 = 0
    abel
  · change (s 1 + s 12 + s 7 - s 14 - s 3) + s 3 - (s 1 + s 12 + s 7 - s 14) = 0
    abel
  · change (s 1 + s 12 - s 5) + s 5 - (s 1 + s 12) = 0
    abel
  · change (s 1 + s 12 + s 7 - s 14 - s 3 + s 13 - s 6) + s 6 - (s 1 + s 12 + s 7 - s 14 - s 3 + s 13) = 0
    abel
  · change (s 1 + s 12) + s 7 - (s 1 + s 12 + s 7) = 0
    abel
  · change s 1 + s 12 - (s 1 + s 12) = 0
    abel
  · change (s 1 + s 12 + s 7 - s 14 - s 3) + s 13 - (s 1 + s 12 + s 7 - s 14 - s 3 + s 13) = 0
    abel
  · change (s 1 + s 12 + s 7 - s 14) + s 14 - (s 1 + s 12 + s 7) = 0
    abel

theorem restore (s : Edge → K) (h : Cubic (expand (signature s))) : Cubic s := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun e i => c e (i - potential s (Cyclic.src e)),fun v i => ?_⟩
  apply List.Perm.trans _ (hc v (i - potential s v))
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro e he
  have hv := (show ∀ v e, e ∈ P v → Cyclic.src e = v ∨ Cyclic.dst e = v by decide +kernel) v e he
  have lt := (show ∀ v e, e ∈ P v → e.val < 15 by decide +kernel) v e he
  simp only [read,show (base false).src e = Cyclic.src e from rfl,← tree s e lt]
  split
  · subst v; rfl
  · have hh : Cyclic.dst e = v := by grind
    rw [switched,hh]
    exact congrArg (c e) (by abel)

/-- Sufficient scalar cubic test. For a fixed nonflat core and
fourth/fifth coordinates, at most one last coordinate is bad. -/
def PairTest (K : Type) [AddCommGroup K] :=
  ∀ a b c d e f g : K,
    ¬Cubic (expand (Six.mk a b c d e f)) →
    ¬Cubic (expand (Six.mk a b c d e g)) →
    f = g ∨ (a = 0 ∧ b = 0 ∧ c = 0)

def sameEnds (r : Bool) (x y : Edge) : Prop :=
  (base r).src x = (base r).src y ∧ (base r).dst x = (base r).dst y

instance (r : Bool) (x y : Edge) : Decidable (sameEnds r x y) := by
  unfold sameEnds; infer_instance

theorem swap_full {r : Bool} (s : Edge → K) {x y : Edge} (hs : sameEnds r x y)
    (h : ¬Full r s) : ¬Full r (s ∘ Equiv.swap x y) := by
  intro hf
  let π := Equiv.swap x y
  have a (e) : (base r).src (π e) = (base r).src e ∧ (base r).dst (π e) = (base r).dst e := by
    by_cases h : e = x
    · simpa [π,h] using And.intro hs.1.symm hs.2.symm
    by_cases h' : e = y
    · simpa [π,h'] using And.intro hs.1 hs.2
    rw [show π e = e from Equiv.swap_apply_of_ne_of_ne h h']
    exact ⟨rfl,rfl⟩
  have ord (v) : ((row r v).map π).Perm (row r v) := by
    have nd := (order r v).nodup_iff.mpr (Finset.nodup_toList _)
    apply (List.perm_ext_iff_of_nodup (nd.map π.injective) nd).mpr
    intro e
    rw [List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rw [(order r v).mem_iff,Finset.mem_toList,Graph.mem_star] at hi ⊢
      rwa [(a i).1,(a i).2]
    · intro he
      refine ⟨π e,?_,Equiv.swap_apply_self _ _ _⟩
      rw [(order r v).mem_iff,Finset.mem_toList,Graph.mem_star] at he ⊢
      rwa [(a e).1,(a e).2]
  apply h
  have := reindex r _ π (fun e => (a e).1) ord hf
  rwa [Function.comp_assoc, show (⇑(Equiv.swap x y) ∘ π) = id by
    funext; exact Equiv.swap_apply_self _ _ _, Function.comp_id] at this

private theorem splitT {r} (s : Edge → K) (ht : ¬Flat (base r) s triple) :
    ∃ e, (e = 15 ∨ e = 20) ∧ s 10 ≠ s e := by
  by_contra! h
  apply ht
  refine ⟨fun v => if v = 5 then s 10 else 0, ?_⟩
  intro e he
  have h₁ : (base r).src e = 0 := (show ∀ b e, triple e → (base b).src e = 0 by decide) r e he
  have h₂ : (base r).dst e = 5 := (show ∀ b e, triple e → (base b).dst e = 5 by decide) r e he
  simp only [h₁,h₂,show (0 : Vert) ≠ 5 by decide,↓reduceIte,zero_add]
  rcases he with rfl|rfl|rfl
  · rfl
  · exact (h _ (.inl rfl)).symm
  · exact (h _ (.inr rfl)).symm

private theorem vanishes {r} (test : PairTest K) (s : Edge → K)
    (hs : ¬Full r s) (ht : ¬Flat (base r) s triple) :
    switched s 11 = 0 ∧ switched s 2 = 0 ∧ switched s 9 = 0 := by
  obtain ⟨e,he,hne⟩ := splitT s ht
  let t := s ∘ Equiv.swap 10 e
  have hpar : sameEnds r 10 e :=
    (show ∀ r e, e = 15 ∨ e = 20 → sameEnds r 10 e by decide) r e he
  have hbad : ¬Cubic (expand (signature s)) := fun h => hs (enough r s (restore s h))
  have hbad' : ¬Cubic (expand (signature t)) :=
    fun h => swap_full s hpar hs (enough r t (restore t h))
  have eq (a : Edge) (ha : a.val < 15) (hn : a ≠ 10) : t a = s a := by
    have hn' : a ≠ e := fun h => (show ¬e.val < 15 by rcases he with rfl|rfl <;> decide) (h ▸ ha)
    exact congrArg s (Equiv.swap_apply_of_ne_of_ne hn hn')
  have hp : potential t = potential s := by
    funext v
    unfold potential
    rw [eq 1 (by decide) (by decide),eq 12 (by decide) (by decide),
      eq 7 (by decide) (by decide),eq 14 (by decide) (by decide),
      eq 3 (by decide) (by decide),eq 13 (by decide) (by decide),
      eq 0 (by decide) (by decide),eq 5 (by decide) (by decide),eq 6 (by decide) (by decide)]
  unfold signature switched at hbad hbad'
  rw [hp,eq 11 (by decide) (by decide),eq 2 (by decide) (by decide),
    eq 9 (by decide) (by decide),eq 4 (by decide) (by decide),eq 8 (by decide) (by decide)] at hbad'
  rcases test _ _ _ _ _ _ _ hbad hbad' with H|H
  · have heq := congrArg (fun z => z + potential s (Cyclic.dst 10)) H
    simp only [sub_add_cancel] at heq
    have := add_left_cancel heq
    exact (hne (by simpa [t] using this)).elim
  · exact H
private def rim (s : Edge → K) :=
  s 11 - (s 1 + s 12 + s 7 - s 14 - s 3 + s 13 - s 6)

private theorem repeated {r} (test : PairTest K) (s : Edge → K)
    (hs : ¬Full r s) (ht : ¬Flat (base r) s triple)
    (i j : Edge) (h : sameEnds r i j)
    (hi : i=1 ∨ i=3 ∨ i=6 ∨ i=7 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14)
    (hj : 15 ≤ j.val ∧ j ≠ 15 ∧ j ≠ 20) : s i = s j := by
  let t := s ∘ Equiv.swap i j
  have ht' : ¬Flat (base r) t triple := by
    rintro ⟨w,hw⟩
    refine ht ⟨w,fun e he => ?_⟩
    have d1 : e ≠ i := by
      have hh := (show ∀ x : Edge, triple x →
        ¬(x=1 ∨ x=3 ∨ x=6 ∨ x=7 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14) by decide) e he
      grind
    have d2 : e ≠ j := by
      intro heq
      subst j
      exact (show ∀ x : Edge, triple x → ¬(15 ≤ x.val ∧ x ≠ 15 ∧ x ≠ 20) by decide) e he hj
    simpa [t,Equiv.swap_apply_of_ne_of_ne d1 d2] using hw e he
  have u : rim s = 0 := by
    have H := (vanishes test s hs ht).1
    change 0 + s 11 - (s 1 + s 12 + s 7 - s 14 - s 3 + s 13 - s 6) = 0 at H
    simpa [rim] using H
  have v : rim t = 0 := by
    have H := (vanishes test t (swap_full s h hs) ht').1
    change 0 + t 11 - (t 1 + t 12 + t 7 - t 14 - t 3 + t 13 - t 6) = 0 at H
    simpa [rim] using H
  have eq (a : Edge) (ha : a.val < 15) : t a = if a = i then s j else s a := by
    split
    · subst a; simp [t]
    · have hne : a ≠ j := by
        intro e
        exact (Nat.not_lt_of_le hj.1) (e ▸ ha)
      exact congrArg s (Equiv.swap_apply_of_ne_of_ne (by assumption) hne)
  suffices rim s - rim t = s i - s j ∨ rim t - rim s = s i - s j by
    rw [u,v,sub_self] at this
    exact sub_eq_zero.mp (this.elim Eq.symm Eq.symm)
  unfold rim
  rw [eq 1 (by decide),eq 12 (by decide),eq 7 (by decide),eq 14 (by decide),
    eq 3 (by decide),eq 13 (by decide),eq 6 (by decide),eq 11 (by decide)]
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide only [↓reduceIte] <;>
    (solve | left; abel | right; abel)

theorem from_pair (test : PairTest K) (r : Bool) (s : Edge → K)
    (ht : ¬Flat (base r) s triple) (hc : ¬Flat (base r) s core) : Full r s := by
  by_contra hs
  obtain ⟨ha,hb,hc'⟩ := vanishes test s hs ht
  have hsingle (i : Edge) (hi : i.val < 15) (hd : core i) :
      potential s ((base r).src i) + s i = potential s ((base r).dst i) := by
    have H := tree s i hi
    have e : copy r i = i := by simp [copy,show ¬20 ≤ i.val by omega]
    simp only [base,e]
    apply sub_eq_zero.mp
    change switched s i = 0
    rw [H]
    have hm := (show ∀ x : Edge, x.val < 15 → core x →
      x=1 ∨ x=2 ∨ x=3 ∨ x=6 ∨ x=7 ∨ x=9 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 by decide) i hi hd
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact ha | exact hb | exact hc'
  apply hc
  refine ⟨potential s,fun j hj => ?_⟩
  by_cases h : j.val < 15
  · exact hsingle j h hj
  have H := (show ∀ b j, core j → ¬ j.val < 15 →
      (15 ≤ j.val ∧ j ≠ 15 ∧ j ≠ 20) ∧
      ∃ i : Edge, sameEnds b i j ∧ i.val < 15 ∧ core i ∧
        (i=1 ∨ i=3 ∨ i=6 ∨ i=7 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14) by decide +kernel) r j hj h
  obtain ⟨hl,i,he,hi,hd,hh⟩ := H
  have hval := repeated test s hs ht i j he hh hl
  change potential s ((base r).src j) + s j = potential s ((base r).dst j)
  rw [← hval, ← he.1, ← he.2]
  exact hsingle i hi hd

end FiveRegular.Voltage
