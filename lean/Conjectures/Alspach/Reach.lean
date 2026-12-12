import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
Directed, labelled version of the shrinking argument of
Keevash–Pokrovskiy–Sudakov–Yepremyan (arXiv:2005.00526, §3.2).
A step incorporates the matching transition. A walk need not be
vertex-simple, and even the initial exclusions may vary with the source.
-/

open Finset
open scoped Classical

namespace Alspach

variable {Z C : Type*}

/-- Walk without repeated labels, indexed by the exact set of labels used. -/
inductive Trail (R : Z → Z → C → Prop) : Z → Z → Finset C → Prop
  | nil (x) : Trail R x x ∅
  | cons {x y z c s} (edge : R x y c) (rest : Trail R y z s)
      (fresh : c ∉ s) : Trail R x z (insert c s)

def avoid (R : Z → Z → C → Prop) (g : Finset Z) (x y : Z) (c : C) : Prop :=
  R x y c ∧ y ∉ g

variable {R : Z → Z → C → Prop} {x y z : Z} {s t : Finset C}

lemma Trail.mono {Q : Z → Z → C → Prop} (p : Trail R x y s)
    (h : ∀ a b c, R a b c → Q a b c) : Trail Q x y s := by
  induction p with
  | nil => exact .nil _
  | cons e _ fresh ih => exact .cons (h _ _ _ e) ih fresh

lemma Trail.append (p : Trail R x y s) (q : Trail R y z t)
    (h : Disjoint s t) : Trail R x z (s ∪ t) := by
  induction p with
  | nil => simpa
  | cons e _ fresh ih =>
    rw [insert_union]
    rw [disjoint_insert_left] at h
    exact .cons e (ih q h.2) (by simp [fresh, h.1])

/-- A forbidden arrival on the reversed walk is a forbidden departure
on the original one. Keep track of the other endpoint too. -/
lemma Trail.reverse {g : Finset Z}
    (p : Trail (avoid (flip R) g) x y s) (hx : x ∉ g) :
    Trail (avoid R g) y x s := by
  induction p with
  | nil => exact .nil _
  | @cons a b z c s e _ fresh ih =>
    have q : Trail (avoid R g) b a {c} := .cons ⟨e.1, hx⟩ (.nil a) (by simp)
    simpa [union_comm] using (ih e.2).append q (by simpa)

lemma Trail.labels {u : Finset C} (p : Trail R x y s)
    (h : ∀ a b c, R a b c → c ∈ u) : s ⊆ u := by
  induction p with
  | nil => simp
  | cons e _ _ ih => exact insert_subset (h _ _ _ e) ih

/-- Some subfamily of size at most m covers H points. -/
lemma thin {S T : Finset Z} {P : Z → Z → Prop} {L m H : ℕ} (hL : 0 < L)
    (hs : #S ≤ L * m) (ht : L * H ≤ #T) (hp : ∀ y ∈ T, ∃ x ∈ S, P x y) :
    ∃ B ⊆ S, #B ≤ m ∧ ∃ A ⊆ T, H ≤ #A ∧ ∀ y ∈ A, ∃ x ∈ B, P x y := by
  induction L generalizing S T with
  | zero => omega
  | succ L ih =>
    rw [Nat.succ_mul] at hs ht
    by_cases small : #S ≤ m
    · exact ⟨S, Subset.rfl, small, T, Subset.rfl, by omega, hp⟩
    obtain ⟨B,hB,cB⟩ := exists_subset_card_eq (le_of_not_ge small)
    let A := T.filter fun y => ∃ x ∈ B, P x y
    by_cases ha : H ≤ #A
    · exact ⟨B,hB,cB.le,A,filter_subset _ _,ha,fun y hy => (mem_filter.mp hy).2⟩
    have cp : ∀ y ∈ T \ A, ∃ x ∈ S \ B, P x y := by
      intro y hy
      obtain ⟨hy',hn⟩ := mem_sdiff.mp hy
      obtain ⟨x,hx,p⟩ := hp y hy'
      exact ⟨x, mem_sdiff.mpr ⟨hx,fun h => hn (mem_filter.mpr ⟨hy',x,h,p⟩)⟩, p⟩
    have pos : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; simp at hs; omega)
    obtain ⟨B',hb,cb,A',ha',ca,pp⟩ := ih pos
      (by rw [card_sdiff_of_subset hB]; omega)
      (by rw [card_sdiff_of_subset (show A ⊆ T from filter_subset _ _)]; omega) cp
    exact ⟨B',hb.trans sdiff_subset,cb,A',ha'.trans sdiff_subset,ca,pp⟩

/-- Every H sources can reach all but E targets in two steps,
with vertex exclusions and label exclusions of size at most f. -/
def Fans (R : Z → Z → C → Prop) (W : Finset Z) (H E f : ℕ) : Prop :=
  ∀ (A : Finset Z), A ⊆ W → H ≤ #A →
  ∀ (F : Z → Finset C) (G : Z → Finset Z),
  (∀ a ∈ A, #(F a) ≤ f) → (∀ a ∈ A, #(G a) ≤ f) →
  ∃ B ⊆ W, #W ≤ #B + E ∧
    ∀ b ∈ B, ∃ a ∈ A, ∃ s, Trail (avoid R (G a)) a b s ∧ Disjoint s (F a) ∧ #s ≤ 2

def can (R : Z → Z → C → Prop) (G : Z → Finset Z) (n : ℕ) (x y : Z) :=
  ∃ s, Trail (avoid R (G x)) x y s ∧ #s ≤ n

variable {W : Finset Z} {H E f L : ℕ}

lemma Fans.extend (h : Fans R W H E f) {n : ℕ} (hn : n ≤ f)
    {G : Z → Finset Z} (hg : ∀ x, #(G x) ≤ f)
    {S A : Finset Z} (ha : A ⊆ W) (ca : H ≤ #A)
    (p : ∀ y ∈ A, ∃ x ∈ S, can R G n x y) :
    ∃ T ⊆ W, #W ≤ #T + E ∧ ∀ z ∈ T, ∃ x ∈ S, can R G (n+2) x z := by
  unfold can at p
  choose! g hS r path bound using p
  obtain ⟨T,ht,ct,q⟩ := h A ha ca r (fun y => G (g y))
    (fun y hy => (bound y hy).trans hn) (fun y _ => hg _)
  refine ⟨T,ht,ct,fun z hz => ?_⟩
  obtain ⟨y,hy,s,walk,d,cs⟩ := q z hz
  exact ⟨g y,hS y hy,_,(path y hy).append walk d.symm,
    (card_union_le _ _).trans (Nat.add_le_add (bound y hy) cs)⟩

lemma Fans.shrink (h : Fans R W H E f) (hL : 0 < L) (size : L * H + E ≤ #W)
    {G : Z → Finset Z} (hg : ∀ x, #(G x) ≤ f)
    {i m : ℕ} (hi : 2*i ≤ f)
    {S T : Finset Z} (hs : #S ≤ L^i * m)
    (ht : T ⊆ W) (ct : #W ≤ #T + E) {n : ℕ} (hn : n + 2*i ≤ f)
    (p : ∀ y ∈ T, ∃ x ∈ S, can R G n x y) :
    ∃ B ⊆ S, #B ≤ m ∧ ∃ A ⊆ W, #W ≤ #A + E ∧
      ∀ y ∈ A, ∃ x ∈ B, can R G (n + 2*i) x y := by
  induction i generalizing S T n with
  | zero => exact ⟨S,Subset.rfl,by simpa using hs,T,ht,ct,by simpa using p⟩
  | succ i ih =>
    rw [pow_succ', mul_assoc] at hs
    obtain ⟨B,hB,cB,A,hA,cA,p'⟩ := thin (H := H) hL hs (by omega) p
    obtain ⟨T',ht',ct',p''⟩ := h.extend (by omega) hg (hA.trans ht) cA p'
    obtain ⟨D,hD,cD,rest⟩ := ih (by omega) cB ht' ct' (by omega) p''
    rw [show n + 2*(i+1) = n+2+2*i by omega]
    exact ⟨D,hD.trans hB,cD,rest⟩

/-- Outside fewer than H exceptions, reach is large even after
the adversary chooses a forbidden vertex set for that individual root. -/
def good (R : Z → Z → C → Prop) (W : Finset Z) (E f n : ℕ) (x : Z) :=
  ∀ g : Finset Z, #g ≤ f →
    ∃ A ⊆ W, #W ≤ #A + E ∧ ∀ y ∈ A, ∃ s, Trail (avoid R g) x y s ∧ #s ≤ n

theorem Fans.few_bad (h : Fans R W H E f) (hL : 0 < L) (size : L * H + E ≤ #W)
    (hH : 0 < H) {i : ℕ} (hi : 2+2*i ≤ f) (grow : #W ≤ L^i) :
    #(W.filter fun x => ¬ good R W E f (2+2*i) x) < H := by
  let S := W.filter fun x => ¬ good R W E f (2+2*i) x
  by_contra! hS
  have bad : ∀ x ∈ S, ∃ g : Finset Z, #g ≤ f ∧
      ¬ ∃ A ⊆ W, #W ≤ #A + E ∧ ∀ y ∈ A, ∃ s, Trail (avoid R g) x y s ∧ #s ≤ 2+2*i := by
    intro x hx
    exact not_forall.mp (mem_filter.mp hx).2 |>.imp fun _ hg => not_imp.mp hg
  choose! G cG ng using bad
  let F (x : Z) := if x ∈ S then G x else ∅
  have cf : ∀ x, #(F x) ≤ f := by
    intro x
    unfold F
    split
    · exact cG x ‹_›
    · simp
  have h0 := h.extend (n := 0) (Nat.zero_le _) cf (S := S)
    (show S ⊆ W from filter_subset _ _) hS
    (fun x hx => ⟨x,hx,∅,.nil _,le_rfl⟩)
  obtain ⟨T,ht,ct,p⟩ := h0
  have cg : #S ≤ L^i * 1 := by simpa using (card_le_card (show S ⊆ W from filter_subset _ _)).trans grow
  obtain ⟨B,bS,cb,A,aW,ca,q⟩ := h.shrink hL size cf (by omega : 2*i ≤ f) cg ht ct (by omega) p
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #A by nlinarith)
  obtain ⟨x,hx,_⟩ := q y hy
  apply ng x (bS hx)
  refine ⟨A,aW,ca,fun z hz => ?_⟩
  obtain ⟨u,hu,s,ps,cs⟩ := q z hz
  have : u = x := card_le_one.mp cb u hu x hx
  subst u
  exact ⟨s,by simpa [F,bS hx] using ps,by omega⟩

end Alspach
