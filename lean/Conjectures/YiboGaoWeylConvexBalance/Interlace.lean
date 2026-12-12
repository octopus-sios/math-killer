import Conjectures.YiboGaoWeylConvexBalance.Walk
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

/-! # Two interleaved columns

Alternation alone implies the unit-step rule for *every* initial
segment of their union, including the empty and full segments.
-/

namespace YiboGaoWeylConvexBalance.Path

open Walls Ideals Finset
noncomputable section
open Classical

variable {X : Type} [LinearOrder X]


def Sep (A B : Finset X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → ∃ z ∈ B, x < z ∧ z < y

def Prior (A B : Finset X) := ∀ y ∈ A, ∃ z ∈ B, z < y

lemma sep_bound (A B : Finset X) (s : Sep A B) (e : ℕ) (h : e = 0 → Prior A B) :
    A.card ≤ B.card + e := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases small : A.card ≤ e
    · omega
    obtain ⟨y,hy,hy'⟩ := A.exists_max_image id (card_pos.mp (by omega))
    have top (x) (hx : x ∈ A.erase y) : x < y :=
      lt_of_le_of_ne (hy' x (mem_of_mem_erase hx)) (mem_erase.mp hx).1
    obtain ⟨z,hz,hzy,hz'⟩ : ∃ z ∈ B, z < y ∧ ∀ x ∈ A.erase y, x < z := by
      by_cases ne : (A.erase y).Nonempty
      · obtain ⟨x,hx,max⟩ := (A.erase y).exists_max_image id ne
        obtain ⟨z,hz,hxz,hzy⟩ := s x (mem_of_mem_erase hx) y hy (top x hx)
        exact ⟨z,hz,hzy,fun w hw => lt_of_le_of_lt (max w hw) hxz⟩
      · have := card_erase_add_one hy
        have empty := not_nonempty_iff_eq_empty.mp ne
        rw [empty,card_empty] at this
        obtain ⟨z,hz,hzy⟩ := h (by omega) y hy
        exact ⟨z,hz,hzy,by simp [empty]⟩
    have le := ih _ (erase_ssubset hy) (B.erase z) (by
      intro a ha b hb ab
      obtain ⟨c,hc,ac,cb⟩ := s a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ab
      exact ⟨c,mem_erase.mpr ⟨(cb.trans (hz' _ hb)).ne,hc⟩,ac,cb⟩)
      (by
        intro he a ha
        obtain ⟨c,hc,lt⟩ := h he a (mem_of_mem_erase ha)
        exact ⟨c,mem_erase.mpr ⟨(lt.trans (hz' _ ha)).ne,hc⟩,lt⟩)
    have := card_erase_add_one hy
    have := card_erase_add_one hz
    omega

def jump (A B : Finset X) : ℕ := if Prior A B then 0 else 1

def Begins (A : Finset X) (P : X → Prop) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → P y → P x

lemma initial_step (A B : Finset X) (ab : Sep A B) (ba : Sep B A) (dis : Disjoint A B)
    (P : X → Prop) [DecidablePred P] (h : Begins (A ∪ B) P) :
    (A.filter P).card ≤ (B.filter P).card + jump A B ∧
    (B.filter P).card + jump A B ≤ (A.filter P).card + 1 := by
  have aux (U V : Finset X) (uv : Sep U V) (eq : U ∪ V = A ∪ B) (e : ℕ)
      (prior : e = 0 → Prior U V) : (U.filter P).card ≤ (V.filter P).card + e := by
    rw [← eq] at h
    apply sep_bound
    · intro x hx y hy lt
      obtain ⟨z,hz,xz,zy⟩ := uv _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 lt
      exact ⟨z,mem_filter.mpr ⟨hz,h _ (mem_union_right _ hz) _
        (mem_union_left _ (mem_filter.mp hy).1) zy (mem_filter.mp hy).2⟩,xz,zy⟩
    · intro he y hy
      obtain ⟨z,hz,zy⟩ := prior he _ (mem_filter.mp hy).1
      exact ⟨z,mem_filter.mpr ⟨hz,h _ (mem_union_right _ hz) _
        (mem_union_left _ (mem_filter.mp hy).1) zy (mem_filter.mp hy).2⟩,zy⟩
  unfold jump
  split
  · next p => exact ⟨aux A B ab rfl 0 (fun _ => p),aux B A ba (union_comm ..) 1 (by simp)⟩
  · next p =>
    have pb : Prior B A := by
      unfold Prior at p; push Not at p
      obtain ⟨x,hx,first⟩ := p
      intro y hy
      exact ⟨x,hx,lt_of_le_of_ne (first y hy)
        (by intro eq; subst y; exact disjoint_left.mp dis hx hy)⟩
    have := aux B A ba (union_comm ..) 0 (fun _ => pb)
    exact ⟨aux A B ab rfl 1 (by simp),by omega⟩

def idx (A : Finset X) (x : X) := (A.filter (· < x)).card

lemma idx_lt {A : Finset X} {x : X} (hx : x ∈ A) : idx A x < A.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => (lt_irrefl x) (mem_filter.mp (h hx)).2⟩

lemma idx_strict {A : Finset X} {x y : X} (hx : x ∈ A) (lt : x < y) : idx A x < idx A y := by
  apply card_lt_card
  exact ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 lt⟩,fun h =>
    (lt_irrefl x) (mem_filter.mp (h (mem_filter.mpr ⟨hx,lt⟩))).2⟩

lemma idx_inj (A : Finset X) : Set.InjOn (idx A) ↑A := by
  intro x hx y hy eq
  rcases lt_trichotomy x y with lt|rfl|gt
  · exact False.elim ((idx_strict hx lt).ne eq)
  · rfl
  · exact False.elim ((idx_strict hy gt).ne eq.symm)

lemma image_idx (A : Finset X) : A.image (idx A) = range A.card := by
  refine eq_of_subset_of_card_le ?_ (by rw [card_range,card_image_iff.mpr (idx_inj A)])
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  exact mem_range.mpr (idx_lt hx)

lemma idx_filter (A : Finset X) {n : ℕ} (h : n ≤ A.card) :
    (A.filter (fun x => idx A x < n)).card = n := by
  have he : (A.filter (fun x => idx A x < n)).image (idx A) = range n := by
    ext k
    simp only [mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨x,⟨_,lt⟩,rfl⟩; exact lt
    · intro lt
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (show k ∈ A.image (idx A) by
        rw [image_idx]; exact mem_range.mpr (lt.trans_le h))
      exact ⟨x,⟨hx,lt⟩,rfl⟩
  have e := congrArg Finset.card he
  rwa [card_image_iff.mpr ((idx_inj A).mono (filter_subset _ _)),card_range] at e

lemma idx_begins {A : Finset X} {P : X → Prop} [DecidablePred P]
    (h : Begins A P) {x : X} (hx : x ∈ A) :
    P x ↔ idx A x < (A.filter P).card := by
  constructor
  · intro hp
    apply card_lt_card
    exact ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
      h _ (mem_filter.mp hz).1 _ hx (mem_filter.mp hz).2 hp⟩,fun sub =>
      (lt_irrefl x) (mem_filter.mp (sub (mem_filter.mpr ⟨hx,hp⟩))).2⟩
  · contrapose!
    intro hp
    apply card_le_card
    intro z hz
    obtain ⟨hz,hit⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,by
      rcases lt_trichotomy z x with lt|rfl|gt
      · exact lt
      · contradiction
      · exact False.elim (hp (h x hx z hz gt hit))⟩

end

end YiboGaoWeylConvexBalance.Path
