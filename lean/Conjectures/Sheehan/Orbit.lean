import Conjectures.Sheehan.Seed

/-! # Orbit closure

It suffices to check stars with one canonical input and binary
operations with one canonical input and one relative orientation.
The labels on the output witness are existential and need not agree
with either of those on the inputs.
-/

namespace Sheehan.Sheet
open Cube Finset

def Block.boundary (a : Block) := a.bag.toFinset

abbrev Book := Block → Prop

def library (L : Book) : Library X := fun B d p =>
  ∃ a, L a ∧ ∃ e : Rot, a.boundary.image e = B ∧ move e a.d = d ∧
    ∃ q, In a.main q ∧ push e q = p

variable {L : Book} {p q : Prof} {B C : Bag} {d r : Deg} {a b : Block}
    {e : Rot} {x : X} {K : Edges X}

theorem image_mul (e f : Rot) (B : Bag) : (B.image f).image e = B.image (e*f) := by
  rw [image_image]; rfl

theorem in_book (ha : L a) (hp : In a.main p) (e : Rot) :
    library L (a.boundary.image e) (move e a.d) (push e p) :=
  ⟨a,ha,e,rfl,rfl,p,hp,rfl⟩

theorem library.turn_ok (h : library L B d p) (e : Rot) :
    library L (B.image e) (move e d) (push e p) := by
  obtain ⟨a,ha,f,rfl,rfl,q,hq,rfl⟩ := h
  rw [image_mul]
  exact in_book ha hq (e*f)

lemma rotate_cover (h : Covered (library L B d) p) (e : Rot) :
    Covered (library L (B.image e) (move e d)) (push e p) :=
  cover_push e h fun _ w => library.turn_ok w e

def Pair (L : Book) (B : Bag) (d r : Deg) (p q : Prof) :=
  (∀ y, d y + r y ≤ 4) → (B.card = 5 → ∃ y ∈ B, r y = 0) →
  Covered (library L B (d+r)) (screen B (merge (d+r) p q))

lemma Pair.rotate (e : Rot) (h : Pair L B d r p q) :
    Pair L (B.image e) (move e d) (move e r) (push e p) (push e q) := by
  intro lim pad
  have res := rotate_cover (h (fun y => by simpa using lim (e y)) (by
    intro full
    obtain ⟨x,hx,z⟩ := pad (by rwa [card_image_of_injective B e.injective])
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨y,hy,by simpa using z⟩)) e
  rwa [push_screen,push_merge,move_add] at res

def Spoke (L : Book) (A : Bag) (r : Deg) (q : Prof) :=
  ∀ (B C : Bag) (x : X) (K : Edges X), A = insert x C →
    B.card ≤ 5 → C ⊆ B → x ∉ B → Simple K → (∀ e ∈ K, x ∈ e ∧ e ⊆ insert x C) →
    r x + deg K x = 4 → (∀ y, trim B (r + face K (insert x C)) y ≤ 4) →
    Covered (library L B (trim B (r + face K (insert x C))))
      (screen B (rebag B (merge (r + face K (insert x C)) q (table K (insert x C)))))

lemma Spoke.rotate (e : Rot) (h : Spoke L B r q) :
    Spoke L (B.image e) (move e r) (push e q) := by
  intro D C x K eq size sub xD simple shape full lim
  have k : LocalTo (insert x C) K := fun a ha => (shape a ha).2
  have hi (A : Bag) : (A.image e).image e.symm = A := by simp [image_image,Function.comp_def]
  have hi' (A : Bag) : (A.image e.symm).image e = A := by simp [image_image,Function.comp_def]
  have inv : B = insert (e.symm x) (C.image e.symm) := by
    simpa only [hi,image_insert] using congrArg (Finset.image e.symm) eq
  have invK : relabel e (relabel e.symm K) = K := by
    simp [relabel,image_image,Function.comp_def,hi']
  have invb : insert (e.symm x) (C.image e.symm) = (insert x C).image e.symm :=
    (image_insert ..).symm
  have k' : LocalTo (insert (e.symm x) (C.image e.symm)) (relabel e.symm K) := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    rw [invb]
    exact image_subset_image (k _ hu)
  have mv := move_face e _ k'
  rw [invK,invb,hi'] at mv
  have res := h (D.image e.symm) (C.image e.symm) (e.symm x) (relabel e.symm K) inv
    (card_image_le.trans size) (image_subset_image sub) (by simpa using xD)
    (by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      rw [card_image_of_injective _ e.symm.injective,simple u hu])
    (by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      exact ⟨mem_image_of_mem _ (shape u hu).1,k' _ (mem_image_of_mem _ hu)⟩)
    (by
      rw [← (k.degrees e.symm.injective.injOn).eq x (mem_insert_self ..)]
      exact full)
    (by
      intro y
      have hh := lim (e y)
      have ee := congrFun mv (e y)
      simp only [move_at] at ee
      have hh' : y ∈ D.image e.symm ↔ e y ∈ D := by
        constructor
        · intro hy
          obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
          simpa using ha
        · intro hy
          exact mem_image.mpr ⟨e y,hy,e.symm_apply_apply _⟩
      simpa only [trim,hh',Pi.add_apply,move_at,invb,ee] using hh)
  have res' := rotate_cover res e
  rw [push_screen,push_rebag,push_merge,push_table e _ k',move_trim,move_add,invb,
      invK,hi',hi'] at res'
  simpa only [mv] using res'

structure OrbitClosed (L : Book) : Prop where
  fits : ∀ a, L a → a.boundary.card ≤ 5 ∧ (∀ x ∉ a.boundary, a.d x = 0) ∧
    ∀ r ∈ a.main.rows, Blue r.key.sig
  leaf : ∀ B : Bag, B.card ≤ 5 → library L B 0 (table ∅ B)
  unary : ∀ a, L a → ∀ p, In a.main p → Spoke L a.boundary a.d p
  binary : ∀ a b, L a → L b → ∀ e : Rot, b.boundary.image e = a.boundary →
    ∀ p q, In a.main p → In b.main q → Pair L a.boundary a.d (move e b.d) p (push e q)
  root : ∀ a, L a → a.boundary.card = 2 → ¬∀ x ∈ a.boundary, a.d x = 3

theorem OrbitClosed.split (h : OrbitClosed L) : SplitClosed (library L) := by
  have props : ∀ {B d p}, library L B d p → (B : Bag).card ≤ 5 ∧
      (∀ x ∉ B, d x = 0) ∧ Stable p ∧ Atomic p ∧ Supports Blue p := by
    rintro B d p ⟨a,ha,e,rfl,rfl,q,⟨i,hi,rfl⟩,rfl⟩
    obtain ⟨sz,supp,blue⟩ := h.fits a ha
    refine ⟨card_image_le.trans sz,?_,stable_push e (stable _ _),atom_push e (atomic _ _),
      support_push e (supports blue _)⟩
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [move_at]
    exact supp x (by simpa using hy)
  refine ⟨fun h => props h,?_,?_,?_,?_⟩
  · intro B size f hf
    have mem := h.leaf B size
    obtain ⟨_,_,st,at',_⟩ := props mem
    exact ⟨_,mem,st,at',hf.1,fun _ => min_le_right ..⟩
  · rintro B C x r K p size sub hx sk shape full lim ⟨a,ha,e,eq,rfl,q,hq,rfl⟩
    exact (h.unary a ha _ hq).rotate e B C x K eq size sub hx sk shape full lim
  · rintro B d r p q lim pad ⟨a,ha,e,rfl,rfl,u,hu,rfl⟩ ⟨b,hb,f,eq,rfl,v,hv,rfl⟩
    have rel : b.boundary.image (e⁻¹*f) = a.boundary := by
      rw [← image_mul,eq,image_mul,inv_mul_cancel]
      simp
    have res := (h.binary a b ha hb _ rel u v hu hv).rotate e
    rw [← move_mul,← push_mul,mul_inv_cancel_left] at res
    exact res lim pad
  · rintro B p sz ⟨a,ha,e,rfl,eq,_⟩
    rw [card_image_of_injective _ e.injective] at sz
    exfalso
    apply h.root a ha sz
    intro x hx
    simpa [rootDegree,mem_image_of_mem e hx,hx] using congrFun eq (e x)

end Sheehan.Sheet
