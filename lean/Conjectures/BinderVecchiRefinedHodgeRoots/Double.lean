import Conjectures.BinderVecchiRefinedHodgeRoots.Flats

namespace BinderVecchiRefinedHodgeRoots.Example
noncomputable section
open Classical Function Set
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E : Type} (M : Flats E 4)

def rect (A B : Set E) (i : ℕ) : Set (Option (E ⊕ E))
  | none => i = 1
  | some (.inl x) => x ∈ A
  | some (.inr x) => x ∈ B

@[simp] theorem rect_zero (A B : Set E) (i : ℕ) : none ∈ rect A B i ↔ i = 1 := Iff.rfl
@[simp] theorem rect_left (A B : Set E) (i : ℕ) (x : E) :
    some (.inl x) ∈ rect A B i ↔ x ∈ A := Iff.rfl
@[simp] theorem rect_right (A B : Set E) (i : ℕ) (x : E) :
    some (.inr x) ∈ rect A B i ↔ x ∈ B := Iff.rfl

theorem sub_rect {A B C D : Set E} {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) :
    rect A B i ⊆ rect C D j ↔ A ⊆ C ∧ B ⊆ D ∧ i ≤ j := by
  constructor
  · intro s
    exact ⟨fun x h => @s (some (.inl x)) h, fun x h => @s (some (.inr x)) h,
      by have h : i = 1 → j = 1 := @s none; omega⟩
  rintro ⟨l,r,h⟩ (_ | (x | x)) m
  · change i = 1 at m
    change j = 1
    -- j is also at most one (see hypotheses).
    omega
  · exact l m
  · exact r m

inductive Tr : Set (Option (E ⊕ E)) → ℕ → Prop
| top : Tr univ 7
| box {A B : Set E} {a b i : ℕ} (p : M.has A a) (q : M.has B b)
    (u : i ≤ 1) (v : a+b+i < 7) : Tr (rect A B i) (a+b+i)

theorem box_ne {A B : Set E} {a b i : ℕ} (p : M.has A a) (q : M.has B b)
    (u : i ≤ 1) (v : a+b+i < 7) : rect A B i ≠ univ := by
  intro e
  have t : rect univ univ 1 ⊆ rect A B i := by rw [e]; exact subset_univ _
  obtain ⟨l,r,h⟩ := (sub_rect le_rfl u).mp t
  have g := M.grade M.top p l
  have k := M.grade M.top q r
  omega

theorem tr_grade {A B i j} (p : Tr M A i) (q : Tr M B j) (s : A ⊆ B) :
    i < j ∨ i = j ∧ A = B := by
  cases p with
  | top =>
    cases q with
    | top => exact .inr ⟨rfl,rfl⟩
    | box a b u v => exact (box_ne M a b u v (univ_subset_iff.mp s)).elim
  | @box X Y x y i a b u v =>
    cases q with
    | top => exact .inl v
    | @box U V w z j c d r _ =>
      obtain ⟨l,m,h⟩ := (sub_rect u r).mp s
      rcases M.grade a c l with e | ⟨rfl,rfl⟩ <;>
        rcases M.grade b d m with g | ⟨rfl,rfl⟩ <;> try exact .inl (by omega)
      by_cases e : i = j
      · subst j; exact .inr ⟨rfl,rfl⟩
      exact .inl (by omega)

def double : Flats (Option (E ⊕ E)) 7 where
  has := Tr M
  top := .top
  bot := by
    have e : rect (∅ : Set E) ∅ 0 = ∅ := by
      ext (_ | (_ | _)) <;> simp
    rw [← e]
    exact .box M.bot M.bot (by decide : 0 ≤ 1) (by decide)
  point := by
    rintro (_ | (x | x))
    · have e : rect (∅ : Set E) ∅ 1 = {none} := by
        ext (_ | (_ | _)) <;> simp
      rw [← e]
      exact .box M.bot M.bot le_rfl (by decide)
    · have e : rect {x} ∅ 0 = {some (.inl x)} := by
        ext (_ | (_ | _)) <;> simp
      rw [← e]
      exact .box (M.point x) M.bot (by decide : 0 ≤ 1) (by decide)
    · have e : rect ∅ {x} 0 = {some (.inr x)} := by
        ext (_ | (_ | _)) <;> simp
      rw [← e]
      exact .box M.bot (M.point x) (by decide : 0 ≤ 1) (by decide)
  grade := tr_grade M
  span := by
    intro A k p w h
    cases p with
    | top => exact (h trivial).elim
    | @box X Y a b i l r u v =>
      by_cases e : a+b+i+1 = 7
      · rw [e]
        refine ⟨_,.top,subset_univ _,trivial,?_⟩
        intro C k q s m
        rcases tr_grade M (.box l r u v) q s with lt | ⟨_,eq⟩
        · cases q <;> first | omega | exact Subset.rfl
        exact (h (eq.symm ▸ m)).elim
      rcases w with _ | (x | x)
      · have d : i = 0 := by change i ≠ 1 at h; omega
        subst i
        rw [Nat.add_zero]
        refine ⟨_,Tr.box (i := 1) (a := a) (b := b) l r le_rfl (by omega),
          (sub_rect u le_rfl).mpr ⟨Subset.rfl,Subset.rfl,by omega⟩,rfl,?_⟩
        intro C k q s m
        cases q with
        | top => exact subset_univ _
        | @box _ _ _ _ j _ _ g _ =>
          obtain ⟨A,B,_⟩ := (sub_rect u g).mp s
          exact (sub_rect le_rfl g).mpr ⟨A,B,(show j = 1 from m).ge⟩
      · obtain ⟨U,p,S,m,F⟩ := M.span l (a := x) h
        rw [show a+b+i+1 = a+1+b+i by omega]
        refine ⟨_,.box p r u (by omega),
          (sub_rect u u).mpr ⟨S,Subset.rfl,le_rfl⟩,m,?_⟩
        intro C k q s t
        cases q with
        | top => exact subset_univ _
        | box c _ g _ =>
          obtain ⟨A,B,J⟩ := (sub_rect u g).mp s
          exact (sub_rect u g).mpr ⟨F c A t,B,J⟩
      · obtain ⟨U,p,S,m,F⟩ := M.span r (a := x) h
        rw [show a+b+i+1 = a+(b+1)+i by omega]
        refine ⟨_,.box l p u (by omega),
          (sub_rect u u).mpr ⟨Subset.rfl,S,le_rfl⟩,m,?_⟩
        intro C k q s t
        cases q with
        | top => exact subset_univ _
        | box _ c g _ =>
          obtain ⟨A,B,J⟩ := (sub_rect u g).mp s
          exact (sub_rect u g).mpr ⟨A,F c B t,J⟩

end
end BinderVecchiRefinedHodgeRoots.Example
