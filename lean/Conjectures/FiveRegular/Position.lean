import Conjectures.FiveRegular.Tour

/-! Arrange a split double, if any, at spoke 11. Then choose
the order of the triple, its scalar unit and the order on 11. -/
namespace FiveRegular.Voltage.Quinary
open Cyclic (Vert Edge)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Dbl := Fin 8
def main (i : Dbl) : Edge := [11,12,13,14,1,3,6,7].getD i.val 0
def aux (i : Dbl) : Edge := [16,17,18,19,21,22,23,24].getD i.val 0

def lead (i : Dbl) : Tour :=
  [⟨fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24].getD x.val 0⟩,
   ⟨fun x => [5, 8, 6, 9, 7, 0, 3, 1, 4, 2].getD x.val 0,
   fun x => [8, 6, 9, 7, 5, 0, 3, 1, 4, 2, 10, 13, 11, 14, 12, 15, 18, 16, 19, 17, 20, 23, 24, 22, 21].getD x.val 0,
   fun x => [5, 7, 9, 6, 8, 4, 1, 3, 0, 2, 10, 12, 14, 11, 13, 15, 17, 19, 16, 18, 20, 24, 23, 21, 22].getD x.val 0⟩,
   ⟨fun x => [5, 7, 9, 6, 8, 0, 2, 4, 1, 3].getD x.val 0,
   fun x => [5, 7, 9, 6, 8, 4, 1, 3, 0, 2, 10, 12, 14, 11, 13, 15, 17, 19, 16, 18, 20, 24, 23, 21, 22].getD x.val 0,
   fun x => [8, 6, 9, 7, 5, 0, 3, 1, 4, 2, 10, 13, 11, 14, 12, 15, 18, 16, 19, 17, 20, 23, 24, 22, 21].getD x.val 0⟩,
   ⟨fun x => [0, 4, 3, 2, 1, 5, 9, 8, 7, 6].getD x.val 0,
   fun x => [4, 3, 2, 1, 0, 8, 7, 6, 5, 9, 10, 14, 13, 12, 11, 15, 19, 18, 17, 16, 20, 22, 21, 24, 23].getD x.val 0,
   fun x => [4, 3, 2, 1, 0, 8, 7, 6, 5, 9, 10, 14, 13, 12, 11, 15, 19, 18, 17, 16, 20, 22, 21, 24, 23].getD x.val 0⟩,
   ⟨fun x => [0, 1, 6, 9, 4, 5, 2, 8, 7, 3].getD x.val 0,
   fun x => [0, 11, 9, 14, 4, 8, 12, 13, 5, 2, 10, 1, 6, 7, 3, 15, 21, 23, 24, 22, 20, 16, 19, 17, 18].getD x.val 0,
   fun x => [0, 11, 9, 14, 4, 8, 12, 13, 5, 2, 10, 1, 6, 7, 3, 15, 21, 23, 24, 22, 20, 16, 19, 17, 18].getD x.val 0⟩,
   ⟨fun x => [0, 4, 9, 6, 1, 5, 3, 7, 8, 2].getD x.val 0,
   fun x => [4, 14, 9, 11, 0, 5, 13, 12, 8, 2, 10, 3, 7, 6, 1, 15, 22, 24, 23, 21, 20, 19, 16, 18, 17].getD x.val 0,
   fun x => [4, 14, 9, 11, 0, 5, 13, 12, 8, 2, 10, 3, 7, 6, 1, 15, 22, 24, 23, 21, 20, 19, 16, 18, 17].getD x.val 0⟩,
   ⟨fun x => [5, 8, 3, 2, 7, 0, 6, 4, 1, 9].getD x.val 0,
   fun x => [8, 13, 2, 12, 5, 4, 11, 14, 0, 9, 10, 6, 3, 1, 7, 15, 23, 22, 21, 24, 20, 18, 17, 16, 19].getD x.val 0,
   fun x => [8, 13, 2, 12, 5, 4, 11, 14, 0, 9, 10, 6, 3, 1, 7, 15, 23, 22, 21, 24, 20, 18, 17, 16, 19].getD x.val 0⟩,
   ⟨fun x => [5, 7, 2, 3, 8, 0, 9, 1, 4, 6].getD x.val 0,
   fun x => [5, 12, 2, 13, 8, 0, 14, 11, 4, 9, 10, 7, 1, 3, 6, 15, 24, 21, 22, 23, 20, 17, 18, 19, 16].getD x.val 0,
   fun x => [5, 12, 2, 13, 8, 0, 14, 11, 4, 9, 10, 7, 1, 3, 6, 15, 24, 21, 22, 23, 20, 17, 18, 19, 16].getD x.val 0⟩].getD i.val (Tour.mk id id id)

def orderT (i : Fin 6) : Tour :=
  [⟨fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24].getD x.val 0⟩,
   ⟨fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 16, 17, 18, 19, 15, 21, 22, 23, 24].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 16, 17, 18, 19, 15, 21, 22, 23, 24].getD x.val 0⟩,
   ⟨fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 11, 12, 13, 14, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 11, 12, 13, 14, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24].getD x.val 0⟩,
   ⟨fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 11, 12, 13, 14, 20, 16, 17, 18, 19, 10, 21, 22, 23, 24].getD x.val 0⟩,
   ⟨fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 11, 12, 13, 14, 20, 16, 17, 18, 19, 10, 21, 22, 23, 24].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24].getD x.val 0⟩,
   ⟨fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 11, 12, 13, 14, 15, 16, 17, 18, 19, 10, 21, 22, 23, 24].getD x.val 0⟩].getD i.val (Tour.mk id id id)

def flipD : Tour := ⟨fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 12, 13, 14, 15, 11, 17, 18, 19, 20, 21, 22, 23, 24].getD x.val 0,
   fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 12, 13, 14, 15, 11, 17, 18, 19, 20, 21, 22, 23, 24].getD x.val 0⟩

set_option maxHeartbeats 3000000 in
private theorem valid : (∀ i, Valid (lead i)) ∧ (∀ i, Valid (orderT i)) ∧ Valid flipD := by
  decide +kernel

def focus (s : Edge → F) := s 16 = s 11 → ∀ i, s (aux i) = s (main i)

theorem position (s : Edge → F) (h : Lost s) :
    ∃ t, Lost t ∧ focus t := by
  by_cases a : ∀ i, s (aux i) = s (main i)
  · exact ⟨s,h,fun _ => a⟩
  rw [not_forall] at a
  obtain ⟨i,hi⟩ := a
  refine ⟨_,travel s h _ (valid.1 i),?_⟩
  have H := (show ∀ j, (lead j).b 16 = aux j ∧ (lead j).b 11 = main j ∧
    rev (lead j) (aux j) = rev (lead j) (main j) by decide +kernel) i
  intro he
  unfold follow at he
  rw [H.1,H.2.1,H.2.2] at he
  split at he <;> exact (hi (by simpa using he)).elim

private def fake (x y z : F) (e : Edge) := if e = 10 then x else if e = 15 then y else z
private def shape (s : Edge → F) := s 15 ≠ s 10 ∧
  (s 20 = s 10 ∨ s 20 - s 10 = -(s 15 - s 10))
private instance (s : Edge → F) : Decidable (shape s) := by unfold shape; infer_instance

private theorem arrange : ∀ x y z, ¬(x = y ∧ y = z) →
    ∃ i, shape (follow (orderT i) (fake x y z)) := by decide +kernel

private theorem fixD : ∀ i j, (orderT i).b (aux j) = aux j ∧
    (orderT i).b (main j) = main j ∧ rev (orderT i) (aux j) = false ∧
    rev (orderT i) (main j) = false := by decide +kernel

private theorem unit (s : Edge → F) (h : Lost s) (a : focus s) :
    ∃ t, Lost t ∧ focus t ∧ t 15 - t 10 = 1 ∧ (t 20 - t 10 = 0 ∨ t 20 - t 10 = -1) := by
  have ne : ¬(s 10 = s 15 ∧ s 15 = s 20) := by
    rintro ⟨x,y⟩
    apply h.1.1
    refine ⟨fun v => if v = 5 then s 20 else 0,?_⟩
    intro e he
    have H := (show ∀ e, triple e → B.src e = 0 ∧ B.dst e = 5 by decide) e he
    change (if B.src e = 5 then s 20 else 0) + s e = if B.dst e = 5 then s 20 else 0
    rw [H.1,H.2]
    rcases he with rfl|rfl|rfl <;> simp [x,y]
  obtain ⟨i,hi⟩ := arrange _ _ _ ne
  let t := follow (orderT i) s
  have eq (e : Edge) (he : triple e) :
      follow (orderT i) (fake (s 10) (s 15) (s 20)) e = t e := by
    have H := (show ∀ j e, triple e → triple ((orderT j).b e) by decide +kernel) i e he
    have hh : fake (s 10) (s 15) (s 20) ((orderT i).b e) = s ((orderT i).b e) := by
      generalize (orderT i).b e = u at H ⊢
      rcases H with rfl|rfl|rfl <;> rfl
    simp only [t,follow,hh]
  unfold shape at hi
  rw [eq 10 (by decide),eq 15 (by decide),eq 20 (by decide)] at hi
  let r := (t 15 - t 10)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hi.1)
  have one : r * (t 15 - t 10) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hi.1)
  refine ⟨_,multiply _ (travel _ h _ (valid.2.1 i)) r hr,?_,?_,?_⟩
  · have hf (j : Dbl) : t (aux j) = s (aux j) ∧ t (main j) = s (main j) := by
      obtain ⟨x,y,u,v⟩ := fixD i j
      simp [t,follow,x,y,u,v]
    change r * t (aux 0) = r * t (main 0) → ∀ j, r * t (aux j) = r * t (main j)
    intro he j
    rw [(hf 0).1,(hf 0).2] at he
    rw [(hf j).1,(hf j).2,a (mul_left_cancel₀ hr he)]
  · exact (mul_sub _ _ _).symm.trans one
  · change r * t 20 - r * t 10 = 0 ∨ r * t 20 - r * t 10 = -1
    rw [← mul_sub]
    rcases hi.2 with he|he
    · simp [he]
    · rw [he,mul_neg,one]
      exact Or.inr rfl

def Normal (s : Edge → F) :=
  focus s ∧ s 15 - s 10 = 1 ∧ (s 20 - s 10 = 0 ∨ s 20 - s 10 = -1) ∧
  (s 16 - s 11 = 0 ∨ s 16 - s 11 = 1 ∨ s 16 - s 11 = 2)

theorem normal (s : Edge → F) (h : Lost s) : ∃ t, Lost t ∧ Normal t := by
  obtain ⟨s,h,a⟩ := position s h
  obtain ⟨s,h,a,b,c⟩ := unit s h a
  have H := (show ∀ x y : F, (x-y=0 ∨ x-y=1 ∨ x-y=2) ∨
    (x ≠ y ∧ (y-x=1 ∨ y-x=2)) by decide +kernel) (s 16) (s 11)
  rcases H with d|⟨d,e⟩
  · exact ⟨s,h,a,b,c,d⟩
  · let t := follow flipD s
    refine ⟨t,travel s h _ valid.2.2,?_,b,c,?_⟩
    · exact fun he => (d he.symm).elim
    · exact Or.inr e

end FiveRegular.Voltage.Quinary
