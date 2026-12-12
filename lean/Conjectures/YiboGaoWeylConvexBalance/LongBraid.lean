import Conjectures.YiboGaoWeylConvexBalance.Canonical

/-!
# Pruning a distinguished longer braid in a canonical search

Slide the new top past the initial commuting segment. At that location
try to expose an alternating word by successive commutations. Success
would exhibit two reduced words with different projections to the pair
of letters. We need only this direction of the braid test.
-/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

abbrev Word (n : ℕ) := List (Fin n)

private lemma moves_prefix {a b : Word n} (e : Commutations M a b) (l : Word n) :
    Commutations M (l++a) (l++b) := by
  induction l with
  | nil => exact e
  | cons i l ih => exact .cons _ ih

private lemma moves_length {a b : Word n} (e : Commutations M a b) :
    a.length = b.length := by
  induction e with
  | refl | swap => rfl
  | cons _ _ ih => simp [ih]
  | trans _ _ ih jh => exact ih.trans jh

def proj (i j : Fin n) (a : Word n) := a.filter fun k => k == i || k == j

private lemma moves_proj {i j : Fin n} (dep : M i j ≠ 2) {a b : Word n}
    (e : Commutations M a b) : proj i j a = proj i j b := by
  unfold proj
  induction e with
  | refl => rfl
  | trans _ _ ih jh => exact ih.trans jh
  | cons _ _ ih => simp only [List.filter_cons,ih]
  | swap x y a h =>
    have yx := (M.symmetric y x).trans h
    simp only [List.filter_cons,Bool.or_eq_true,beq_iff_eq]
    split_ifs <;> first | rfl | (grind [CoxeterMatrix.diagonal])

/-- Remove i by commuting it to the front, if possible. -/
def pluck (M : CoxeterMatrix (Fin n)) (i : Fin n) : Word n → Option (Word n)
  | [] => none
  | j::a => if j = i then some a else if M i j = 2 then
      (pluck M i a).map (j :: ·) else none

private lemma pluck_ok {a b : Word n} {i : Fin n} (h : pluck M i a = some b) :
    Commutations M a (i::b) := by
  induction a generalizing b with
  | nil => simp [pluck] at h
  | cons j a ih =>
    rw [pluck] at h
    split at h
    · next eq => subst j; cases h; exact .refl _
    split at h
    · next dep =>
      cases e : pluck M i a with
      | none => simp [e] at h
      | some r =>
        rw [e] at h; cases h
        exact .trans (.cons _ (ih e)) (.swap j i _ ((M.symmetric j i).trans dep))
    · contradiction

def starts (M : CoxeterMatrix (Fin n)) : Word n → Word n → Bool
  | [],_ => true
  | i::l,a => match pluck M i a with
    | none => false
    | some b => starts M l b

private lemma starts_ok {l a : Word n} (h : starts M l a) :
    ∃ b, Commutations M a (l++b) := by
  induction l generalizing a with
  | nil => exact ⟨a,.refl _⟩
  | cons i l ih =>
    rw [starts] at h
    cases e : pluck M i a with
    | none => simp [e] at h
    | some b =>
      rw [e] at h
      obtain ⟨c,hc⟩ := ih h
      exact ⟨c,.trans (pluck_ok e) (.cons _ hc)⟩

def slide (M : CoxeterMatrix (Fin n)) (i : Fin n) : Word n → Word n
  | [] => []
  | j::a => if M i j = 2 then slide M i a else j::a

private lemma slide_ok (M : CoxeterMatrix (Fin n)) (i : Fin n) (a : Word n) :
    ∃ b, Commutations M (i::a) (b ++ i :: slide M i a) := by
  induction a with
  | nil => exact ⟨[],.refl _⟩
  | cons j a ih =>
    rw [slide]
    split
    · next dep =>
      obtain ⟨b,hb⟩ := ih
      exact ⟨j::b,.trans (.swap i j a dep) (.cons j hb)⟩
    · exact ⟨[],.refl _⟩

structure Bond (M : CoxeterMatrix (Fin n)) where
  left : Fin n
  right : Fin n
  dep : M left right ≠ 2
  diff : proj left right (braidWord M left right) ≠ proj left right (braidWord M right left)

namespace Bond

variable (b : Bond M)

def braid (i : Fin n) (a : Word n) :=
  let v := i :: slide M i a
  starts M (braidWord M b.left b.right) v || starts M (braidWord M b.right b.left) v

def clean : Word n → Prop
  | [] => True
  | i::a => clean a ∧ b.braid i a = false

theorem clean_of_fc {a : Word n} (l : Word n)
    (r : cs.IsReduced (l++a)) (fc : FullyCommutative cs (cs.wordProd (l++a))) :
    b.clean a := by
  induction a generalizing l with
  | nil => trivial
  | cons i a ih =>
    refine ⟨ih (l++[i]) (by simpa using r) (by simpa using fc),?_⟩
    obtain ⟨p,hp⟩ := slide_ok M i a
    have no (u v : Word n) (len : u.length = v.length)
        (eq : cs.wordProd u = cs.wordProd v)
        (diff : proj b.left b.right u ≠ proj b.left b.right v)
        (yes : starts M u (i :: slide M i a)) : False := by
      obtain ⟨s,h⟩ := starts_ok yes
      have move := moves_prefix (hp.trans (moves_prefix h p)) l
      have first := (selected_invariant cs move (fun _ => False)).1
      have second : cs.wordProd (l ++ (p ++ (v ++ s))) = cs.wordProd (l ++ i::a) := by
        rw [first]; simp only [wordProd_append,eq]
      have red : cs.IsReduced (l ++ (p ++ (v ++ s))) := by
        rw [CoxeterSystem.IsReduced,second,r.eq,moves_length move]
        simp [len]
      have e := (moves_proj b.dep move).symm.trans (moves_proj b.dep (fc _ _ r red rfl second))
      simp only [proj,List.filter_append,List.append_cancel_left_eq,List.append_cancel_right_eq] at e
      exact diff e
    have len : (braidWord M b.left b.right).length = (braidWord M b.right b.left).length := by
      simp only [braidWord,length_alternatingWord,M.symmetric b.left b.right]
    have eq := cs.wordProd_braidWord_eq b.left b.right
    rw [← Bool.not_eq_true]
    intro hit
    simp only [braid,Bool.or_eq_true] at hit
    rcases hit with g|g
    · exact no _ _ len eq b.diff g
    · exact no _ _ len.symm eq.symm b.diff.symm g

end Bond

end YiboGaoWeylConvexBalance.Automaton
