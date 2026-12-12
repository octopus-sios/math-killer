import Conjectures.FiveRegular.Template

/-!
For each pair of input words we certify a set of possible output
words. Each bit has a short witness: just the colours on the glued edges.
Masks can then be composed by OR along a submatrix.
-/
namespace FiveRegular
open List

abbrev Cell := List (ℕ × Word)
abbrev Table := List (List Cell)

def renameOK (x y : Word) : Bool :=
  let f := (y ++ palette).eraseDups
  colorOK f && (x.map (paint f) == y)

variable {E : Type} {A B C : Language E} {l : List E}

theorem renameOK_sound (s : Stable A) {x y : Word} (h : A l x) (ok : renameOK x y) :
    A l y := by
  obtain ⟨hp, he⟩ := Bool.and_eq_true_iff.mp ok
  rw [← eq_of_beq he]
  exact s.recolor h _ (permOK_sound hp)

def certOK (m r : ℕ) (W : List Word) (x y : Word) (c : Cell) :=
  c.all fun (i, z) =>
    let w := W.getD i []
    z.length == m && renameOK x (z ++ w.take r) && renameOK y (z ++ w.drop r)

def bits (c : Cell) := c.foldr (fun t a => (1 <<< t.1) ||| a) 0

theorem mem_bits {i : ℕ} {c : Cell} (h : (bits c).testBit i) : ∃ z, (i,z) ∈ c := by
  induction c with
  | nil => simp [bits] at h
  | cons t c ih =>
    rw [show bits (t::c) = (1 <<< t.1) ||| bits c from rfl, Nat.testBit_or,
      Bool.or_eq_true] at h
    rcases h with h | h
    · have he : i = t.1 := by
        by_contra hn
        rw [Nat.testBit_shiftLeft] at h
        have hle := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i - t.1 ≠ 0 by omega)
        simp [hj, Nat.testBit_succ] at h
      exact ⟨t.2, by simp [he]⟩
    · obtain ⟨z,hz⟩ := ih h
      exact ⟨z, mem_cons_of_mem _ hz⟩

def aligned {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | _, [] => true
  | x :: xs, y :: ys => f x y && aligned f xs ys
  | [], _ :: _ => false

theorem aligned_sound {α β : Type} {xs : List α} {ys : List β} {f : α → β → Bool}
    (h : aligned f xs ys) {i : ℕ} {y : β} (hy : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x y := by
  induction ys generalizing xs i with
  | nil => simp at hy
  | cons u us ih =>
    cases xs with
    | nil => simp [aligned] at h
    | cons v vs =>
      rw [aligned, Bool.and_eq_true] at h
      cases i with
      | zero => simp at hy; subst y; exact ⟨_,rfl,h.1⟩
      | succ i => exact ih h.2 hy

def tableOK (m r : ℕ) (U V W : List Word) (t : Table) :=
  aligned (fun x row => aligned (certOK m r W x) V row) U t

def select : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, x :: xs => (if a % 2 = 1 then x else 0) ||| select (a/2) xs

theorem select_sound {a i : ℕ} {xs : List ℕ} (h : (select a xs).testBit i) :
    ∃ j x, xs[j]? = some x ∧ a.testBit j ∧ x.testBit i := by
  induction xs generalizing a with
  | nil => simp [select] at h
  | cons x xs ih =>
    rw [select, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · exact ⟨0,x,rfl,by rw [Nat.testBit_zero]; simp [*],h⟩
      · simp at h
    · obtain ⟨j,y,hj,hb,hy⟩ := ih h
      exact ⟨j+1,y,hj,by rwa [Nat.testBit_succ],hy⟩

def mat (t : Table) := t.map (map bits)
def mult (M : List (List ℕ)) (a b : ℕ) := select a (M.map (select b))

theorem mult_sound {U V W : List Word} {m r a b : ℕ} {t : Table}
    {g x y : List E} (s : Stable A) (s' : Stable B) (j : Join A B C g x y)
    (hg : g.length = m) (ok : tableOK m r U V W t)
    (ha : Fits A (g ++ x) U a) (hb : Fits B (g ++ y) V b) :
    Fits C (x ++ y) W (mult (mat t) a b) := by
  intro i w hw h
  obtain ⟨u, d, hd, hu, hdi⟩ := select_sound h
  simp only [mat, getElem?_map, Option.map_eq_some_iff] at hd
  obtain ⟨_, ⟨row,hr,rfl⟩,rfl⟩ := hd
  obtain ⟨v,e,he,hv,hei⟩ := select_sound hdi
  rw [getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨c,hc,rfl⟩ := he
  obtain ⟨p,hp,hrow⟩ := aligned_sound ok hr
  obtain ⟨q,hq,hcell⟩ := aligned_sound hrow hc
  obtain ⟨z,hz⟩ := mem_bits hei
  have H := all_eq_true.mp hcell (i,z) hz
  simp only [getD, hw, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at H
  have H' := j z _ _ (renameOK_sound s (ha u p hp hu) H.1.2)
    (renameOK_sound s' (hb v q hq hv) H.2) (hg.trans H.1.1.symm)
  rwa [take_append_drop] at H'

end FiveRegular
