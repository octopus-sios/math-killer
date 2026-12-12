import Conjectures.FiveRegular.Graph
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Prod

/-!
Sharpness construction. Base edges 0–14 in the order of verify.py;
15–19 repeat the spokes, 20–24 repeat edges 10,1,3,6,7. Only 5
and 20 carry voltage +1.
-/
namespace FiveRegular.Cyclic
open List

abbrev Vert := Fin 10
abbrev Edge := Fin 25

def src (e : Edge) : Vert := [0,1,2,3,4,5,6,7,8,9,0,1,2,3,4,0,1,2,3,4,0,1,3,6,7].getD e.val 0
def dst (e : Edge) : Vert := [1,2,3,4,0,7,8,9,5,6,5,6,7,8,9,5,6,7,8,9,5,2,4,8,9].getD e.val 0
def slots (v : Vert) : List Edge :=
  [[0,4,10,15,20],
   [0,1,11,16,21],
   [1,2,12,17,21],
   [2,3,13,18,22],
   [3,4,14,19,22],
   [5,8,10,15,20],
   [6,9,11,16,23],
   [5,7,12,17,24],
   [6,8,13,18,23],
   [7,9,14,19,24]].getD v.val []

theorem slots_spec : ∀ v, (slots v).Nodup ∧ (slots v).length = 5 ∧
    ∀ e, (e ∈ slots v ↔ src e = v ∨ dst e = v) := by decide +kernel

theorem distinct : ∀ e, src e ≠ dst e := by decide +kernel

variable (n : ℕ)

def shift (e : Edge) : Equiv.Perm (Fin n) :=
  if e = 5 ∨ e = 20 then finRotate n else Equiv.refl _

def graph : Graph (Vert × Fin n) (Edge × Fin n) where
  src z := (src z.1,z.2)
  dst z := (dst z.1,shift n z.1 z.2)
  loopless _ he := distinct _ (congrArg Prod.fst he)

def atPort (v : Vert) (i : Fin n) (e : Edge) : Edge × Fin n :=
  (e, if src e = v then i else (shift n e).symm i)

theorem atPort_inj (v : Vert) (i : Fin n) : Function.Injective (atPort n v i) :=
  fun _ _ h => congrArg Prod.fst h

theorem star (v : Vert) (i : Fin n) :
    ((slots v).map (atPort n v i)).Perm ((graph n).star (v,i)).toList := by
  apply (perm_ext_iff_of_nodup ((slots_spec v).1.map (atPort_inj n v i))
    (Finset.nodup_toList _)).mpr
  rintro ⟨e,j⟩
  rw [mem_map, Finset.mem_toList, Graph.mem_star]
  change (∃ x ∈ slots v, atPort n v i x = (e,j)) ↔
    (src e,j) = (v,i) ∨ (dst e,shift n e j) = (v,i)
  simp only [atPort, Prod.mk.injEq, (slots_spec v).2.2]
  have := distinct e
  have hh : (shift n e).symm i = j ↔ shift n e j = i := by
    rw [Equiv.symm_apply_eq,eq_comm]
  constructor
  · rintro ⟨_,h,rfl,hj⟩
    split at hj <;> grind
  · intro h
    exact ⟨e,by grind,rfl,by split <;> grind⟩

theorem regular : (graph n).Regular 5 := by
  rintro ⟨v,i⟩
  have h := (star n v i).length_eq
  rwa [length_map, (slots_spec v).2.1, Finset.length_toList, eq_comm] at h

/-- An unordered endpoint test that treats parallel copies as different edges. -/
def Same {V E : Type} (G : Graph V E) (x y : E) :=
  (G.src x = G.src y ∧ G.dst x = G.dst y) ∨ (G.src x = G.dst y ∧ G.dst x = G.src y)

def NoTriple {V E : Type} (G : Graph V E) :=
  ∀ x y z, Same G x y → Same G x z → x = y ∨ x = z ∨ y = z

theorem aligned : ∀ e f, src e = dst f → dst e ≠ src f := by decide +kernel

def moves (e : Edge) : Bool := e == 5 || e == 20

theorem base_two : ∀ e f g, src e = src f → src e = src g →
    dst e = dst f → dst e = dst g → moves e = moves f → moves e = moves g →
    e = f ∨ e = g ∨ f = g := by
  decide +kernel


theorem rotate_ne (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  cases n with
  | zero => omega
  | succ k =>
    by_cases h : i = Fin.last k
    · rw [h,finRotate_last]
      intro hh
      have hz := congrArg Fin.val hh
      change 0 = k at hz
      omega
    · intro he
      have := coe_finRotate_of_ne_last h
      rw [he] at this
      omega

theorem noTriple (hn : 2 ≤ n) : NoTriple (graph n) := by
  have sm (e f : Edge) (i j : Fin n) (h : Same (graph n) (e,i) (f,j)) :
      src e = src f ∧ dst e = dst f ∧ i = j ∧ moves e = moves f := by
    change ((src e,i) = (src f,j) ∧ (dst e,shift n e i) = (dst f,shift n f j)) ∨
      ((src e,i) = (dst f,shift n f j) ∧ (dst e,shift n e i) = (src f,j)) at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨a,rfl⟩,b,c⟩ | ⟨a,b⟩
    · refine ⟨a,b,rfl,?_⟩
      unfold shift at c
      unfold moves
      have := rotate_ne n hn i
      split_ifs at c <;> simp only [Equiv.refl_apply] at c <;> grind
    · exact (aligned _ _ a.1 b.1).elim
  rintro ⟨e,i⟩ ⟨f,j⟩ ⟨g,k⟩ a b
  obtain ⟨ha,hb,rfl,hc⟩ := sm _ _ _ _ a
  obtain ⟨hd,he,rfl,hf⟩ := sm _ _ _ _ b
  simpa only [Prod.mk.injEq, and_true] using
    (show (e,i) = (f,i) ∨ (e,i) = (g,i) ∨ (f,i) = (g,i) by
      simpa only [Prod.mk.injEq, and_true] using base_two _ _ _ ha hd hb he hc hf)

end FiveRegular.Cyclic
