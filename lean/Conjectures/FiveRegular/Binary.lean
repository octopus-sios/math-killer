import Conjectures.FiveRegular.Pair
import Mathlib.Algebra.Field.ZMod

/-!
Binary scalar certificates. One row per fixed core, four adjacent
pairs of columns per row (last chord varies fastest). Each nonzero
entry gives one trit per lifted edge, in edge/sheet order. Zero
entries provide no information.
-/
namespace FiveRegular.Voltage

open Cyclic (Vert Edge)

namespace Binary

abbrev F := ZMod 2

def rowCode (x : Six F) : ℕ :=
  let rows : List (List ℕ) :=
    [[0, 0, 0, 0, 0, 0, 205888942224102, 205888942224102],
     [0, 157395477621714, 157479288010890, 71514507330300, 205888857193542, 205888857193542, 158335803682002, 14298087992346],
     [0, 65218609157340, 205888942212438, 205888942212438, 173021243627970, 54025523267334, 59967342827436, 59967342827436],
     [205888857181878, 205888857181878, 56557310913420, 127749226969668, 14298087992346, 59213814883470, 59967342827436, 59967342827436],
     [0, 19381733567226, 157479288010890, 132351398772786, 158335718651442, 0, 205888942224102, 205888942224102],
     [0, 132351398772786, 0, 132351398772786, 205888857193542, 205888857193542, 178104974221746, 53273738679702],
     [201452860401396, 65218609157340, 205888942212438, 205888942212438, 36222941243298, 0, 0, 56557480974540],
     [205888857181878, 205888857181878, 0, 56557480974540, 60805531572612, 33565076666190, 0, 56557480974540]]
  let a := 4 * x.a.val + 2 * x.b.val + x.c.val
  let b := 4 * x.d.val + 2 * x.e.val + x.f.val
  (rows.getD a []).getD b 0

def paint (x : Six F) (e : Edge) (i : F) :=
  rowCode x / (3 ^ (2 * e.val + i.val)) % 3

def Check (x : Six F) := ∀ v i, ((P v).map
    (read false (expand x) (paint x) v i)).Perm [0,1,2]

instance (x : Six F) : Decidable (Check x) := by unfold Check; infer_instance

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 20000 in
private theorem table : ∀ a b c d e f g : F,
    f = g ∨ (a = 0 ∧ b = 0 ∧ c = 0) ∨
    Check ⟨a,b,c,d,e,f⟩ ∨ Check ⟨a,b,c,d,e,g⟩ := by
  decide +kernel

theorem pair_test : PairTest F := by
  intro a b c d e f g h k
  rcases table a b c d e f g with H|H|H|H
  · exact .inl H
  · exact .inr H
  · exact (h ⟨_,H⟩).elim
  · exact (k ⟨_,H⟩).elim

set_option maxHeartbeats 1500000 in
theorem cover (d : ℕ) (r : Bool) (s : Edge → Fin d → F)
    (h : (lift (base r) s).Connected 5) : (lift (base r) s).Colorable :=
  pair_cover (K := F) (by rw [ZMod.card]; decide) pair_test d r s h

end Binary
end FiveRegular.Voltage
