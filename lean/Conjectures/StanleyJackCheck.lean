import Conjectures.StanleyJackSlabs
import Conjectures.StanleyJackCompress

/-! Exact sign certificates for the nine coefficients in the central gap.
The parameter, four excess heights and two excess side gaps stay formal. -/

namespace StanleyJackNearPieri.Exchange.Twin
open Three (natPoly)
noncomputable section

def table : Slabs Form :=
  let a := Form.atom (1,0,0,0,0,0,0)
  Block.sections a
    (side a (.atom (0,1,0,0,0,0,0)) (.atom (0,0,1,0,0,0,0)) (.atom (0,0,0,1,0,0,0)))
    (side a (.atom (0,0,0,0,1,0,0)) (.atom (0,0,0,0,0,0,1)) (.atom (0,0,0,0,0,1,0)))

set_option maxHeartbeats 1500000

theorem check0 : table.d0.Check := by unfold Form.Check; decide +kernel

theorem check1 : table.d1.Check := by unfold Form.Check; decide +kernel

theorem check2 : table.d2.Check := by unfold Form.Check; decide +kernel

theorem check3 : table.d3.Check := by unfold Form.Check; decide +kernel

theorem check4 : table.d4.Check := by unfold Form.Check; decide +kernel

theorem check5 : table.d5.Check := by unfold Form.Check; decide +kernel

theorem check6 : table.d6.Check := by unfold Form.Check; decide +kernel

theorem check7 : table.d7.Check := by unfold Form.Check; decide +kernel

theorem check8 : table.d8.Check := by unfold Form.Check; decide +kernel

def recipe (a c i j f k g l : Q) :=
  meet a (c+1) (side a i j f) (side a k l g)

def evalSlabs (x : V → Q) (t : Slabs Form) : Slabs Q :=
  ⟨Form.value x t.d0,
   Form.value x t.d1,
   Form.value x t.d2,
   Form.value x t.d3,
   Form.value x t.d4,
   Form.value x t.d5,
   Form.value x t.d6,
   Form.value x t.d7,
   Form.value x t.d8⟩

private theorem eval_table (x : V → Q) :
    evalSlabs x table =
      let a := x (1,0,0,0,0,0,0)
      Block.sections a
        (side a (x (0,1,0,0,0,0,0)) (x (0,0,1,0,0,0,0)) (x (0,0,0,1,0,0,0)))
        (side a (x (0,0,0,0,1,0,0)) (x (0,0,0,0,0,0,1)) (x (0,0,0,0,0,1,0))) := by
  rfl

def mono (a i j f k g l : Q) (v : V) :=
  a^v.1*i^v.2.1*j^v.2.2.1*f^v.2.2.2.1*k^v.2.2.2.2.1*g^v.2.2.2.2.2.1*l^v.2.2.2.2.2.2

theorem positive (a c i j f k g l : Q)
    (ha : a ∈ natPoly) (hc : c ∈ natPoly) (hi : i ∈ natPoly) (hj : j ∈ natPoly)
    (hf : f ∈ natPoly) (hk : k ∈ natPoly) (hg : g ∈ natPoly) (hl : l ∈ natPoly) :
    recipe a c i j f k g l ∈ natPoly := by
  let x := mono a i j f k g l
  have hm (v w : V) : x (v+w) = x v*x w := by
    simp only [x,mono,Prod.fst_add,Prod.snd_add,pow_add]
    ring
  have hp (v : V) : x v ∈ natPoly := by
    dsimp only [x,mono]
    repeat' first | apply natPoly.mul_mem | apply natPoly.pow_mem | assumption
  have good {u : Form} (h : u.Check) := Form.certified x (by simp [x,mono]) hm hp h
  have he : evalSlabs x table = Block.sections a (side a i j f) (side a k l g) := by
    rw [eval_table]
    simp [x,mono]
  rw [recipe,← Block.reconstruct,← he]
  dsimp only [Block.sum,evalSlabs]
  refine natPoly.add_mem ?_ (natPoly.mul_mem (good check8) (natPoly.pow_mem hc _))
  refine natPoly.add_mem ?_ (natPoly.mul_mem (good check7) (natPoly.pow_mem hc _))
  refine natPoly.add_mem ?_ (natPoly.mul_mem (good check6) (natPoly.pow_mem hc _))
  refine natPoly.add_mem ?_ (natPoly.mul_mem (good check5) (natPoly.pow_mem hc _))
  refine natPoly.add_mem ?_ (natPoly.mul_mem (good check4) (natPoly.pow_mem hc _))
  refine natPoly.add_mem ?_ (natPoly.mul_mem (good check3) (natPoly.pow_mem hc _))
  refine natPoly.add_mem ?_ (natPoly.mul_mem (good check2) (natPoly.pow_mem hc _))
  refine natPoly.add_mem ?_ (natPoly.mul_mem (good check1) (natPoly.pow_mem hc _))
  exact good check0

end
end StanleyJackNearPieri.Exchange.Twin
