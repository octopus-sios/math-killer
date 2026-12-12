import Conjectures.StanleyJackMask

/-! Kronecker substitution in seven variables for signed arithmetic circuits. -/

namespace StanleyJackNearPieri.Exchange.Twin
open Three (Good natPoly interaction)
noncomputable section

open Multiset Packed
open scoped Classical

abbrev V := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def idx (v : V) : ℕ :=
  v.1 + 14*(v.2.1 + 6*(v.2.2.2.2.1 + 6*(v.2.2.2.2.2.1 + 7*(v.2.2.2.2.2.2 +
    10*(v.2.2.2.1 + 7*(v.2.2.1))))))
def top : V := (13,5,9,6,5,6,9)
def slots := 2469600

private theorem inc {v w : V} (hv : v ≤ top) (hw : w ≤ top) (he : idx v = idx w) :
    v = w := by
  rcases hv with ⟨h₁,h₃,h₄,h₅,h₆,h₇,h₈⟩
  rcases hw with ⟨k₁,k₃,k₄,k₅,k₆,k₇,k₈⟩
  simp only [idx,top] at *
  apply Prod.ext
  · omega
  apply Prod.ext
  · omega
  apply Prod.ext
  · omega
  apply Prod.ext
  · omega
  apply Prod.ext
  · omega
  apply Prod.ext
  · omega
  omega

private theorem ix_bound {v : V} (hv : v ≤ top) : idx v < slots := by
  rcases hv with ⟨h₁,h₃,h₄,h₅,h₆,h₇,h₈⟩
  simp only [idx,top,slots] at *
  omega

private theorem ix_add (v w : V) : idx (v+w) = idx v + idx w := by
  simp only [idx,Prod.fst_add,Prod.snd_add]
  omega

private theorem upair {u v w z : V} (h : u ≤ v) (k : w ≤ z) : u+w ≤ v+z :=
  ⟨Nat.add_le_add h.1 k.1,
    Nat.add_le_add h.2.1 k.2.1,
    Nat.add_le_add h.2.2.1 k.2.2.1,
    Nat.add_le_add h.2.2.2.1 k.2.2.2.1,
    Nat.add_le_add h.2.2.2.2.1 k.2.2.2.2.1,
    Nat.add_le_add h.2.2.2.2.2.1 k.2.2.2.2.2.1,
    Nat.add_le_add h.2.2.2.2.2.2 k.2.2.2.2.2.2⟩

private theorem recover {p q : Multiset V}
    (hp : ∀ i ∈ p, i ≤ top) (hq : ∀ i ∈ q, i ≤ top)
    (hle : q.map idx ≤ p.map idx) : q ≤ p := by
  induction q using Multiset.induction_on generalizing p with
  | empty => exact zero_le _
  | cons i q ih =>
    rw [map_cons] at hle
    obtain ⟨v,hv,he⟩ := mem_map.mp (mem_of_le hle (mem_cons_self ..))
    have := inc (hp _ hv) (hq _ (mem_cons_self ..)) he
    subst v
    obtain ⟨p',rfl⟩ := exists_cons_of_mem hv
    rw [map_cons,cons_le_cons_iff] at hle
    exact (cons_le_cons_iff _).mpr (ih (fun _ h => hp _ (mem_cons_of_mem h))
      (fun _ h => hq _ (mem_cons_of_mem h)) hle)

inductive Form
| unit
| atom (v : V)
| plus (u v : Form)
| minus (u v : Form)
| times (u v : Form)

instance : Add Form := ⟨Form.plus⟩
instance : Mul Form := ⟨Form.times⟩
instance : Sub Form := ⟨Form.minus⟩
instance : OfNat Form 1 := ⟨Form.unit⟩

namespace Form

def conv (p q : Multiset V) := p.bind fun i => q.map (i+·)

def parts : Form → Multiset V × Multiset V
  | unit => ({0},0)
  | atom v => ({v},0)
  | plus u v => (u.parts.1+v.parts.1,u.parts.2+v.parts.2)
  | minus u v => (u.parts.1+v.parts.2,u.parts.2+v.parts.1)
  | times u v =>
    (conv u.parts.1 v.parts.1+conv u.parts.2 v.parts.2,
     conv u.parts.1 v.parts.2+conv u.parts.2 v.parts.1)

def mass : Form → ℕ
  | unit => 1
  | atom _ => 1
  | plus u v | minus u v => u.mass+v.mass
  | times u v => u.mass*v.mass

def box : Form → V
  | unit => 0
  | atom v => v
  | plus u v | minus u v => u.box ⊔ v.box
  | times u v => u.box+v.box

private theorem ccard (s t : Multiset V) : (conv s t).card = s.card*t.card := by
  simp [conv,card_bind]

theorem size (u : Form) : u.parts.1.card+u.parts.2.card = u.mass := by
  induction u with
  | unit | atom => simp [parts,mass]
  | plus u v hu hv | minus u v hu hv | times u v hu hv =>
    simp only [parts,mass,card_add,ccard,← hu,← hv]; ring

private def LtBox (p : Multiset V) (w : V) := ∀ i ∈ p, i ≤ w
private theorem under {p q : Multiset V} {w : V} (h : LtBox p w) (k : LtBox q w) :
    LtBox (p+q) w := fun i hi => (mem_add.mp hi).elim (h i) (k i)

private theorem cbox {p q : Multiset V} {w z : V} (h : LtBox p w) (k : LtBox q z) :
    LtBox (conv p q) (w+z) := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := mem_bind.mp hi
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hij
  exact upair (h j hj) (k l hl)

private theorem sbox {p q : Multiset V} {w z : V} (h : LtBox p w) (k : LtBox q z) :
    LtBox (p+q) (w ⊔ z) :=
  under (fun i hi => (h i hi).trans le_sup_left) (fun i hi => (k i hi).trans le_sup_right)

private theorem bound (u : Form) : LtBox u.parts.1 u.box ∧ LtBox u.parts.2 u.box := by
  induction u with
  | unit | atom => simp [parts,box,LtBox]
  | plus u v hu hv => exact ⟨sbox hu.1 hv.1,sbox hu.2 hv.2⟩
  | minus u v hu hv => exact ⟨sbox hu.1 hv.2,sbox hu.2 hv.1⟩
  | times u v hu hv => exact ⟨under (cbox hu.1 hv.1) (cbox hu.2 hv.2),
      under (cbox hu.1 hv.2) (cbox hu.2 hv.1)⟩

variable {R : Type} [CommRing R]

def value (x : V → R) : Form → R
  | unit => 1
  | atom v => x v
  | plus u v => value x u + value x v
  | minus u v => value x u - value x v
  | times u v => value x u * value x v

theorem as_sum (x : V → R) (hx : x 0=1) (hm : ∀ i j, x (i+j)=x i*x j) (u : Form) :
    value x u = (u.parts.1.map x).sum - (u.parts.2.map x).sum := by
  have hc (p q : Multiset V) : ((conv p q).map x).sum = (p.map x).sum*(q.map x).sum := by
    simp only [conv,map_bind,sum_bind,map_map,Function.comp_def,hm,sum_map_mul_left,
      sum_map_mul_right]
  induction u with
  | unit | atom => simp [value,parts,hx]
  | plus u v hu hv | minus u v hu hv | times u v hu hv =>
    simp only [value,parts,map_add,sum_add,hc,hu,hv]; ring

def code (u : Form) := u.value (fun i => ((1 <<< (42*idx i) : ℕ) : ℤ))

set_option maxHeartbeats 1500000 in
theorem code_eq (u : Form) :
    code u = (pack (2^42) (u.parts.1.map idx) : ℤ) - pack (2^42) (u.parts.2.map idx) := by
  have hm (i j : V) : ((1 <<< (42*idx (i+j)) : ℕ) : ℤ) =
      ((1 <<< (42*idx i) : ℕ) : ℤ)*((1 <<< (42*idx j) : ℕ) : ℤ) := by
    simp [Nat.shiftLeft_eq,ix_add,mul_add,pow_add]
  rw [code,as_sum _ (by simp [idx]) hm]
  simp [pack,total,map_map,Nat.shiftLeft_eq,pow_mul]

def Check (u : Form) := u.box ≤ top ∧ u.mass < 2^41 ∧
  0 ≤ u.code ∧ u.code.toNat &&& stencil 41 slots = u.code.toNat

theorem certified (x : V → Q) (hx : x 0=1) (hm : ∀ i j, x (i+j)=x i*x j)
    (hs : ∀ i, x i ∈ natPoly) {u : Form} (hc : u.Check) : u.value x ∈ natPoly := by
  obtain ⟨hb,hmass,hn,ht⟩ := hc
  rw [← size] at hmass
  have hl : u.parts.2 ≤ u.parts.1 := by
    apply recover (fun i hi => (u.bound.1 i hi).trans hb) (fun i hi => (u.bound.2 i hi).trans hb)
    refine subcounts (k:=41) (n:=slots) _ _ (by rw [card_map]; omega)
      (by rw [card_map]; omega) ?_ ?_ ht
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact ix_bound ((u.bound.2 j hj).trans hb)
    · have h := u.code_eq
      change pack (2^42) _ = pack (2^42) _ + u.code.toNat
      omega
  obtain ⟨p,hp⟩ := exists_add_of_le hl
  rw [as_sum x hx hm,hp,map_add,sum_add,add_sub_cancel_left]
  clear hp
  induction p using Multiset.induction_on with
  | empty => simp
  | cons i p ih => simpa using natPoly.add_mem (hs i) ih

end Form

end
end StanleyJackNearPieri.Exchange.Twin
