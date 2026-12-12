import Mathlib.Logic.Equiv.Fintype
import Conjectures.Sheehan.Seeds
import Conjectures.Sheehan.Issue

/-! # The finite list of supported degree orbits -/

namespace Sheehan.Sheet
open Cube Finset

def board (l : List Block) : Ledger := fun k => (l[k]?).getD (vacant 0)

def valid (a : Block) : Bool :=
  decide (a.bag.length ≤ 5) && a.main.rows.all (fun r => positive r.key) &&
    !(a.bag.length == 2 && a.bag.all (fun i => a.d i == 3))

lemma bag_nd (a : Block) : a.bag.Nodup :=
  (List.nodup_finRange _).filter _

lemma bsize (a : Block) : a.boundary.card = a.bag.length :=
  List.toFinset_card_of_nodup (bag_nd a)

lemma vac_deg (n : ℕ) : (vacant n).d = 0 := by
  funext i; simp [vacant,reference,Block.d,digits]

lemma vac_member (n : ℕ) :
    In (vacant n).main (table (∅ : Edges X) (vacant n).boundary) := by
  rw [← empty_rows]
  refine ⟨0,show 0 < 1 by decide,?_⟩
  funext g
  simp [Panel.atCol,eval,meaning,vacant,reference,Lanes.val]

def classes : List Block := [
    d0_,
    d1_0,
    d2_00,
    d3_000,
    d4_0000,
    d5_00000,
    d2_22,
    d3_222,
    d3_233,
    d3_123,
    d3_224,
    d3_112,
    d4_1111,
    d4_2222,
    d4_1122,
    d4_0222,
    d4_2233,
    d4_2244,
    d4_2334,
    d4_3333,
    d4_1333,
    d4_1223,
    d4_0233,
    d4_1133,
    d4_1113,
    d4_0123,
    d4_1234,
    d4_2224,
    d4_1124,
    d4_0112,
    d5_01111,
    d5_02222,
    d5_11222,
    d5_01122,
    d5_00222,
    d5_12333,
    d5_22233,
    d5_02233,
    d5_02334,
    d5_13334,
    d5_03333,
    d5_11233,
    d5_12344,
    d5_11244,
    d5_11334,
    d5_12234,
    d5_22334,
    d5_12223,
    d5_22224,
    d5_23333,
    d5_01333,
    d5_01223,
    d5_00233,
    d5_01133,
    d5_01113,
    d5_00123,
    d5_33334,
    d5_22444,
    d5_22244,
    d5_23344,
    d5_01234,
    d5_02224,
    d5_11224,
    d5_11134,
    d5_01124,
    d5_00112,
    d5_11123,
    d5_22222]

def catalogue := board classes

lemma listed (a : Block) : entries catalogue a ↔ a ∈ classes := by
  constructor
  · rintro ⟨k,rfl⟩
    unfold catalogue board
    by_cases h : k < classes.length
    · simp [List.getElem?_eq_getElem h,List.getElem_mem]
    · rw [List.getElem?_eq_none (by omega)]
      exact List.mem_cons_self ..
  · intro h
    obtain ⟨k,hk,eq⟩ := List.getElem_of_mem h
    exact ⟨k,by rw [catalogue,board,List.getElem?_eq_getElem hk]; exact eq⟩

set_option maxHeartbeats 2000000 in
lemma good : classes.all valid = true := by decide +kernel

lemma fits {a : Block} (h : entries catalogue a) :
    a.boundary.card ≤ 5 ∧ (∀ i ∉ a.boundary, a.d i = 0) ∧
      ∀ r ∈ a.main.rows, Blue r.key.sig := by
  have v := List.all_eq_true.mp good _ ((listed a).mp h)
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
  exact ⟨(bsize a).trans_le v.1.1,off _,fun r hr => positive_ok (v.1.2 _ hr)⟩

lemma no_root {a : Block} (h : entries catalogue a) (n : a.boundary.card = 2) :
    ¬∀ x ∈ a.boundary, a.d x = 3 := by
  have v := List.all_eq_true.mp good _ ((listed a).mp h)
  rw [bsize] at n
  intro u
  have t : a.bag.all (fun i => a.d i == 3) = true :=
    List.all_eq_true.mpr (fun x hx => beq_iff_eq.mpr (u x (List.mem_toFinset.mpr hx)))
  simp [valid,n,t] at v

lemma starting (B : Bag) (h : B.card ≤ 5) : chosen catalogue B 0 (table ∅ B) := by
  have m : ∀ n : Fin 6, catalogue n.val = vacant n.val ∧
      (vacant n.val).bag.length = n.val := by
    intro n; fin_cases n <;> constructor <;> rfl
  obtain ⟨v,k⟩ := m ⟨B.card,by omega⟩
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq (vacant B.card).boundary B
    ((bsize _).trans k)
  rw [map_eq_image] at he
  have eq : (vacant B.card).boundary.image e = B := he
  have res := in_book (L := entries catalogue) (a := vacant B.card)
    ⟨B.card,v⟩ (vac_member _) e
  rw [vac_deg,push_blank,eq] at res
  exact res

end Sheehan.Sheet
