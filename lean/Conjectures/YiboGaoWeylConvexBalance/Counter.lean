import Conjectures.YiboGaoWeylConvexBalance.Rows

/-! # Exact rejection test by ideal membership counts -/

namespace YiboGaoWeylConvexBalance.Automaton.Masks

open Cuts Ideals

variable {n : ℕ} {M : CoxeterMatrix (Fin n)} (d : Masks n)

def possible (a : List (Fin n)) : Bool :=
  let L := d.rows a
  let m := L.length
  m % 3 == 0 && (List.range a.length).all (fun i =>
    let k := (L.filter fun p => p.2.testBit i).length
    decide (3*k ≤ m ∨ 2*m ≤ 3*k))

variable {d} (ok : d.Correct M)
include ok

private noncomputable def idealEquiv (ok : d.Correct M) (a : List (Fin n)) :
    ↥(d.rows a).toFinset ≃ Ideal (heap M a) :=
  Equiv.ofBijective
    (fun p : ↥(d.rows a).toFinset => (⟨readRow a p.val,sound ok a
      (List.mem_toFinset.mp p.property)⟩ : Ideal (heap M a))) (by
      constructor
      · intro p q eq
        exact Subtype.ext (d.unique_row a (List.mem_toFinset.mp p.property)
          (List.mem_toFinset.mp q.property) (congrArg Subtype.val eq))
      · intro I
        obtain ⟨p,hp,e⟩ := complete ok a I.val I.property
        exact ⟨⟨p,List.mem_toFinset.mpr hp⟩,Subtype.ext e⟩)

theorem rows_length (a : List (Fin n)) : (d.rows a).length = total (heap M a) := by
  rw [total,← Nat.card_congr (idealEquiv ok a),Nat.card_eq_fintype_card,
    Fintype.card_coe,List.toFinset_card_of_nodup (d.distinct a)]

theorem rows_side (a : List (Fin n)) (k : Fin a.length) :
    ((d.rows a).filter (fun p => p.2.testBit k.val)).length = side (heap M a) k true := by
  let L := (d.rows a).filter (fun p => p.2.testBit k.val)
  let e : ↥L.toFinset ≃ {p : ↥(d.rows a).toFinset // p.val.2.testBit k.val = true} :=
    { toFun := fun p => ⟨⟨p.val,List.mem_toFinset.mpr
        (List.mem_filter.mp (List.mem_toFinset.mp p.property)).1⟩,
          (List.mem_filter.mp (List.mem_toFinset.mp p.property)).2⟩
      invFun := fun p => ⟨p.val.val,List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_toFinset.mp p.val.property,p.property⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : ↥L.toFinset ≃ Side (heap M a) k true :=
    e.trans (Equiv.subtypeEquiv (idealEquiv ok a) (fun _ => Iff.rfl))
  rw [side,← Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_coe,
    List.toFinset_card_of_nodup ((d.distinct a).filter _)]

theorem possible_of_third {a : List (Fin n)} (h : OneThird (heap M a)) : d.possible a := by
  unfold possible
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  · obtain ⟨x,hx⟩ := h.2.2
    rw [beq_iff_eq,rows_length ok,← hx,score]
    simp
  intro i hi
  let x : Fin a.length := ⟨i,List.mem_range.mp hi⟩
  have add : side (heap M a) x true + side (heap M a) x false = total (heap M a) := by
    simp only [side,total,Side,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun I : Ideal (heap M a) => I.val x = true)
  have := h.2.1 x
  unfold score at this
  have eq := rows_side ok a x
  change ((d.rows a).filter (fun p => p.2.testBit i)).length = _ at eq
  apply decide_eq_true
  rw [eq,rows_length ok]
  omega

end YiboGaoWeylConvexBalance.Automaton.Masks
