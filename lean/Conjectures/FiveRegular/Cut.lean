import Conjectures.FiveRegular.Cylinder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
Charge a sheet for its internal edges and the two edges sent to
its successor. A split sheet costs at least three internally,
at least four if 5 and 7 are together. Relative to the side of
vertex 7 this gives a telescoping estimate for arbitrary cuts.
-/

namespace FiveRegular.Cyclic
open Finset

def d (a b : Bool) : ℕ := if a = b then 0 else 1

def inside (a b c d' e f g h i j : Bool) :=
  d a b + (d b c + (d c d' + (d d' e + (d e a +
  (d g i + (d h j + (d i f + (d j g +
  (d a f + (d b g + (d c h + (d d' i + (d e j +
  (d a f + (d b g + (d c h + (d d' i + (d e j +
  (d b c + (d d' e + (d g i + d h j)))))))))))))))))))))
set_option synthInstance.maxSize 100000 in
set_option maxHeartbeats 4000000 in

theorem estimate : ∀ a b c x e f g h i j : Bool,
    4 ≤ inside a b c x e f g h i j + d f h ∨
    (a = h ∧ b = h ∧ c = h ∧ x = h ∧ e = h ∧ f = h ∧ g = h ∧ i = h ∧ j = h) := by
  decide +kernel

abbrev Bits := Vert → Bool

def cost (x y : Bits) : ℕ :=
  inside (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) +
    d (x 5) (y 7) + d (x 0) (y 5)

theorem local_cost (x y : Bits) :
    2 * d (x 7) (y 7) + d (x 5) (x 7) ≤ cost x y + d (y 5) (y 7) ∧
    (x 7 = y 7 → cost x y < 4 → ∀ v, x v = x 7) := by
  unfold cost
  rcases estimate (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) with hx | hx
  · have hb (a b : Bool) : d a b ≤ 1 := by unfold d; split <;> decide
    have := hb (x 5) (x 7)
    have := hb (x 7) (y 7)
    constructor
    · omega
    · intro he
      rw [← he]
      omega
  · obtain ⟨a,b,c,t,e,f,g,i,j⟩ := hx
    refine ⟨?_,fun _ _ => ?_⟩
    · have h : ∀ u v w, 2 * d u v + d u u ≤ d u v + d u w + d w v := by decide
      have hh := h (x 7) (y 7) (y 5)
      rw [f,a]
      omega
    · intro v
      fin_cases v <;> first | assumption | rfl

variable {n : ℕ}

def bits (s : Finset (Vert × Fin n)) (i : Fin n) (v : Vert) := decide ((v,i) ∈ s)

theorem cut_sum (s : Finset (Vert × Fin n)) :
    ((graph n).cut s).card = ∑ i, cost (bits s i) (bits s (finRotate n i)) := by
  let f (z : Edge × Fin n) :=
    d (decide ((graph n).src z ∈ s)) (decide ((graph n).dst z ∈ s))
  have aux : ((graph n).cut s).card = ∑ z, f z := by
    unfold Graph.cut
    rw [card_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : (graph n).src z ∈ s <;> by_cases k : (graph n).dst z ∈ s <;> simp [h,k,f,d]
  rw [aux,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => ?_
  let L : List Edge := [0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24,5,20]
  have hl : L.Nodup := by decide +revert
  have he : L.toFinset = univ := by
    ext e
    simp only [List.mem_toFinset,mem_univ,iff_true]
    exact (show ∀ x : Edge, x ∈ L by decide +revert) e
  rw [← he, List.sum_toFinset _ hl]
  unfold cost inside
  simp only [L, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,add_assoc]
  rfl


def rise (a b : Bool) : ℕ := if a = false ∧ b = true then 1 else 0
theorem changes (r : Fin n → Bool)
    (h : ∑ i, d (r i) (r (finRotate n i)) < 2) :
    ∀ i j, r i = r j := by
  let t := finRotate n
  have bal (a b : Bool) : rise a b + a.toNat = rise b a + b.toNat := by
    cases a <;> cases b <;> rfl
  have ds (a b : Bool) : d a b = rise a b + rise b a := by
    cases a <;> cases b <;> rfl
  have H := sum_congr (show (univ : Finset (Fin n)) = univ from rfl) (fun i _ => bal (r i) (r (t i)))
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp t (fun i => (r i).toNat)] at H
  simp only [ds, sum_add_distrib] at h
  have he : ∀ i, r i = r (t i) := by
    intro i
    have hu := single_le_sum (f := fun i => rise (r i) (r (t i)))
      (fun i _ => Nat.zero_le _) (mem_univ i)
    have hv := single_le_sum (f := fun i => rise (r (t i)) (r i))
      (fun i _ => Nat.zero_le _) (mem_univ i)
    change (∑ i, rise (r i) (r (t i))) + (∑ i, rise (r (t i)) (r i)) < 2 at h
    have hd : d (r i) (r (t i)) = 0 := by rw [ds]; omega
    unfold d at hd
    split at hd <;> first | assumption | contradiction
  cases n with
  | zero => intro i; exact i.elim0
  | succ k =>
    have step (i : ℕ) (hi : i < k+1) : r 0 = r ⟨i,hi⟩ := by
      induction i with
      | zero => rfl
      | succ i ih =>
        exact (ih (by omega)).trans (by
          rw [he ⟨i,by omega⟩]
          unfold t
          rw [finRotate_of_lt (show i < k by omega)])
    exact fun i j => (step _ i.isLt).symm.trans (step _ j.isLt)

theorem connected (n : ℕ) : (graph n).Connected 4 := by
  intro s hs hp
  rw [cut_sum]
  let x := bits s
  let t := finRotate n
  let r := fun i => x i 7
  let C := fun i => cost (x i) (x (t i))
  let err := fun i => d (x i 5) (x i 7)
  change 4 ≤ ∑ i, C i
  by_contra! h
  have H : (∑ i, (2 * d (r i) (r (t i)) + err i)) ≤ ∑ i, (C i + err (t i)) :=
    sum_le_sum fun i _ => (local_cost (x i) (x (t i))).1
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp t err, ← mul_sum] at H
  have hr := changes r (by change ∑ i, d (r i) (r (t i)) < 2; omega)
  have he (v : Vert) (i : Fin n) : bits s i v = r i :=
    (local_cost (x i) (x (t i))).2 (hr i (t i))
      (lt_of_le_of_lt (single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_univ _)) h) v
  obtain ⟨⟨u,i⟩,hi⟩ := hs
  apply hp
  refine eq_univ_of_forall ?_
  rintro ⟨v,j⟩
  have hh := (he v j).trans ((hr j i).trans (he u i).symm)
  simpa [bits,hi] using hh

theorem four_cut (n : ℕ) (hn : 2 ≤ n) : ¬ (graph n).Connected 5 := by
  have : NeZero n := ⟨by omega⟩
  let s : Finset (Vert × Fin n) := univ.filter (fun z => z.2 = 0)
  intro h
  have H := h s ⟨(0,0),by simp [s]⟩ (by
    intro e
    have : ((0,finRotate n 0) : Vert × Fin n) ∈ s := e.symm ▸ mem_univ _
    exact rotate_ne n hn 0 (mem_filter.mp this).2)
  rw [cut_sum] at H
  let w (i : Fin n) : ℕ := if i = 0 then 2 else 0
  have he (i : Fin n) :
      cost (bits s i) (bits s (finRotate n i)) ≤ w i + w (finRotate n i) := by
    simp only [cost,bits,s,mem_filter,mem_univ,true_and,w]
    generalize (finRotate n i) = j
    by_cases a : i = 0 <;> by_cases b : j = 0 <;> simp only [a,b,decide_true,decide_false,↓reduceIte] <;> decide
  have L := le_trans H (sum_le_sum (s := univ) fun i _ => he i)
  rw [sum_add_distrib,Equiv.sum_comp (finRotate n) w] at L
  have hw : ∑ i, w i = 2 := by simp [w]
  omega

end FiveRegular.Cyclic
