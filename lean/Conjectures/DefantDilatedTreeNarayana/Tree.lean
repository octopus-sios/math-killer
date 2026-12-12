import Conjectures.DefantDilatedTreeNarayana.Edge

/-! # Rooted tree evaluation

The tree type is built by grafting one rooted tree onto the root
of another. An arbitrary number of children can be grafted. Bases
are stored minus one; the edge parameter is its actual length
(we also allow length zero).
-/
noncomputable section
namespace TreeNarayana
open Finset

inductive Tree
  | leaf (base : ℕ)
  | graft (parent child : Tree) (m : ℕ)

namespace Tree

def deg : Tree → ℕ
  | leaf n => n
  | graft t u m => t.deg + (u.deg+m)

def calcK : Tree → Family
  | leaf n => fun r => walk (n+r)
  | graft t u m => fun r h j =>
    ∑ k ∈ range (m+1), u.calcK k 0 0 * t.calcK (r+(m-k)) h j

set_option maxHeartbeats 800000 in
theorem eval (t : Tree) : Eval t.calcK := by
  induction t with
  | leaf n =>
    constructor
    · intro a b h j L hl
      simp only [calcK,← add_assoc]
      exact walk_mul (n+a) b h j L hl
    · intro a b h j L hl
      simp only [calcK,← add_assoc]
      exact walk_mul' (n+a) b h j L hl
  | graft t u m ih _ =>
    constructor
    · intro a b h j L hl
      simp only [calcK,sum_mul,mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum,ih.left _ _ _ _ _ hl,add_right_comm a]
    · intro a b h j L hl
      simp only [calcK,sum_mul,mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum,ih.right _ _ _ _ _ hl,add_right_comm a]

set_option maxHeartbeats 800000 in
theorem state (t : Tree) : State t.calcK t.deg := by
  induction t with
  | leaf n =>
    refine ⟨eval _,?_,?_⟩
    · exact walk_good n
    intro a b h
    change a+b = n at h
    exact (walk_pos n 0 0 a b).mpr (by omega)
  | graft t u m ih jh =>
    refine ⟨eval _,?_,?_⟩
    · apply good_comp ih.good (jh.edge_good m)
      intro h j L hl
      simp only [edge,calcK,zero_add,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      simp_rw [mul_left_comm (t.calcK 0 _ _)]
      rw [← mul_sum,ih.eval.left 0 (m-k) h j L (by omega),zero_add]
    intro a b hab
    simp only [deg] at hab
    simp only [calcK,zero_add,cf_sum]
    apply sum_pos'
    · intro k _
      exact ((jh.deform k).nn 0 0).mul ((ih.deform (m-k)).nn 0 0) _ _
    refine ⟨m,by simp,?_⟩
    -- At least one split contributes every monomial. Use the
    -- deformation at the child, following the height-zero summand.
    rw [Nat.sub_self]
    have fullU : Full (u.calcK m 0 0) (u.deg+m) := by
      intro c e he
      have hw : Full (walk m 0 0) m :=
        fun i l h => (walk_pos ..).mpr (by omega)
      have hh := jh.eval.left 0 m 0 0 m le_rfl
      rw [zero_add] at hh
      rw [← hh,cf_sum]
      exact sum_pos' (fun i _ => (jh.good.nn 0 i).mul (walk_nn _ _ _) _ _)
        ⟨0, by simp, jh.full.mul hw (jh.good.nn 0 0) (walk_nn _ _ _) c e he⟩
    exact fullU.mul ih.full ((jh.deform m).nn 0 0) (ih.good.nn 0 0) a b (by omega)

end Tree
end TreeNarayana
