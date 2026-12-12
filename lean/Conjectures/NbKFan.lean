import Conjectures.NbKPlan

/-! Flows supported by the direct edge and a bundle of two-step paths. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block

variable {C : Finset V} {u v : ℝ}

structure Fan (G : Net V) (S : Finset V) (a b : V) (C : Finset V) (u v : ℝ) : Prop where
  ne : a ≠ b
  first : a ∈ S
  last : b ∈ S
  sub : C ⊆ S
  left : C ⊆ G.N a
  right : C ⊆ G.N b
  direct : u ≠ 0 → b ∈ G.N a
  mass : u + C.card * v = 1
  cap : u^2 + C.card * v^2 ≤ 1

def fan (a b : V) (C : Finset V) (u v : ℝ) (x y : V) : ℝ :=
  if x = a then (if y = b then u else 0) + (if y ∈ C then v else 0) else
  if x = b then -((if y = a then u else 0) + (if y ∈ C then v else 0)) else
  if x ∈ C then (if y = b then v else 0) - (if y = a then v else 0) else 0

namespace Fan
variable (p : Fan G S a b C u v)
include p

theorem na : a ∉ C := fun h => G.simple _ (p.left h)
theorem nb : b ∉ C := fun h => G.simple _ (p.right h)

theorem skew : G.Skew (fan a b C u v) := by
  intro x y _
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y; simp [fan,p.ne,p.na]
    by_cases hz : y = b
    · subst y; simp [fan,p.ne,p.ne.symm,p.na,p.nb]
    by_cases hm : y ∈ C <;> simp [fan,hy,hz,hm,p.ne,p.ne.symm]
  by_cases hx' : x = b
  · subst x
    by_cases hy : y = a
    · subst y; simp [fan,p.ne,p.ne.symm,p.na,p.nb]
    by_cases hz : y = b
    · subst y; simp [fan,p.ne.symm,p.nb]
    by_cases hm : y ∈ C <;> simp [fan,hy,hz,hm,p.ne,p.ne.symm]
  by_cases hy : y = a
  · subst y
    by_cases hm : x ∈ C <;> simp [fan,hx,hx',hm,p.ne,p.ne.symm]
  by_cases hy' : y = b
  · subst y
    by_cases hm : x ∈ C <;> simp [fan,hx,hx',hm,p.ne,p.ne.symm]
  simp [fan,hx,hx',hy,hy']

omit p in
private theorem row_aux {d : V} {N : Finset V} (_nd : d ∉ C)
    (hd : u ≠ 0 → d ∈ N) (hs : C ⊆ N) (v : ℝ) :
    (∑ y ∈ N, ((if y = d then u else 0) + (if y ∈ C then v else 0))) =
      u + C.card*v := by
  have he : N.filter (fun y => y ∈ C) = C := by
    ext z; simp only [mem_filter]; exact ⟨fun h => h.2,fun h => ⟨hs h,h⟩⟩
  rw [sum_add_distrib, sum_ite_eq', ← sum_filter, he, sum_const, nsmul_eq_mul]
  by_cases hu : u = 0
  · simp [hu]
  · simp [hd hu]

omit p in
private theorem row_sq {d : V} {N : Finset V} (nd : d ∉ C)
    (hd : u ≠ 0 → d ∈ N) (hs : C ⊆ N) (v : ℝ) :
    (∑ y ∈ N, ((if y = d then u else 0) + (if y ∈ C then v else 0))^2) =
      u^2 + C.card*v^2 := by
  rw [← row_aux (N := N) (u := u^2) nd (fun h => hd (fun he => h (by simp [he]))) hs (v^2)]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y = d
  · subst y; simp [nd]
  · by_cases hm : y ∈ C <;> simp [hy,hm]

theorem load_a : load G (fan a b C u v) a = u^2 + C.card*v^2 := by
  simp only [load,fan,if_true]
  exact row_sq p.nb p.direct p.left v

theorem load_b : load G (fan a b C u v) b = u^2 + C.card*v^2 := by
  simp only [load,fan,p.ne.symm,if_true,if_false,neg_sq]
  exact row_sq p.na (fun h => G.sym (p.direct h)) p.right v

theorem load_mid (hx : x ∈ C) : load G (fan a b C u v) x = 2*v^2 := by
  have hxa : x ≠ a := fun e => p.na (e ▸ hx)
  have hxb : x ≠ b := fun e => p.nb (e ▸ hx)
  have he (y : V) : fan a b C u v x y ^ 2 =
      (if y = a then v^2 else 0) + (if y = b then v^2 else 0) := by
    by_cases hy : y = a
    · subst y; simp [fan,hxa,hxb,hx,p.ne]
    by_cases hy' : y = b <;> simp [fan,hxa,hxb,hx,hy,hy',p.ne.symm]
  simp [load, he, sum_add_distrib, G.sym (p.left hx), G.sym (p.right hx), two_mul]

theorem flow : Flow G S a b (fan a b C u v) := by
  refine ⟨p.skew,?_,?_,p.load_a.le.trans p.cap,p.load_b.le.trans p.cap⟩
  · intro z
    by_cases ha : z = a
    · subst z
      simp only [div,fan,if_true,unitSupply,p.ne,if_false,sub_zero]
      exact (row_aux p.nb p.direct p.left v).trans p.mass
    by_cases hb : z = b
    · subst z
      simp only [div,fan,p.ne.symm,if_false,if_true,sum_neg_distrib,unitSupply,zero_sub]
      rw [row_aux p.na (fun he => G.sym (p.direct he)) p.right v,p.mass]
    by_cases hz : z ∈ C
    · simp [div,fan,unitSupply,hz,ha,hb,sum_sub_distrib,G.sym (p.left hz),G.sym (p.right hz)]
    · simp [div,fan,unitSupply,hz,ha,hb]
  · intro z w hw hn
    have hu (z w : V) (hh : fan a b C u v z w ≠ 0) : z ∈ S := by
      by_contra he
      have ha : z ≠ a := fun eq => he (eq.symm ▸ p.first)
      have hb : z ≠ b := fun eq => he (eq.symm ▸ p.last)
      have hz : z ∉ C := fun hm => he (p.sub hm)
      simp [fan,ha,hb,hz] at hh
    exact ⟨hu z w hn,hu w z (by rw [p.skew _ _ hw]; exact neg_ne_zero.mpr hn)⟩

theorem bill {r : ℝ} (hc : ∀ x ∈ C, 11*G.halfCost x ≤ r) :
    expense G S a b (fan a b C u v) ≤
      pole (deg G S a) (extDeg G S a) (u^2+C.card*v^2) +
      pole (deg G S b) (extDeg G S b) (u^2+C.card*v^2) + C.card * (r*(2*v^2)) := by
  let c := price G S a b (fan a b C u v)
  have hs : insert a (insert b C) ⊆ S := insert_subset p.first (insert_subset p.last p.sub)
  have he : expense G S a b (fan a b C u v) = ∑ x ∈ insert a (insert b C), c x := by
    symm
    refine sum_subset hs fun z _ hn => ?_
    simp only [mem_insert,not_or] at hn
    simp [c,price,load,fan,hn.1,hn.2.1,hn.2.2]
  have h1 : (∑ x ∈ C, c x) ≤ C.card * (r*(2*v^2)) := by
    rw [show C.card * (r*(2*v^2)) = ∑ _ ∈ C, r*(2*v^2) by simp]
    refine sum_le_sum fun x hx => ?_
    have hxa : x ≠ a := fun e => p.na (e ▸ hx)
    have hxb : x ≠ b := fun e => p.nb (e ▸ hx)
    simp only [c,price,hxa,hxb,false_or,if_false,p.load_mid hx]
    exact mul_le_mul_of_nonneg_right (hc x hx) (by nlinarith [sq_nonneg v])
  rw [he,sum_insert (by simp [p.ne,p.na]),sum_insert p.nb,← add_assoc]
  have ha : c a = pole (deg G S a) (extDeg G S a) (u^2+C.card*v^2) :=
    by simp [c,price,p.load_a]
  have hb : c b = pole (deg G S b) (extDeg G S b) (u^2+C.card*v^2) :=
    by simp [c,price,p.load_b]
  rw [ha,hb]
  exact add_le_add_right h1 _

end Fan
end Block
end Net
end NbK
