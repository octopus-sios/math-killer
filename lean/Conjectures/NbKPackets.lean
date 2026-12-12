import Conjectures.NbKLevels
import Conjectures.NbKLarge

/-! Realize the tight matching by a current on the original vertex set.
A used assignment edge carries half a unit. Diagonal assignments cancel.
No path decomposition or cycle removal is necessary. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block
namespace Pair
open Assignment

namespace Match
variable (p : Match G S a b)


def packet (x y : V) : ℝ :=
  ∑ i, if row i = x ∧ col (p.f i) = y then 1 else 0

def current (x y : V) := (p.packet x y - p.packet y x)/2

theorem packet_pos (x y : V) : 0 ≤ p.packet x y := by
  refine sum_nonneg fun i _ => ?_
  split <;> norm_num

theorem packet_ne {x y : V} (h : p.packet x y ≠ 0) :
    ∃ i, row i = x ∧ col (p.f i) = y := by
  by_contra! hn
  apply h
  refine sum_eq_zero fun i _ => ?_
  split
  next h => exact (hn i h.1 h.2).elim
  next => rfl

theorem packet_eq (i : Idx S a b) :
    p.packet (row i) (col (p.f i)) = 1 := by
  unfold packet
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp
  intro j _ hn
  split
  next h =>
    exfalso
    apply hn
    by_cases h1 : row i = a
    · exact p.f.injective (col_inj h.2 (by rw [h.2]; exact p.distinct i h1))
    · exact row_inj h.1 (by rwa [h.1])
  next => rfl

theorem binary (x y : V) : p.packet x y = 0 ∨ p.packet x y = 1 := by
  by_cases hn : p.packet x y = 0
  · exact Or.inl hn
  obtain ⟨i,rfl,rfl⟩ := p.packet_ne hn
  exact Or.inr (p.packet_eq i)

theorem outgoing (x : V) :
    (∑ y, p.packet x y) = (if x ∈ Core S a b then 1 else 0) + if a = x then 2 else 0 := by
  have one (i : Idx S a b) : (∑ y, if row i = x ∧ col (p.f i) = y then (1:ℝ) else 0) =
      if row i = x then 1 else 0 := by
    by_cases h : row i = x <;> simp [h]
  unfold packet
  rw [sum_comm,sum_congr rfl fun i _ => one i,Fintype.sum_sum_type]
  have sub : (∑ i : ↥(Core S a b), if i.val = x then (1:ℝ) else 0) =
      if x ∈ Core S a b then (1:ℝ) else 0 := by
    rw [sum_coe_sort (Core S a b) (fun y => if y = x then (1:ℝ) else 0), sum_ite_eq']
  change (∑ i : ↥(Core S a b), if i.val = x then (1:ℝ) else 0) +
    (∑ _ : Fin 2, if a = x then (1:ℝ) else 0) = _
  rw [sub,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hn : a = x <;> simp [hn] <;> norm_num

theorem incoming (x : V) :
    (∑ y, p.packet y x) = (if x ∈ Core S a b then 1 else 0) + if b = x then 2 else 0 := by
  have one (i : Idx S a b) : (∑ y, if row i = y ∧ col (p.f i) = x then (1:ℝ) else 0) =
      if col (p.f i) = x then 1 else 0 := by
    by_cases h : col (p.f i) = x <;> simp [h]
  unfold packet
  rw [sum_comm,sum_congr rfl fun i _ => one i,Equiv.sum_comp p.f
    (fun i => if col i = x then (1:ℝ) else 0),Fintype.sum_sum_type]
  have sub : (∑ i : ↥(Core S a b), if i.val = x then (1:ℝ) else 0) =
      if x ∈ Core S a b then (1:ℝ) else 0 := by
    rw [sum_coe_sort (Core S a b) (fun y => if y = x then (1:ℝ) else 0), sum_ite_eq']
  change (∑ i : ↥(Core S a b), if i.val = x then (1:ℝ) else 0) +
    (∑ _ : Fin 2, if b = x then (1:ℝ) else 0) = _
  rw [sub,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hn : b = x <;> simp [hn] <;> norm_num

theorem arc {x y : V} (hne : x ≠ y) (hn : p.packet x y ≠ 0) :
    y ∈ G.N x ∧ (x ∈ p.A ∨ x = a) ∧ (y ∈ p.A ∨ y = b) := by
  obtain ⟨i,rfl,rfl⟩ := p.packet_ne hn
  exact ⟨(p.step i hne).1,p.sequence i hne⟩

theorem support {x y : V} (hn : p.current x y ≠ 0) :
    y ∈ G.N x ∧ (x ∈ p.A ∨ x = a ∨ x = b) ∧ (y ∈ p.A ∨ y = a ∨ y = b) := by
  have ne : x ≠ y := by
    intro he
    subst y
    simp [current] at hn
  by_cases he : p.packet x y = 0
  · have hh : p.packet y x ≠ 0 := fun hy => hn (by simp [current,he,hy])
    obtain ⟨h1,h2,h3⟩ := p.arc ne.symm hh
    exact ⟨G.sym h1,by tauto,by tauto⟩
  · obtain ⟨h1,h2,h3⟩ := p.arc ne he
    exact ⟨h1,by tauto,by tauto⟩

theorem balance (x : V) : G.div p.current x = unitSupply a b x := by
  have eq : G.div p.current x = ∑ y, p.current x y := by
    refine sum_subset (subset_univ (G.N x)) fun y _ hy => ?_
    exact Classical.byContradiction fun hn => hy (p.support hn).1
  rw [eq]
  simp only [current,div_eq_mul_inv,← sum_mul,sum_sub_distrib,p.outgoing,p.incoming,unitSupply]
  simp only [show a = x ↔ x = a from eq_comm,show b = x ↔ x = b from eq_comm]
  split_ifs <;> ring

theorem load_eq (x : V) : load G p.current x = ∑ y, p.current x y ^ 2 := by
  refine sum_subset (subset_univ (G.N x)) fun y _ hy => ?_
  have h : p.current x y = 0 := Classical.byContradiction fun hn => hy (p.support hn).1
  rw [h]; norm_num

theorem load_est (x : V) : load G p.current x ≤ 1/2 := by
  rw [p.load_eq]
  have le (y : V) : p.current x y ^ 2 ≤ (p.packet x y + p.packet y x) * (1/4) := by
    unfold current
    rcases p.binary x y with h|h <;> rcases p.binary y x with h'|h' <;> norm_num [h,h']
  have hh := sum_le_sum (s := univ) (fun y _ => le y)
  rw [← sum_mul,sum_add_distrib,p.outgoing,p.incoming] at hh
  by_cases ha : a = x
  · subst x
    simp [Core,p.ne.symm] at hh
    linarith
  by_cases hb : b = x
  · subst x
    simp [Core,p.ne] at hh
    linarith
  simp only [ha,hb,if_false] at hh
  split_ifs at hh <;> linarith

theorem la : load G p.current a = 1/2 := by
  have hn (y : V) : p.packet y a = 0 := by
    by_contra h
    obtain ⟨i,_,hi⟩ := p.packet_ne h
    exact (col_mem (p.f i)).elim (fun h => (interior h).2.1 hi) (fun he => p.ne (hi.symm.trans he))
  have eq (y : V) : p.current a y ^ 2 = p.packet a y * (1/4) := by
    unfold current
    rw [hn]
    rcases p.binary a y with h|h <;> rw [h] <;> norm_num
  rw [p.load_eq,sum_congr rfl fun y _ => eq y,← sum_mul,p.outgoing]
  norm_num [Core]

theorem lb : load G p.current b = 1/2 := by
  have hn (y : V) : p.packet b y = 0 := by
    by_contra h
    obtain ⟨i,hi,_⟩ := p.packet_ne h
    exact (row_mem i).elim (fun h => (interior h).2.2 hi) (fun he => p.ne (he.symm.trans hi))
  have eq (y : V) : p.current b y ^ 2 = p.packet y b * (1/4) := by
    unfold current
    rw [hn]
    rcases p.binary y b with h|h <;> rw [h] <;> norm_num
  rw [p.load_eq,sum_congr rfl fun y _ => eq y,← sum_mul,p.incoming]
  norm_num [Core]

theorem flow (h : Zone G s t S a b) : Flow G S a b p.current := by
  refine ⟨fun x y _ => ?_,p.balance,?_,p.la.le.trans (by norm_num),p.lb.le.trans (by norm_num)⟩
  · unfold current; ring
  intro x y _ hn
  obtain ⟨_,hx,hy⟩ := p.support hn
  have inside (z : V) (hz : z ∈ p.A ∨ z = a ∨ z = b) : z ∈ S := by
    rcases hz with hh | rfl | rfl
    · exact (p.act hh).1
    · exact h.start
    · exact h.stop
  exact ⟨inside x hx,inside y hy⟩

end Match
end Pair
end Block
end Net
end NbK
