import Conjectures.NbKMatch

/-! Counting intervals crossed by a level via an exact telescoping
identity. The labels may be negative and are not assumed distinct. -/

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


theorem sequence (i : Idx S a b) (ne : row i ≠ col (p.f i)) :
    (row i ∈ p.A ∨ row i = a) ∧ (col (p.f i) ∈ p.A ∨ col (p.f i) = b) := by
  constructor
  · rcases row_mem i with hx|hx
    · left
      refine mem_filter.mpr ⟨hx,?_⟩
      rintro ⟨j,hj,hk⟩
      have he := row_inj hj.symm (interior hx).2.1
      subst j
      exact ne hk.symm
    · exact Or.inr hx
  · rcases col_mem (p.f i) with hy|hy
    · left
      refine mem_filter.mpr ⟨hy,?_⟩
      rintro ⟨j,hj,hk⟩
      have he := p.f.injective (col_inj hk.symm (interior hy).2.2)
      subst j
      exact ne hj
    · exact Or.inr hy

theorem telescope (g : ℤ → ℤ) :
    (∑ x ∈ p.A, g (p.L x)) + 2*g (p.L b) =
    (∑ x ∈ p.A, g (p.R x)) + 2*g (p.R a) := by
  let l (x : V) := if p.idle x then 0 else g (p.L x)
  let r (x : V) := if p.idle x then 0 else g (p.R x)
  have he (i : Idx S a b) : l (col (p.f i)) = r (row i) := by
    by_cases hn : row i = col (p.f i)
    · have h : p.idle (row i) := ⟨i,rfl,hn.symm⟩
      simp only [← hn,l,r,h,if_true]
    have h1 : ¬p.idle (row i) := by
      rintro ⟨j,hj,hk⟩
      by_cases hx : row i = a
      · rw [hx] at hk
        rcases col_mem (p.f j) with hh|hh
        · exact (interior hh).2.1 hk
        · exact p.ne (hk.symm.trans hh)
      have := row_inj hj.symm hx
      subst j; exact hn hk.symm
    have h2 : ¬p.idle (col (p.f i)) := by
      rintro ⟨j,hj,hk⟩
      by_cases hy : col (p.f i) = b
      · rw [hy] at hj
        rcases row_mem j with hh|hh
        · exact (interior hh).2.2 hj
        · exact p.ne (hh.symm.trans hj)
      have := p.f.injective (col_inj hk.symm hy)
      subst j; exact hn hj
    simp only [l,r,h1,h2,if_false,(p.step i hn).2]
  have noA : ¬p.idle a := by
    rintro ⟨i,_,hi⟩
    exact (col_mem (p.f i)).elim (fun h => (interior h).2.1 hi) (fun h => p.ne (hi.symm.trans h))
  have noB : ¬p.idle b := by
    rintro ⟨i,hi,_⟩
    exact (row_mem i).elim (fun h => (interior h).2.2 hi) (fun h => p.ne (h.symm.trans hi))
  have aux (F : V → ℤ) :
      ∑ i : ↥(Core S a b), (if p.idle i.val then (0 : ℤ) else F i.val) = ∑ x ∈ p.A, F x := by
    rw [A,sum_filter]
    simp only [ite_not]
    exact Finset.sum_coe_sort (Core S a b) (fun x => if p.idle x then (0 : ℤ) else F x)
  have hh : (∑ i : Idx S a b, l (col i)) = ∑ i : Idx S a b, r (row i) := by
    rw [← Equiv.sum_comp p.f (fun i => l (col i))]
    exact sum_congr rfl fun i _ => he i
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hh
  simp only [col,row,l,r,noA,noB,if_false,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at hh
  rw [aux (fun x => g (p.L x)),aux (fun x => g (p.R x))] at hh
  exact hh

def cover (z : ℤ) := p.A.filter (fun x => p.L x ≤ z ∧ z < p.R x)
def starts (z : ℤ) := p.A.filter (fun x => p.L x = z)
def ends (z : ℤ) := p.A.filter (fun x => p.R x = z)

theorem depth (z : ℤ) :
    ((p.cover z).card : ℤ) = 2*(if p.R a ≤ z then 1 else 0) - 2*(if p.L b ≤ z then 1 else 0) := by
  have he := p.telescope (fun u => if u ≤ z then 1 else 0)
  have hh : ((p.cover z).card : ℤ) = ∑ x ∈ p.A,
      ((if p.L x ≤ z then (1:ℤ) else 0) - if p.R x ≤ z then 1 else 0) := by
    rw [show ((p.cover z).card : ℤ) = ∑ x ∈ p.A,
      (if p.L x ≤ z ∧ z < p.R x then (1:ℤ) else 0) by simp [cover]]
    refine sum_congr rfl fun x hx => ?_
    have hl := p.length (mem_filter.mp hx).1
    split_ifs <;> omega
  rw [sum_sub_distrib] at hh
  linarith only [he,hh]

theorem depth_le (z : ℤ) : (p.cover z).card ≤ 2 := by
  have hh := p.depth z
  split_ifs at hh <;> omega

theorem start_le (z : ℤ) : (p.starts z).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (p.depth_le z)
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have hl := p.length (mem_filter.mp hx).1
  exact mem_filter.mpr ⟨hx,by omega⟩

theorem end_le (z : ℤ) : (p.ends z).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (p.depth_le (z-1))
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have hl := p.length (mem_filter.mp hx).1
  exact mem_filter.mpr ⟨hx,by omega⟩

theorem range_act (hx : x ∈ p.A) :
    p.R a ≤ p.L x ∧ p.L x < p.R x ∧ p.R x ≤ p.L b := by
  have hl := p.length (mem_filter.mp hx).1
  have hm (z : ℤ) (hz : p.L x ≤ z) (hu : z < p.R x) : p.R a ≤ z ∧ z < p.L b := by
    have hn : 0 < (p.cover z).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hz,hu⟩⟩
    have hd := p.depth z
    split_ifs at hd <;> omega
  have h1 := hm (p.L x) le_rfl hl
  have h2 := hm (p.R x-1) (by omega) (by omega)
  omega

theorem incidence (z : ℤ) :
    ((p.starts z).card : ℤ) + 2*(if p.L b = z then 1 else 0) =
    ((p.ends z).card : ℤ) + 2*(if p.R a = z then 1 else 0) := by
  have ht := p.telescope (fun i => if i = z then 1 else 0)
  simpa only [sum_boole, starts, ends] using ht

theorem ends_zero (z : ℤ) (hz : z ≤ p.R a) : (p.ends z).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  have := p.range_act h1
  omega

theorem starts_zero (z : ℤ) (hz : p.L b ≤ z) : (p.starts z).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  have := p.range_act h1
  omega

end Match
end Pair
end Block
end Net
end NbK
