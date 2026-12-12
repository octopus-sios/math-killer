import Conjectures.StanleyJackColumn
import Conjectures.StanleyJackDouble

/-! From the kernel to the source scalar product. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Three (natPoly)

theorem peel {C : Finset ℕ} (h : C ≠ ∅) :
    ∃ c D, C = insert c D ∧ (∀ d ∈ D, d < c) ∧ C.card = D.card+1 := by
  let c := C.max' (nonempty_iff_ne_empty.mpr h)
  have hc : c ∈ C := max'_mem ..
  refine ⟨c,C.erase c,(insert_erase hc).symm,?_,?_⟩
  · intro d hd
    exact lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hd).2) (mem_erase.mp hd).1
  · rw [card_erase_of_mem hc]
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    omega

theorem small_kernel {C : Finset ℕ} {h : ℕ → ℕ} {x : ℕ → Q}
    (hs : Separated C h x) (hc : C.card ≤ 3) : groupKernel C h x ∈ natPoly := by
  by_cases hn : C = ∅
  · subst C; simp [groupKernel,natPoly.zero_mem]
  obtain ⟨c,D,rfl,hl,he⟩ := peel hn
  by_cases hd : D = ∅
  · subst D; exact one_group c
  obtain ⟨d,E,rfl,hm,he'⟩ := peel hd
  have hcd := hl d (mem_insert_self ..)
  by_cases ha : E = ∅
  · subst E; exact two_groups hcd hs
  obtain ⟨e,F,rfl,_,hf⟩ := peel ha
  have hde := hm e (mem_insert_self ..)
  have : F = ∅ := card_eq_zero.mp (by omega)
  subst F
  exact three_groups hcd hde hs

def coefficient (r n : ℕ) (p q : Rows N) :=
  Power.scalar α (Power.mul (Power.near α r) (scaled n p)) (scaled (r+2+n) q)

/-- Arbitrary near-column and output, except vertical strips in four
or more columns. -/
theorem small_product (r n : ℕ) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N)
    (hc : ∀ s, addBoxes p s = q → (s.image p).card ≤ 3) :
    coefficient r n p q ∈ natPoly := by
  by_cases hv : ∃ s, addBoxes p s = q
  · obtain ⟨s,rfl⟩ := hv
    have B : Band p s := ⟨(mem_shapes.mp hp).1,(mem_shapes.mp hq).1⟩
    obtain ⟨a,ha,he⟩ := kernel_reduction r n s hp hq hn
    rw [coefficient,he]
    exact natPoly.mul_mem ha (small_kernel B.separated (hc s rfl))
  · exact nonvertical r n hp hq hn (not_exists.mp hv)

/-- No multiplicity or shape restriction at all for multiplication
by J₂₁. -/
theorem j21 (n : ℕ) {p q : Rows N} (hp : p ∈ shapes N n)
    (hq : q ∈ shapes N (3+n)) (hn : 3+n+(3+n) ≤ N) :
    coefficient 1 n p q ∈ natPoly := by
  apply small_product _ _ hp hq hn
  intro s he
  have h := boxes_add p s
  rw [he,(mem_shapes.mp hq).2,(mem_shapes.mp hp).2] at h
  exact card_image_le.trans (by omega)

end
end StanleyJackNearPieri.Exchange
