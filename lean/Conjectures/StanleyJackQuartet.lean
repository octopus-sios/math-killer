import Conjectures.StanleyJackCheck
import Conjectures.StanleyJackEnds

/-! From four arbitrary groups to the near-column scalar product. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Three (natPoly)

theorem four_groups {h : ℕ → ℕ} {x : ℕ → Q} {a b c d : ℕ}
    (hba : b<a) (hcb : c<b) (hdc : d<c)
    (hs : Separated {a,b,c,d} h x) :
    groupKernel {a,b,c,d} h x ∈ natPoly := by
  obtain ⟨i,j,k,l,f,g,m,hi,hj,hk,hl,hf,hg,hm,he⟩ := Twin.reduction hba hcb hdc hs
  rw [he]
  exact Twin.positive α m i j f k g l Three.alpha_mem hm hi hj hf hk hg hl

theorem quartet_kernel {C : Finset ℕ} {h : ℕ → ℕ} {x : ℕ → Q}
    (hs : Separated C h x) (hcard : C.card ≤ 4) :
    groupKernel C h x ∈ natPoly := by
  by_cases hw : C.card ≤ 3
  · exact small_kernel hs hw
  obtain ⟨a,A,rfl,ha,ha'⟩ := peel (C := C) (by intro h; rw [h,card_empty] at hw; omega)
  obtain ⟨b,B,rfl,hb,hb'⟩ := peel (C := A) (by intro h; have := card_eq_zero.mpr h; omega)
  obtain ⟨c,D,rfl,hc,hc'⟩ := peel (C := B) (by intro h; have := card_eq_zero.mpr h; omega)
  obtain ⟨d,E,rfl,_,hd'⟩ := peel (C := D) (by intro h; have := card_eq_zero.mpr h; omega)
  have he : E = ∅ := card_eq_zero.mp (by omega)
  subst E
  exact four_groups (ha b (mem_insert_self ..)) (hb c (mem_insert_self ..))
    (hc d (mem_insert_self ..)) hs

theorem quartet_product (r n : ℕ) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N)
    (hc : ∀ s, addBoxes p s = q → (s.image p).card ≤ 4) :
    coefficient r n p q ∈ natPoly := by
  by_cases hv : ∃ s, addBoxes p s = q
  · obtain ⟨s,rfl⟩ := hv
    have B : Band p s := ⟨(mem_shapes.mp hp).1,(mem_shapes.mp hq).1⟩
    obtain ⟨a,ha,he⟩ := kernel_reduction r n s hp hq hn
    rw [coefficient,he]
    exact natPoly.mul_mem ha (quartet_kernel B.separated (hc s rfl))
  · exact nonvertical r n hp hq hn (not_exists.mp hv)

end
end StanleyJackNearPieri.Exchange
