import Conjectures.StanleyJackFourSign
import Conjectures.StanleyJackNearProducts

/-! All outputs for J₂₁₁ and J₃₁. Only the four-group case needs the
additional certificate and every group then has just one cell. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Three (natPoly)

set_option maxHeartbeats 1500000 in
theorem four_singletons {h : ℕ → ℕ} {x : ℕ → Q} {a b c d : ℕ}
    (hba : b<a) (hcb : c<b) (hdc : d<c)
    (hs : Separated {a,b,c,d} h x)
    (ht : ∑ i ∈ ({a,b,c,d}:Finset ℕ), h i = 4) :
    groupKernel {a,b,c,d} h x ∈ natPoly := by
  have hca := hcb.trans hba
  have hdb := hdc.trans hcb
  have hda := hdc.trans hca
  have ha := hs.1 a (by simp)
  have hb := hs.1 b (by simp)
  have hc := hs.1 c (by simp)
  have hd := hs.1 d (by simp)
  simp [hba.ne.symm,hcb.ne.symm,hdc.ne.symm,hca.ne.symm,hdb.ne.symm,hda.ne.symm] at ht
  have ea : h a=1 := by omega
  have eb : h b=1 := by omega
  have ec : h c=1 := by omega
  have ed : h d=1 := by omega
  have he : groupKernel {a,b,c,d} h x =
      Four.raw (x a-x b) (x b-x c) (x c-x d) (x a-x c) (x b-x d) (x a-x d) := by
    simp [groupKernel,tags,leftTags,rightTags,pathT,ea,eb,ec,ed,spanQ,
      hba.ne.symm,hba,hba.le,hba.not_ge,hba.not_gt,
      hcb.ne.symm,hcb,hcb.le,hcb.not_ge,hcb.not_gt,
      hdc.ne.symm,hdc,hdc.le,hdc.not_ge,hdc.not_gt,
      hca.ne.symm,hca,hca.le,hca.not_ge,hca.not_gt,
      hdb.ne.symm,hdb,hdb.le,hdb.not_ge,hdb.not_gt,
      hda.ne.symm,hda,hda.le,hda.not_ge,hda.not_gt,erase_insert_of_ne]
    rw [show x b-x a = -(x a-x b) by ring,
      show x c-x b = -(x b-x c) by ring,
      show x d-x c = -(x c-x d) by ring,
      show x c-x a = -(x a-x c) by ring,
      show x d-x b = -(x b-x d) by ring,
      show x d-x a = -(x a-x d) by ring]
    dsimp only [Four.raw,Four.F]
    congr 1
    · simp only [show α^4 = α*α*α*α by ring,mul_assoc,mul_left_comm,mul_comm]
    · ring
  obtain ⟨i,j,e₁⟩ := hs.2 a (by simp) b (by simp) hba
  obtain ⟨k,l,e₂⟩ := hs.2 b (by simp) c (by simp) hcb
  obtain ⟨m,n,e₃⟩ := hs.2 c (by simp) d (by simp) hdc
  simp [spanQ,eb,ec,ed] at e₁ e₂ e₃
  rw [he,show x a-x d = (x a-x b)+(x b-x c)+(x c-x d) by ring,
    show x a-x c = (x a-x b)+(x b-x c) by ring,
    show x b-x d = (x b-x c)+(x c-x d) by ring,e₁,e₂,e₃]
  exact Four.positive _ _ _ (lin_mem i j) (lin_mem k l) (lin_mem m n)
    (Four.ok ..) (Four.ok ..) (Four.ok ..)

theorem mass_four_kernel {C : Finset ℕ} {h : ℕ → ℕ} {x : ℕ → Q}
    (hs : Separated C h x) (ht : ∑ i ∈ C, h i = 4) :
    groupKernel C h x ∈ natPoly := by
  have hcard : C.card ≤ 4 := by
    have := sum_le_sum (s := C) (f := fun _ => 1) (g := h) (fun _ hi => hs.1 _ hi)
    simpa [ht] using this
  by_cases hw : C.card ≤ 3
  · exact small_kernel hs hw
  obtain ⟨a,A,rfl,ha,ha'⟩ := peel (C := C) (by intro h; rw [h,card_empty] at hw; omega)
  obtain ⟨b,B,rfl,hb,hb'⟩ := peel (C := A) (by intro h; have := card_eq_zero.mpr h; omega)
  obtain ⟨c,D,rfl,hc,hc'⟩ := peel (C := B) (by intro h; have := card_eq_zero.mpr h; omega)
  obtain ⟨d,E,rfl,_,hd'⟩ := peel (C := D) (by intro h; have := card_eq_zero.mpr h; omega)
  have he : E = ∅ := card_eq_zero.mp (by omega)
  subst E
  exact four_singletons (ha b (mem_insert_self ..)) (hb c (mem_insert_self ..))
    (hc d (mem_insert_self ..)) hs ht

theorem j211 (n : ℕ) {p q : Rows N} (hp : p ∈ shapes N n)
    (hq : q ∈ shapes N (4+n)) (hn : 4+n+(4+n) ≤ N) :
    coefficient 2 n p q ∈ natPoly := by
  by_cases hv : ∃ s, addBoxes p s = q
  · obtain ⟨s,rfl⟩ := hv
    have B : Band p s := ⟨(mem_shapes.mp hp).1,(mem_shapes.mp hq).1⟩
    obtain ⟨a,ha,he⟩ := kernel_reduction 2 n s hp hq hn
    rw [coefficient,he]
    apply natPoly.mul_mem ha
    apply mass_four_kernel B.separated
    rw [B.mass]
    have h := boxes_add p s
    rw [(mem_shapes.mp hq).2,(mem_shapes.mp hp).2] at h
    omega
  · exact nonvertical 2 n hp hq hn (not_exists.mp hv)

theorem j31 (n : ℕ) {p q : Rows N} (hp : p ∈ shapes N n)
    (hq : q ∈ shapes N (4+n)) (hn : 4+n+(4+n) ≤ N) :
    rowCoefficient 2 n p q ∈ natPoly := by
  have ht := flip_shape hp (by omega)
  have hu := flip_shape hq (by omega)
  have hh := row_positive 2 n ht hu hn (j211 n ht hu hn)
  rwa [flip_twice_shape hp (by omega),flip_twice_shape hq (by omega)] at hh

end
end StanleyJackNearPieri.Exchange
