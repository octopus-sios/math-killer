import Conjectures.ThompsonCloud
import Conjectures.ThompsonPolar

/-! A repeated orbit of length at least three. In dimension at most seven
it has length exactly three, and all other nontrivial orbits are absent. -/
namespace ThompsonCyclicMatrix.Binary
open Matrix Module LinearMap Equiv Finset
noncomputable section
variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι K} {z : K}

open scoped Classical
variable [CharP K 2] [IsAlgClosed K]

structure Big (A : Matrix ι ι K) (z : K) : Prop where
  hn : Fintype.card ι ≤ 7
  ha : bin A
  hz : z^2 ≠ z
  hg : (z^2)^2 ≠ z
  hd : 1 < d A z

def orb (z : K) : Finset K := {(z^2)^2,z^2,z}

omit [IsAlgClosed K] in
lemma squ {x y : K} : x^2 = y^2 ↔ x = y := (_root_.frobenius K 2).injective.eq_iff

omit [CharP K 2] [IsAlgClosed K] in
lemma Big.tr (h : Big A z) : Big Aᵀ z :=
  ⟨h.hn,h.ha.tr,h.hz,h.hg,by rw [dt]; exact h.hd⟩

omit [DecidableEq ι] [CharP K 2] [IsAlgClosed K] in
lemma Big.nz (h : Big A z) : z ≠ 0 := by
  intro e; exact h.hz (by rw [e]; simp)

omit [DecidableEq ι] [IsAlgClosed K] in
lemma Big.out (h : Big A z) : 1 ∉ orb z := by
  have he := nzsq h.hz
  have he' := nzsq (z := z^2) (mt squ.mp h.hz)
  simp only [orb,mem_insert,mem_singleton] at *
  tauto

omit [DecidableEq ι] in
lemma Big.six (h : Big A z) : 6 ≤ ∑ a ∈ orb z, d A a := by
  have ht := h.ha.sq _ h.hd
  have hu := h.ha.sq _ ht
  have he : (z^2)^2 ∉ ({z^2,z} : Finset K) := by simp [squ,h.hz,h.hg]
  rw [orb, sum_insert he, sum_pair h.hz]; have := h.hd; omega

omit [DecidableEq ι] in
lemma Big.small (h : Big A z) {w} (hw : w ∉ orb z) : d A w ≤ 1 := by
  have g := budget A (insert w (orb z))
  rw [sum_insert hw] at g
  have := h.six; have := h.hn; omega

omit [DecidableEq ι] in
lemma Big.cube (h : Big A z) : ((z^2)^2)^2 = z := by
  have ht := h.ha.sq _ (h.ha.sq _ (h.ha.sq _ h.hd))
  by_contra e
  apply ht.not_ge
  apply h.small
  simp only [orb, mem_insert, mem_singleton, squ, e, h.hg, h.hz, or_self, not_false_eq_true]

omit [DecidableEq ι] in
lemma Big.inv (h : Big A z) : z⁻¹ ∉ orb z := by
  have aux : z⁻¹ ≠ z^2 := by
    intro e
    apply h.hg; rw [← e, inv_pow, ← e, inv_inv]
  simp only [orb, mem_insert, mem_singleton]
  rintro (e|e|e)
  · apply aux
    have r := h.cube
    rw [← e, inv_pow] at r
    exact (congrArg (·⁻¹) r.symm).trans (inv_inv _)
  · exact aux e
  · have g : z^2 = 1 := by rw [sq]; exact (congrArg (· * z) e.symm).trans (inv_mul_cancel₀ h.nz)
    apply h.hz; rw [g, ← squ (x := 1), one_pow, g]

omit [DecidableEq ι] [IsAlgClosed K] in
lemma bin.pos (ha : bin A) (h : 0 < d A z) : 0 < d A (z^2) := by
  obtain ⟨x,hx,nx⟩ := witness h
  let f := _root_.frobenius K 2
  have hm : A.map f = A := by ext a b; exact ha a b
  have he : f ∘ x ∈ E A (z^2) := by
    apply mem.mpr; ext i
    have e := f.map_mulVec A x i
    rw [hm,mem.mp hx,Pi.smul_apply,smul_eq_mul,map_mul] at e
    exact e.symm
  by_contra! e
  rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero e)] at he
  apply nx; ext i; apply f.injective
  change f (x i) = f 0
  rw [map_zero]; exact congrFun (show f ∘ x = 0 from he) i

omit [DecidableEq ι] in
lemma Big.other (h : Big A z) {w} (hw : w ∉ orb z) (ne : w^2 ≠ w) : d A w = 0 := by
  by_contra e
  have hm : w^2 ∉ orb z := by
    simp only [orb,mem_insert,mem_singleton] at hw ⊢
    rintro (a|a|a)
    · exact hw (.inr (.inl (squ.mp a)))
    · exact hw (.inr (.inr (squ.mp a)))
    · exact hw (.inl (squ.mp (a.trans h.cube.symm)))
  have g := budget A (insert (w^2) (insert w (orb z)))
  rw [sum_insert (by simp [ne,hm]), sum_insert hw] at g
  have := h.ha.pos (Nat.pos_of_ne_zero e)
  have := h.six; have := h.hn; omega

omit [DecidableEq ι] in
lemma Big.cloud (h : Big A z) (i : ι) :
    6 ≤ finrank K (bundle A (orb z)) ∧ bundle A (orb z) ≤ flat K (N A z i) ∧
    5 ≤ #(N A z i) := by
  have f : 6 ≤ finrank K (bundle A (orb z)) := by rw [dim_bundle]; exact h.six
  have g : bundle A (orb z) ≤ flat K (N A z i) := by
    apply flat_bundle
    intro w hw a e
    simp only [orb, mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact h.ha.cuts_sq (h.ha.cuts_sq e)
    · exact h.ha.cuts_sq e
    · exact e
  exact ⟨f,g,by have := f.trans ((Submodule.finrank_mono g).trans (flat_le nN)); omega⟩

lemma Big.deg (h : Big A z) (i : ι) : 4 ≤ #(N A z i ∩ N Aᵀ z i) := by
  have g := card_union_add_card_inter (N A z i) (N Aᵀ z i)
  have hh : N A z i ∪ N Aᵀ z i ⊆ univ.erase i := by
    intro a ha
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl; exact (mem_union.mp ha).elim nN nN
  have hc := card_le_card hh
  rw [card_erase_of_mem (mem_univ _),card_univ] at hc
  have := (h.cloud i).2.2; have := (h.tr.cloud i).2.2; have := h.hn; omega

lemma Big.full (h : Big A z) (ho : 0 < d A 1) (hb : ∀ i j, edge A z i j → Bad A i j)
    (i j : ι) (ne : i ≠ j) : cuts Aᵀ z i j := by
  obtain ⟨x,hx,nx⟩ := witness ho
  have same (a b : ι) : x a = x b := by
    let s (i : ι) := N A z i ∩ N Aᵀ z i
    have g := card_union_add_card_inter (s a) (s b)
    have hh := (card_le_univ (s a ∪ s b)).trans h.hn
    have f : 4 ≤ #(s a) := h.deg a
    have r : 4 ≤ #(s b) := h.deg b
    obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < #(s a ∩ s b))
    simp only [s,mem_inter,mN] at hk
    exact ((hb a k hk.1).fixed hx).trans ((hb b k hk.2).fixed hx).symm
  obtain ⟨f,g,r⟩ := h.tr.cloud i
  by_contra e
  have l : N Aᵀ z i ⊆ (univ.erase i).erase j := by
    intro a ha
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_, mem_univ _⟩⟩
    · rintro rfl; exact e (mN.mp ha)
    · rintro rfl; exact nN ha
  have hc := card_le_card l
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ] at hc
  have := flat_le (K := K) (nN (i := i) (A := Aᵀ) (z := z))
  have := h.hn
  have eq := Submodule.eq_of_le_of_finrank_le g (by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < #(N Aᵀ z i))
  exact nx (funext fun b => (same b a).trans (singleton_orth h.out eq hx ha))

lemma Big.swap (h : Big A z) (ho : d A 1 ≤ 1) :
    ∃ i j, edge A z i j ∧ finrank K (Z A 1 (Equiv.swap i j)) ≤ 1 := by
  obtain ⟨a,b,e⟩ := edge_exists h.hd
  by_cases ez : d A 1 = 0
  · exact ⟨a,b,e,swap_small ez a b⟩
  by_contra! g
  have hb (i j) (e : edge A z i j) : Bad A i j := ho.trans_lt (g _ _ e)
  have ht (i j) (e : edge Aᵀ z i j) : Bad Aᵀ i j :=
    (hb i j (by simpa only [transpose_transpose] using e.tr)).tr
  have hp := Nat.pos_of_ne_zero ez
  have had : AllBad A := fun i j ne =>
    hb i j ⟨by simpa only [transpose_transpose] using h.tr.full (by rwa [dt]) ht i j ne,
      h.full hp hb i j ne⟩
  exact h.hd.not_ge ((reciprocal had hp a h.nz).trans (h.small h.inv))


end
end ThompsonCyclicMatrix.Binary
