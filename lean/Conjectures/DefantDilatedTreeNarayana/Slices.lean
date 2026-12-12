import Conjectures.DefantDilatedTreeNarayana.Link
noncomputable section
namespace TreeNarayana
open Finset
variable {F G : Kernel} {d r : ℕ}

abbrev PropDL (F : Kernel) (d : ℕ) := DL (ar F) ∧ Pure (ar F) d

theorem slice_mid (h : DL (five F G)) (k : ℕ) :
    DL (ar (fun h u => link F G k h u)) := by
  let t : V → W := ![0,1,3,4]
  let A (p : V → ℕ) : W → ℕ := ![p 0,p 1,k,p 2,p 3]
  change DL (fun p => five F G (A p))
  apply h.face t
  · intro p i; funext j
    fin_cases i <;> fin_cases j <;> rfl
  · intro p q i hi; fin_cases i <;> exact hi
  · intro p q j hj
    fin_cases j
    · exact ⟨0,rfl,hj⟩
    · exact ⟨1,rfl,hj⟩
    · exact False.elim (lt_irrefl k hj)
    · exact ⟨2,rfl,hj⟩
    · exact ⟨3,rfl,hj⟩

theorem slice_left (h : DL (five F G)) :
    DL (ar (fun h u => link F G h 0 u)) := by
  let t : V → W := ![0,1,2,4]
  let A (p : V → ℕ) : W → ℕ := ![p 0,p 1,p 2,0,p 3]
  change DL (fun p => five F G (A p))
  apply h.face t
  · intro p i; funext j
    fin_cases i <;> fin_cases j <;> rfl
  · intro p q i hi; fin_cases i <;> exact hi
  · intro p q j hj
    fin_cases j
    · exact ⟨0,rfl,hj⟩
    · exact ⟨1,rfl,hj⟩
    · exact ⟨2,rfl,hj⟩
    · exact False.elim (lt_irrefl 0 hj)
    · exact ⟨3,rfl,hj⟩

theorem slice_right (h : DL (five F G)) :
    DL (ar (fun h u => link F G u h 0)) := by
  let t : V → W := ![0,1,3,2]
  let A (p : V → ℕ) : W → ℕ := ![p 0,p 1,p 3,p 2,0]
  change DL (fun p => five F G (A p))
  apply h.face t
  · intro p i; funext j
    fin_cases i <;> fin_cases j <;> rfl
  · intro p q i hi; fin_cases i <;> exact hi
  · intro p q j hj
    fin_cases j
    · exact ⟨0,rfl,hj⟩
    · exact ⟨1,rfl,hj⟩
    · exact ⟨3,rfl,hj⟩
    · exact ⟨2,rfl,hj⟩
    · exact False.elim (lt_irrefl 0 hj)


theorem dl_up (h : DL (ar F)) (a b k l : ℕ) :
    DL (fun p : V → ℕ => cf (F (k + p 2) (l + p 3)) (a + p 0) (b + p 1)) :=
  h.shift ![a,b,k,l]

theorem link_pure (hf : Pure (ar F) d) (hg : Pure (ar G) r) :
    Pure (five F G) (d+r) := by
  intro p hp
  rw [mass5]
  contrapose! hp
  simp only [five,link,cf_sum,cf_mul]
  refine sum_eq_zero fun i hi => sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  have hi' := mem_range.mp hi
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  by_contra hn
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
  have hx := hf ![p 0 - a,p 1 - b,p 3,p 2 - i] h1
  have hy := hg ![a,b,i,p 4] h2
  rw [mass4] at hx hy
  change p 0 - a + (p 1 - b) + p 3 + (p 2 - i) = d at hx
  change a + b + i + p 4 = r at hy
  omega

theorem link_pair (hf : PropDL F d) (hg : PropDL G r) :
    DL (five F G) ∧ Pure (five F G) (d+r) :=
  ⟨link_dl hf.1 hg.1 hf.2 hg.2,link_pure hf.2 hg.2⟩

theorem mid_pure (hf : Pure (five F G) d) (k : ℕ) :
    Pure (ar (fun h u => link F G k h u)) (d-k) := by
  intro p hp
  have hh := hf ![p 0,p 1,k,p 2,p 3] hp
  rw [mass5] at hh
  change p 0 + p 1 + k + p 2 + p 3 = d at hh
  rw [mass4]; omega

end TreeNarayana
