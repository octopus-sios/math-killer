import Conjectures.DefantDilatedTreeNarayana.Link

/-! # Gluing at the height/column seam

The two off-seam Hessian formulas overlap in a rank-one positive
semidefinite correction. It is the *larger* matrix that is known
to have the signature bound.
-/
noncomputable section
namespace TreeNarayana
open Finset

def band (p : V → ℕ) := p 2 + p 3
def side (i : V) : ℝ := if i = 2 ∨ i = 3 then 1 else 0

def incB (i : V) : ℕ := if i = 2 ∨ i = 3 then 1 else 0

theorem band_inc (p : V → ℕ) (i : V) : band (p + e i) = band p + incB i := by
  fin_cases i <;> simp [band,e,incB] <;> omega

theorem seam {F P Q : Arr V} {M : ℕ} (C : ℕ → ℕ → ℝ)
    (hc : ∀ a b, 0 ≤ C a b) (hp : DL P) (hq : DL Q)
    (hplus : ∀ p, M ≤ band p → F p = P p)
    (hminus : ∀ p, band p ≤ M → F p = Q p)
    (hedge : ∀ p, band p = M + 1 → Q p = F p + C (p 0) (p 1)) (p) :
    Sig (Hess F p) := by
  by_cases h : M ≤ band p
  · convert hp.sig p using 1
    funext i j
    exact hplus _ (by rw [band_inc,band_inc]; omega)
  have he (i : V) : incB i ≤ 1 := by unfold incB; split <;> omega
  by_cases h1 : band p + 1 = M
  · convert (hq.sig p).minus side (hc (p 0) (p 1)) using 1
    funext i j
    by_cases hi : i = 2 ∨ i = 3
    · by_cases hj : j = 2 ∨ j = 3
      · have hb := hedge (p + e i + e j) (by rw [band_inc,band_inc]; simp [incB,hi,hj]; omega)
        have h0 : (p + e i + e j) 0 = p 0 := by
          rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [e]
        have h1' : (p + e i + e j) 1 = p 1 := by
          rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [e]
        simp only [Hess,side,hi,hj,↓reduceIte,mul_one,hb,h0,h1',add_sub_cancel_right]
      simp only [Hess,side,hi,hj,↓reduceIte,mul_zero,sub_zero]
      exact hminus _ (by rw [band_inc,band_inc]; simp [incB,hi,hj,h1])
    have hj := he j
    simp only [Hess,side,hi,↓reduceIte,mul_zero,zero_mul,sub_zero]
    exact hminus _ (by rw [band_inc,band_inc,show incB i = 0 by simp [incB,hi]]; omega)
  convert hq.sig p using 1
  funext i j
  have := he i
  have := he j
  exact hminus _ (by rw [band_inc,band_inc]; omega)

/-- Only one non-singleton block needs lower/upper bounds. -/
def box (d lo hi : ℕ) (u : V → ℕ) (p : V → ℕ) : Prop :=
  mass p = d ∧ (∀ i, p i ≤ u i) ∧ lo ≤ band p ∧ band p ≤ hi

theorem box_ex {p q : V → ℕ} {u : V → ℕ} {d lo hi : ℕ}
    (hp : box d lo hi u p) (hq : box d lo hi u q) (i : V) (h : q i < p i) :
    ∃ j r, p j < q j ∧ r + e i = p + e j ∧ box d lo hi u r := by
  obtain ⟨hp,pu,pl,ph⟩ := hp
  obtain ⟨hq,qu,ql,qh⟩ := hq
  have hj : ∃ j, p j < q j ∧ lo + incB i ≤ band p + incB j ∧
      band p + incB j ≤ hi + incB i := by
    by_contra! hn
    have h0 := hn 0
    have h1 := hn 1
    have h2 := hn 2
    have h3 := hn 3
    rw [mass4] at hp hq
    unfold band at *
    fin_cases i <;> norm_num [incB] at h0 h1 h2 h3 h <;> omega
  obtain ⟨j,hj,hlo,hhi⟩ := hj
  obtain ⟨s,hs⟩ := peel (p := p) (i := i) (by omega)
  let r := s + e j
  have E : r + e i = p + e j := by rw [hs]; exact add_right_comm _ _ _
  have hb := congrArg band E
  rw [band_inc r i,band_inc p j] at hb
  refine ⟨j,r,hj,E,?_,?_,by omega,by omega⟩
  · have := congrArg mass E
    rw [mass_inc r i,mass_inc p j] at this
    omega
  intro t
  have ee := congrFun E t
  by_cases ht : t = j
  · subst t; simp at ee; have := qu j; omega
  simp [ht] at ee; have := pu t; omega

theorem box_dl {F : Arr V} {d lo hi : ℕ} {u : V → ℕ}
    (nn : ∀ p, 0 ≤ F p) (pos : ∀ p, 0 < F p ↔ box d lo hi u p)
    (sig : ∀ p, Sig (Hess F p)) : DL F where
  nn := nn
  sig := sig
  ex := by
    intro p q hp hq i hi
    obtain ⟨j,r,hj,he,hr⟩ := box_ex ((pos p).mp hp) ((pos q).mp hq) i hi
    exact ⟨j,r,hj,he,(pos r).mpr hr⟩

end TreeNarayana
