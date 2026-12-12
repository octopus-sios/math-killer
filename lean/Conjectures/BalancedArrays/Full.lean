import Conjectures.BalancedArrays.Binomial
import Conjectures.BalancedArrays.Reverse

/-! Raise the dimension at full rank. The operation T ∘ revP ∘ T maps the
d-th binomial power to the next one up to a positive factorial. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {d n : ℕ}

theorem Around.cancel {p q : ℝ[X]} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : Ends p) (hq : Ends q) (h : Around (Polynomial.C a*p) (Polynomial.C b*q)) :
    Around p q := by
  obtain ⟨_,_,hl,hr,v,hv,hs⟩ := h
  have d₁ : (Polynomial.C a*p).natDegree = p.natDegree := by
    rw [natDegree_mul (by simp [ha.ne']) hp.nz,natDegree_C,zero_add]
  have d₂ : (Polynomial.C b*q).natDegree = q.natDegree := by
    rw [natDegree_mul (by simp [hb.ne']) hq.nz,natDegree_C,zero_add]
  rw [d₂] at hv hs
  refine ⟨hp,hq,by omega,by omega,v,hq.full hv.pos hv.inc ?_,?_⟩
  · intro j hj
    have H := hv.root j hj
    rw [eval_mul,eval_C] at H
    exact (mul_eq_zero.mp H).resolve_left hb.ne'
  intro j hj
  have H := hs j hj
  rw [eval_mul,eval_C,mul_left_comm] at H
  exact pos_of_mul_pos_right H ha.le

namespace Complete
theorem lift_eq (hd : 0 < d) (n : ℕ) :
    raiseP n (revP (raiseP n (P n d d))) =
      Polynomial.C (n.factorial:ℝ) * P n (d+1) (d+1) := by
  have hh := ((params hd).regular n).ends
  have he := (hh.lift_deg (deg hd n).le).trans (deg hd n)
  ext i
  rw [coeff_lift,coeff_C_mul,coeff (by omega : 0 < d+1)]
  by_cases hi : i ≤ n
  · rw [revP_coeff _ (by omega), he, coeff_lift,coeff hd,Nat.choose_symm hi,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_symm hi, ← Nat.choose_mul_factorial_mul_factorial hi]
    push_cast
    ring
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hi),Nat.choose_eq_zero_of_lt (not_le.mp hi)]

theorem grow (hd : 0 < d) (n : ℕ) (h : Around (P n d d) (P (n+1) d d)) :
    Around (P n (d+1) (d+1)) (P (n+1) (d+1) (d+1)) := by
  have H := h.lifted (deg hd n).le (deg hd (n+1)).le
  have e₁ := (h.1.lift_deg (deg hd n).le).trans (deg hd n)
  have e₂ := (h.2.1.lift_deg (deg hd (n+1)).le).trans (deg hd (n+1))
  have J := H.reverse (by omega)
  have K := J.lifted (H.1.revP_deg.trans e₁).le (H.2.1.revP_deg.trans e₂).le
  rw [lift_eq hd,lift_eq hd] at K
  exact Around.cancel (by exact_mod_cast Nat.factorial_pos n)
    (by exact_mod_cast Nat.factorial_pos (n+1))
    ((params (by omega : 0 < d+1)).regular n).ends ((params (by omega : 0 < d+1)).regular _).ends K

theorem base (n : ℕ) : Around (P n 2 2) (P (n+1) 2 2) := by
  have h := params (by decide : 0 < 2)
  obtain ⟨u,hu,hf⟩ := Pair.adjacent h (by decide) n
  have hd : (P (n+1) 2 2).natDegree = (P n 2 2).natDegree+1 := by
    rw [deg h.dim,deg h.dim]
  have hp := (h.regular n).ends
  have hq := (h.regular (n+1)).ends
  obtain ⟨v,hv,hs,_⟩ := next_roots hp hq hu hd.le hf
  exact ⟨hp,hq,by omega,hd.le,v,hv,hs⟩

theorem all (hd : 2 ≤ d) (n : ℕ) : Around (P n d d) (P (n+1) d d) := by
  induction d, hd using Nat.le_induction with
  | base => exact base n
  | succ d hd ih => exact grow (by omega) n ih

end Complete

/-- All full-rank pairs, in arbitrary dimension at least two. -/
theorem full_rank (hd : 2 ≤ d) (n : ℕ) : Alternates n d d (D (n+1) d d) := by
  have hp : 0 < d := by omega
  have h := Complete.params hp
  have hdg : (P (n+1) d d).natDegree = (P n d d).natDegree+1 := by
    rw [Complete.deg hp, Complete.deg hp]
  obtain ⟨u,v,hu,hv,hs,ht⟩ := (Complete.all hd n).lists hdg
  unfold Alternates
  dsimp only
  rw [min_eq_right (h.d_succ n).1, min_self, ← h.deg, ← h.deg]
  exact ⟨u,v,hu,hv,hs,fun i hi => ht _ (by omega)⟩

end
end BalancedArrays
