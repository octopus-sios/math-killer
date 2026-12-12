import Conjectures.BalancedArrays.U24Data
import Conjectures.BalancedArrays.U24Division
import Conjectures.BalancedArrays.RankOne

namespace BalancedArrays.U24

open Polynomial

theorem poly_reverse (xs : List ℕ) (i : ℕ) :
    (poly xs.reverse).coeff i = (xs.getD i 0 : ℝ) := by
  induction xs generalizing i with
  | nil => simp [poly,List.getD]
  | cons a xs ih =>
    rw [List.reverse_cons,poly_snoc,coeff_add]
    cases i with
    | zero => simp [List.getD,coeff_zero_eq_eval_zero]
    | succ i =>
      rw [coeff_mul_X,ih]
      simp [List.getD]

theorem params : Params 4 2 := ⟨by decide,by decide⟩

theorem degree (n : ℕ) : (P n 4 2).natDegree = n/2 := by
  rw [params.deg,D]
  omega

theorem Enc.poly_eq {n : ℕ} {xs : List ℕ} (h : Enc n xs) :
    poly xs.reverse = P n 4 2 := by
  ext i
  rw [poly_reverse,h.2,params.coeff]

theorem sound (n : ℕ) (h : pairCheck n = true) :
    Alternates n 4 2 (D (n+1) 4 2) := by
  obtain ⟨hb,ha⟩ := rows_ok n
  let p := (rows n).1.reverse
  let q := (rows n).2.reverse
  let r := if p.length == q.length then 0::p else p
  have he : poly r = P (n+1) 4 2 := by
    unfold r
    split
    · simpa [poly,p] using hb.poly_eq
    exact hb.poly_eq
  have hf : poly q = P n 4 2 := ha.poly_eq
  apply Around.conclusion params
  rw [← he,← hf]
  have hl := params.d_succ n
  apply check_ok (n+1) 1 r q _ _ _ _ _ h
  · rw [he]; exact (params.regular _).ends
  · rw [hf]; exact (params.regular _).ends
  · rw [hf,degree]; simp [q,ha.1]
  · rw [he,hf,params.deg,params.deg]; exact hl.1
  rw [he,hf,params.deg,params.deg]; exact hl.2

theorem sweep_sound {N : ℕ} (h : sweep N = true) (n : ℕ) (hn : n ≤ N) :
    Alternates n 4 2 (D (n+1) 4 2) := by
  apply sound
  induction N with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact h
  | succ N ih =>
    rw [sweep,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hn with rfl|hl
    · exact h.1
    exact ih h.2 (by omega)

/-- Full order, not a prefix of roots, for all pairs with old height ≤ 80. -/
theorem through80 (n : ℕ) (hn : n ≤ 80) :
    Alternates n 4 2 (D (n+1) 4 2) := sweep_sound prefix80 n hn

end BalancedArrays.U24
