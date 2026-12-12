import Conjectures.BalancedArrays.U24Positive

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The exact quadrature works independently of the starting phases. -/

open Finset
variable {N m : ℕ} {ω : ℂ}

lemma translated (ho : IsPrimitiveRoot ω N) (hN : 2*m < N)
    {r : ℂ} (hr : r^4 = -(x:ℂ)) (X Y Z : ℂ) (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0) :
    quad N ω (fun a b c => signal r (X*a) (Y*b) (Z*c) ^ m) =
      (N:ℂ)^3 * (val m x:ℂ) := by
  rw [← quadrature ho hN hr]
  have regroup (e f g : ℂ) : quad N ω (fun a b c => signal r (e*a) (f*b) (g*c) ^ m) =
      ∑ A : Matrix01 m 4, quad N ω (fun a b c => term r (e*a) (f*b) (g*c) A) := by
    simp only [quad,signal_pow]
    rw [sum_comm (s:=univ)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s:=univ)]
    apply sum_congr rfl
    intro j _
    rw [sum_comm (s:=univ)]
  have he := regroup 1 1 1
  simp only [one_mul] at he
  rw [regroup,he]
  apply sum_congr rfl
  intro A _
  let M := margin A
  let t := pulse X (M 0 + M 1) (M 2 + M 3) * pulse Y (M 0 + M 2) (M 1 + M 3) *
    pulse Z (M 0 + M 3) (M 1 + M 2)
  have he' (a b c : ℂ) : term r (X*a) (Y*b) (Z*c) A = t * term r a b c A := by
    unfold term
    split
    · simp only [wave,pulse,t,M,mul_pow,div_eq_mul_inv,mul_inv];ring
    ring
  have hh : quad N ω (fun a b c => term r (X*a) (Y*b) (Z*c) A) =
      t * quad N ω (fun a b c => term r a b c A) := by simp only [quad,he',mul_sum]
  rw [hh,term_sum ho hN]
  by_cases h : M 0 = M 1 ∧ M 0 = M 2 ∧ M 0 = M 3
  · have ht : t = 1 := by
      unfold t pulse
      rw [← h.1,← h.2.1,← h.2.2,div_self (pow_ne_zero _ hx),div_self (pow_ne_zero _ hy),
        div_self (pow_ne_zero _ hz),one_mul,one_mul]
    rw [ht,one_mul]
  have hn (k : ℕ) : ¬valid 2 (fun _ => (k:ℤ)) A := by
    intro hv
    have H (i : Fin 4) : M i = k := Int.natCast_inj.mp ((margin_int A i).trans (hv.1 i))
    exact h ⟨(H 0).trans (H 1).symm,(H 0).trans (H 2).symm,(H 0).trans (H 3).symm⟩
  simp [hn]

end
end BalancedArrays.U24.Shell
