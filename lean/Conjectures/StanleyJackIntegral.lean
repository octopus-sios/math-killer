import Conjectures.StanleyJackOne
import Conjectures.StanleyJackPieri

/-! # Integral normalization
The p₁ coefficient functional is obtained by repeated contraction. -/

namespace StanleyJackNearPieri.Exchange
open Finset Power
open scoped Classical
noncomputable section

variable {N : ℕ}

private theorem lower_zero (f : Rows N → Q) :
    rowPair 0 (fun p => (H p)⁻¹) f = f 0 := by
  have he : (0:Rows N) ∈ shapes N 0 := by
    exact mem_shapes.mpr ⟨fun _ _ _ => le_rfl,by simp [boxes]⟩
  unfold rowPair
  rw [sum_eq_single_of_mem 0 he]
  · have hh : H (0 : Rows N) = 1 := by simp [H]
    simp [hh,norm_empty]
  · intro p hp h
    exfalso
    apply h
    funext i
    have hh := (mem_shapes.mp hp).2
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := p) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans_eq hh)

private theorem add_at_ones (g : Cycles → Q) (n : ℕ) :
    addCycles α 1 g (ones n).parts = α * g (ones (n+1)).parts := by
  simp [addCycles,avg,massAt,ones,z,Multiset.replicate_succ]

theorem linked_ones {f : Rows N → Q} {g} (h : Link N f g)
    (n : ℕ) (hn : n+n ≤ N) :
    g (ones n).parts =
      (Nat.factorial n : Q) * rowPair n (fun p => (H p)⁻¹) f := by
  induction n generalizing f g with
  | zero =>
    rw [lower_zero,link_vac h]
    simp [ones]
  | succ n ih =>
    obtain ⟨F,hF,hE⟩ := contract_link h 1
    have he : rowPair n (fun p => (H p)⁻¹) F =
        (α*((n:Q)+1)) * rowPair (n+1) (fun p => (H p)⁻¹) f := by
      calc
        _ = rowPair n (fun p => (H p)⁻¹) (up 1 f) := by
          refine sum_congr rfl fun p hp => ?_
          obtain ⟨hm,hb⟩ := mem_shapes.mp hp
          rw [hE p hm (by omega)]
        _ = rowPair (n+1) (dn 1 (fun p => (H p)⁻¹)) f :=
          (row_adjoint 1 (n+1) (by omega) _ _).symm
        _ = _ := by
          unfold rowPair
          rw [mul_sum]
          refine sum_congr rfl fun p hp => ?_
          obtain ⟨hm,hb⟩ := mem_shapes.mp hp
          rw [down_lower _ hm,hb,Nat.cast_succ]
          ring
    apply mul_left_cancel₀ alpha_generic.nonzero
    rw [← add_at_ones g n, ih hF (by omega), he, Nat.factorial_succ]
    push_cast
    ring

/-- Coefficient 1 at p₁ⁿ, or n! on the squarefree monomial. -/
theorem integral_normalization (n : ℕ) (hn : n+n ≤ N) {p : Rows N}
    (hp : p ∈ shapes N n) : scaled n p (ones n) = 1 := by
  obtain ⟨hm,hb⟩ := mem_shapes.mp hp
  obtain ⟨hl,_,h⟩ := represents p hm
  have he : rowPair n (fun q => (H q)⁻¹) (diagram p) = (H p)⁻¹ := by
    unfold rowPair
    rw [sum_eq_single_of_mem p hp]
    · rw [h p (by rw [hb]; exact hp),ite_eq_left rfl,mul_div_cancel_right₀ _ (norm_ne p)]
    · intro q hq hne
      rw [h q (by rw [hb]; exact hq),ite_eq_right hne,mul_zero,zero_div]
  have h₁ := H_ne p
  have h₂ : (Nat.factorial n : Q) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [scaled,monic,encode,linked_ones hl n hn,he,elem_ones]
  field_simp

end
end StanleyJackNearPieri.Exchange
