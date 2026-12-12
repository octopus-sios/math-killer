import Conjectures.BinderVecchiRefinedHodgeRoots.Flags
import Conjectures.BinderVecchiRefinedHodgeRoots.Homology
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! No matrix, geometric, asymptotic or polynomial hypotheses on
the existential counterexample. We rule out *any* split polynomial
whose coefficients are the Koszul dimensions, and prove nonsplitting
for every finite cutoff through at least x³. -/
namespace BinderVecchiRefinedHodgeRoots.Example
noncomputable section
open Classical Function Set
set_option autoImplicit false
set_option maxHeartbeats 800000

open Polynomial
variable {E : Type} [Fintype E] {p : ℕ}

private theorem lower {b w t n : ℕ}
    (hw : p^4 ≤ 2*w) (hd : 4*n ≤ t)
    (h : t^2*w ≤ b + t*n*p^4) :
    t^2*p^4 ≤ 4*b := by
  have large : t^2*p^4 ≤ 2*(t^2*w) := by
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ hw
  have small : 4*(t*n*p^4) ≤ t^2*p^4 := by
    calc
      _ = t*(4*n)*p^4 := by ring
      _ ≤ t*t*p^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
      _ = _ := by ring
  omega

theorem gap (M : Flats E 4) (hp : 67108864 ≤ p) (hD : Fintype.card (D E) ≤ 4*p^4)
    {I J W : Type} [Fintype I] [Fintype J] [Fintype W]
    (s : Tops M I W) (u : Injective s.c) (l : Long M J W)
    (hs : p^8 ≤ 4*Fintype.card I) (hl : p^9 ≤ 2*Fintype.card J)
    (hw : p^4 ≤ 2*Fintype.card W) (h : Cost (Weak M) (256*p^8)) :
    betti (double M) 2 ^ 2 < betti (double M) 1 * betti (double M) 3 := by
  let i := Fintype.card I
  let j := Fintype.card J
  have a : i^2*p^4 ≤ 4 * betti (double M) 1 := by
    apply lower (n := 8) hw
    · have h₈ : 67108864 ≤ p^8 := hp.trans (by
        simpa using Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ 8 by decide))
      unfold i; omega
    apply (b₁ M s u).trans
    apply Nat.add_le_add_left
    calc
      _ ≤ 2*i*(4*p^4) := Nat.mul_le_mul_left _ hD
      _ = _ := by ring
  have c : j^2*p^4 ≤ 4 * betti (double M) 3 := by
    apply lower (n := 24*(256*p^8)) hw
    · have h₉ : 67108864*p^8 ≤ p^9 := by
        rw [show p^9 = p*p^8 by ring]
        exact Nat.mul_le_mul_right _ hp
      unfold j; omega
    apply (b₃ M l).trans
    apply Nat.add_le_add_left
    calc
      _ ≤ 6*j*(256*p^8)*(4*p^4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h.card) hD
      _ = _ := by ring
  have b : betti (double M) 2 ≤ 1048576*p^20 := by
    apply (b₂ M h).trans
    calc
      _ ≤ 4*(256*p^8)^2*(4*p^4) := Nat.mul_le_mul_left _ hD
      _ = _ := by ring
  have lo : p^42 ≤ 1024 * (betti (double M) 1 * betti (double M) 3) := by
    calc
      _ = ((p^8)^2*p^4)*((p^9)^2*p^4) := by ring
      _ ≤ ((4*i)^2*p^4)*((2*j)^2*p^4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _))
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _))
      _ = 64*((i^2*p^4)*(j^2*p^4)) := by ring
      _ ≤ 64*((4*betti (double M) 1)*(4*betti (double M) 3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul a c)
      _ = _ := by ring
  have hi : 1024 * betti (double M) 2 ^ 2 < p^42 := by
    calc
      _ ≤ 1024*(1048576*p^20)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
      _ = (1024*1048576^2)*p^40 := by ring
      _ < p^2*p^40 := Nat.mul_lt_mul_of_pos_right
        (lt_of_lt_of_le (by norm_num : (1024:ℕ)*1048576^2 < 67108864^2)
          (Nat.pow_le_pow_left hp _)) (pow_pos (by omega) _)
      _ = _ := by ring
  omega

theorem witness :
    ∃ (E : Type) (i : Fintype E), letI := i; ∃ (M : Flats (Option E) 7),
      8 ≤ Fintype.card (Option E) ∧ betti M 2 ^ 2 < betti M 1 * betti M 3 := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes 67108864
  letI : Fact p.Prime := ⟨prime⟩
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  let f : K →+* K := frobenius K p
  have hk : Fintype.card K = p^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by decide)
  have pow (x : K) : f x = x^p := rfl
  have inv (x : K) : f (f x) = x := by
    rw [pow,pow,← pow_mul,← sq,← hk]
    exact FiniteField.pow_card x
  have h : Fintype.card (D (Pt K)) = 2*(p^4+p^2) := by
    simp only [D,Pt,Fintype.card_sum,Fintype.card_prod,hk]; ring
  have h2 : 8 ≤ p^2 := le_trans (by decide : 8 ≤ 67108864^2) (Nat.pow_le_pow_left hp _)
  have h4 : p^2 ≤ p^4 := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨D (Pt K),inferInstance,double (geo f),?_,?_⟩
  · rw [Fintype.card_option,h]; omega
  have t := prime.one_lt
  exact gap (geo f) hp (by rw [h]; omega) (small f) cap_inj (tall f)
    (short_size t hk) (tall_size f t hk pow) (wedge_size t hk)
    (weakCost f t hk (beamCost t pow inv))

private def disc (g : ℝ[X]) := g.coeff 1 ^ 2 - 2*g.coeff 0*g.coeff 2

private theorem mul_disc (g : ℝ[X]) (a : ℝ) :
    disc ((X-C a)*g) = g.coeff 0 ^ 2 + a^2*disc g := by
  unfold disc
  simp [sub_mul,coeff_sub,coeff_C_mul,coeff_X_mul]
  ring

private theorem real_disc (c : ℝ) (s : Multiset ℝ) :
    0 ≤ disc (C c * (s.map (fun a => X - C a)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp [disc,coeff_C]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_disc]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih)

/-- Degree-one ordinary refined Hodge–Poincaré coefficients through d = N-1. -/
def refinedPrefix (M : Flats (Option E) 7) (N : ℕ) : ℝ[X] :=
  ∑ d ∈ Finset.range N, C (betti M d : ℝ) * X^d

theorem prefix_coeff (M : Flats (Option E) 7) {N d : ℕ} (h : d < N) :
    (refinedPrefix M N).coeff d = (betti M d : ℝ) := by
  simp [refinedPrefix,finsetSum_coeff,coeff_C_mul_X_pow,Finset.mem_range,h]

theorem obstruction (M : Flats (Option E) 7) (g : ℝ[X])
    (h : betti M 2 ^ 2 < betti M 1 * betti M 3)
    (e : ∀ d < 4, g.coeff d = (betti M d : ℝ)) : ¬ g.Splits := by
  intro s
  have z : g.coeff 0 = 0 := by rw [e 0 (by decide),bzero M (by decide),Nat.cast_zero]
  have sp : (X*g.divX).Splits := by
    rwa [show X*g.divX = g by simpa [z] using X_mul_divX_add g]
  have a : 0 ≤ disc g.divX := by
    rw [sp.of_X_mul.eq_prod_roots]
    exact real_disc _ _
  have lt : (betti M 2 : ℝ)^2 < (betti M 1 : ℝ) * (betti M 3 : ℝ) := by
    exact_mod_cast h
  unfold disc at a
  simp only [coeff_divX] at a
  rw [e 2 (by decide),e 1 (by decide),e 3 (by decide)] at a
  nlinarith [sq_nonneg (betti M 2 : ℝ)]

/-- A rank-seven simple matroid with 1 ≤ n-r and no split real polynomial
having the prescribed H₁ coefficients. Every truncation from x³ onward
also fails, independently of any finiteness theorem for Tor. -/
theorem counterexample :
    ∃ (E : Type) (i : Fintype E), letI := i; ∃ (M : Flats (Option E) 7),
      1 ≤ Fintype.card (Option E) - 7 ∧
      betti M 2 ^ 2 < betti M 1 * betti M 3 ∧
      (∀ N ≥ 4, ¬ (refinedPrefix M N).Splits) ∧
      ¬ ∃ g : ℝ[X], (∀ d, g.coeff d = (Module.finrank ℚ (H₁ M d) : ℝ)) ∧ g.Splits := by
  obtain ⟨E,i,M,n,h⟩ := witness
  letI := i
  exact ⟨E,i,M,by omega,h,fun _ l =>
    obstruction M _ h (fun _ k => prefix_coeff M (lt_of_lt_of_le k l)),
    by rintro ⟨g,e,s⟩; exact obstruction M g h (fun d _ => by rw [e d,hodge]) s⟩

end
end BinderVecchiRefinedHodgeRoots.Example
