import Conjectures.StanleyJackConjugate
import Conjectures.StanleyJackSchur

/-! Ordinary LR normalization at α = 1. Specialize the integral scalar
and divide by the three ordinary hook products. The equality of the
hook products of a shape and its conjugate follows here from duality. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Power

theorem rev_poly (P : Polynomial ℚ) : AtOne (rev (castPoly P)) (P.eval 1) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,Polynomial.eval_add]; exact hp.add hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,one_pow,mul_one]
    have hc : rev (castPoly (Polynomial.C a)) = castPoly (Polynomial.C a) := by
      have hh := map_ratCast (rev.comp (castPoly.comp Polynomial.C)) a
      have he := map_ratCast (castPoly.comp Polynomial.C) a
      simp only [RingHom.comp_apply,Rat.cast_id] at hh he
      exact hh.trans he.symm
    rw [hc,show castPoly Polynomial.X = α from RatFunc.algebraMap_X,rev_alpha]
    have ht : AtOne (α⁻¹ ^ n) 1 := by
      induction n with
      | zero => rw [pow_zero]; exact .one
      | succ n ih =>
        rw [pow_succ]
        simpa using ih.mul (AtOne.alpha.inv one_ne_zero)
    simpa using (AtOne.poly (Polynomial.C a)).mul ht

theorem AtOne.reciprocal {u : Q} {v : ℚ} (h : AtOne u v) : AtOne (rev u) v := by
  obtain ⟨A,B,hB,hx,hy⟩ := h
  have hn : castPoly B ≠ 0 := by
    intro he
    have := (AtOne.poly B).unique (by rw [he]; exact AtOne.zero)
    exact hB this
  rw [(eq_div_iff hn).mpr hx,div_eq_mul_inv,map_mul,map_inv₀,← div_eq_mul_inv,(eq_div_iff hB).mpr hy]
  exact (rev_poly A).div (rev_poly B) hB

theorem AtOne.dualize {u : Q} {v : ℚ} (h : AtOne u v) (m : ℕ) :
    AtOne (α^m * rev u) v := by
  induction m with
  | zero => rw [pow_zero,one_mul]; exact h.reciprocal
  | succ m ih => rw [pow_succ',mul_assoc]; simpa using AtOne.alpha.mul ih

def ordinary (p : Rows N) : ℚ :=
  ∏ i, ∏ r ∈ range (p i), ((r:ℚ)+(leg p i (p i-1-r)+1))

theorem ordinary_pos (p : Rows N) : 0 < ordinary p :=
  prod_pos fun _ _ => prod_pos fun _ _ => by positivity

theorem ordinary_low (p : Rows N) : AtOne (H p) (ordinary p) := by
  refine AtOne.prod fun i _ => AtOne.prod fun r _ => ?_
  simpa only [Nat.cast_add,Nat.cast_one] using AtOne.linear r (leg p i (p i-1-r)+1)

theorem ordinary_high (p : Rows N) : AtOne (H' p) (ordinary p) := by
  refine AtOne.prod fun i _ => AtOne.prod fun r _ => ?_
  simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using
    AtOne.linear (r+1) (leg p i (p i-1-r))

theorem ordinary_flip {p : Rows N} (n : ℕ) (hn : n+n ≤ N) (hp : p ∈ shapes N n) :
    ordinary (flipRows p) = ordinary p := by
  have he := dual_scalar (scaled n p) (scaled n p)
  rw [jack_dual n hn hp,scaled_norm n hn (flip_shape hp (by omega)),scaled_norm n hn hp] at he
  have hh := (ordinary_low (flipRows p)).mul (ordinary_high (flipRows p))
  rw [he] at hh
  have hw := hh.unique (((ordinary_low p).mul (ordinary_high p)).dualize (2*n))
  have hp' := ordinary_pos p
  have hq' := ordinary_pos (flipRows p)
  have hc : (ordinary (flipRows p)-ordinary p)*(ordinary (flipRows p)+ordinary p) = 0 := by
    linear_combination hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (add_pos hq' hp').ne')

/-- LR multiplicity using the integral Jack specialization. The
ordinary hook product for either near-hook of size r+2 is r!(r+2). -/
def LR (r : ℕ) (p q : Rows N) (g : Q) (m : ℚ) : Prop :=
  AtOne g (m*((Nat.factorial r:ℚ)*(r+2)*ordinary p*ordinary q))

theorem lr_unique {r : ℕ} {p q : Rows N} {g : Q} {m l : ℚ}
    (h : LR r p q g m) (k : LR r p q g l) : m=l := by
  have hp := ordinary_pos p
  have hq := ordinary_pos q
  exact mul_right_cancel₀ (by positivity) (AtOne.unique h k)

theorem lr_vertical (r n : ℕ) {p : Rows N} (s : Finset (Fin N))
    (hp : p ∈ shapes N n) (hq : addBoxes p s ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N) :
    LR r p (addBoxes p s) (coefficient r n p (addBoxes p s)) (((s.image p).card:ℚ)-1) := by
  have hd := (((AtOne.nat (Nat.factorial r)).mul
    ((AtOne.alpha.add (AtOne.nat r)).add AtOne.one)).mul
    (ordinary_low p)).mul (ordinary_high (addBoxes p s))
  have hb : (Nat.factorial r:Q)*(α+r+1)*H p*H' (addBoxes p s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r)
      (by simpa [add_assoc] using alpha_generic.ne_neg (r+1))) (H_ne _)) (H'_ne _)
  have he := (schur_vertical _ _ _ hp hq hn).mul hd
  rw [monicCoefficient,div_mul_cancel₀ _ hb,show (1:ℚ)+r+1 = r+2 by ring] at he
  exact he

def rowCoefficient (r n : ℕ) (p q : Rows N) :=
  scalar α (Power.mul (nearRow α r) (scaled n p)) (scaled (r+2+n) q)

theorem transfer_lr (r n : ℕ) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N) {m : ℚ} (h : LR r p q (coefficient r n p q) m) :
    LR r (flipRows p) (flipRows q) (rowCoefficient r n (flipRows p) (flipRows q)) m := by
  rw [LR,ordinary_flip n (by omega) hp,ordinary_flip _ hn hq,rowCoefficient,near_dual r n hn hp hq]
  exact AtOne.dualize h _

end
end StanleyJackNearPieri.Exchange
