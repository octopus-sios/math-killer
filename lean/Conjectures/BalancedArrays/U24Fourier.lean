import Conjectures.BalancedArrays.U24Turan
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Exact finite cubature at the three consecutive heights. No integral
convergence or limiting argument is needed for coefficient extraction. -/
namespace BalancedArrays.U24
noncomputable section
open Finset
open scoped Classical

variable {N h : ℕ} {ω : ℂ}

def pulse (u : ℂ) (a b : ℕ) := u^a / u^b

theorem pulse_sum (ho : IsPrimitiveRoot ω N) {a b : ℕ}
    (ha : a < N) (hb : b < N) :
    ∑ i ∈ range N, pulse (ω^i) a b = if a=b then (N:ℂ) else 0 := by
  have hw := ho.ne_zero (by omega)
  by_cases he : a=b
  · subst b
    simp [pulse,div_self (pow_ne_zero _ (pow_ne_zero _ hw))]
  let z := ω^a / ω^b
  have hz : z ≠ 1 := fun H => he (ho.pow_inj ha hb ((div_eq_one_iff_eq (pow_ne_zero _ hw)).mp H))
  have hz' : z^N = 1 := by
    unfold z
    rw [div_pow,pow_right_comm ω a N,pow_right_comm ω b N,ho.pow_eq_one]
    simp
  rw [ite_eq_right he]
  have heq (i : ℕ) : pulse (ω^i) a b = z^i := by
    unfold pulse z
    rw [div_pow,pow_right_comm ω a i,pow_right_comm ω b i]
  simp_rw [heq]
  have H := geom_sum_mul z N
  rw [hz',sub_self] at H
  exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hz)

def wave (r u v w : ℂ) (a b c d : ℕ) :=
  r^(a+b+c+d) * pulse u (a+b) (c+d) * pulse v (a+c) (b+d) * pulse w (a+d) (b+c)

def quad (N : ℕ) (ω : ℂ) (f : ℂ → ℂ → ℂ → ℂ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, f (ω^i) (ω^j) (ω^k)

theorem wave_sum (ho : IsPrimitiveRoot ω N) (hN : 2*h < N) (r : ℂ)
    {a b c d : ℕ} (ha : a ≤ h) (hb : b ≤ h) (hc : c ≤ h) (hd : d ≤ h) :
    quad N ω (fun u v w => wave r u v w a b c d) =
      if a=b ∧ a=c ∧ a=d then (N:ℂ)^3 * (r^4)^a else 0 := by
  simp only [quad,wave,← mul_sum,← sum_mul]
  rw [pulse_sum ho (show a+d<N by omega) (by omega),
    pulse_sum ho (show a+c<N by omega) (by omega),
    pulse_sum ho (show a+b<N by omega) (by omega)]
  by_cases H : a=b ∧ a=c ∧ a=d
  · obtain ⟨rfl,rfl,rfl⟩ := H
    simp only [↓reduceIte,and_self]
    rw [show a+a+a+a=4*a by omega,pow_mul]
    ring
  rw [ite_eq_right H]
  split_ifs <;> first | omega | ring

def digit (s : Row 4) (i : Fin 4) := (bits s i).toNat
def margin (A : Matrix01 h 4) (i : Fin 4) := ∑ j, digit (A j) i

theorem margin_int (A : Matrix01 h 4) (i : Fin 4) : (margin A i:ℤ) = column A i := by
  simp only [margin,column,digit,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  unfold bits bit
  split <;> decide

theorem margin_le (A : Matrix01 h 4) (i : Fin 4) : margin A i ≤ h := by
  calc
    _ ≤ ∑ _j : Fin h, 1 := by
      apply sum_le_sum
      intro j _
      unfold digit bits bit
      split <;> decide
    _ = _ := by simp

def signal (r u v w : ℂ) :=
  ∑ s : Row 4, if weight s ≤ 2 then
    wave r u v w (digit s 0) (digit s 1) (digit s 2) (digit s 3) else 0

def term (r u v w : ℂ) (A : Matrix01 h 4) :=
  if ∀ j, weight (A j) ≤ 2 then
    wave r u v w (margin A 0) (margin A 1) (margin A 2) (margin A 3) else 0

theorem signal_pow (r u v w : ℂ) (h : ℕ) :
    signal r u v w ^ h = ∑ A : Matrix01 h 4, term r u v w A := by
  have eq : signal r u v w ^ h = ∏ _j : Fin h, signal r u v w := by simp
  rw [eq]
  unfold signal
  rw [Fintype.prod_sum (κ:=fun _ : Fin h => Row 4)]
  apply sum_congr rfl
  intro A _
  rw [prod_ite_zero]
  simp only [term,mem_univ,true_implies,wave,pulse,prod_mul_distrib,prod_div_distrib,
    prod_pow_eq_pow_sum,sum_add_distrib,margin]

theorem term_sum (ho : IsPrimitiveRoot ω N) (hN : 2*h < N) (r : ℂ) (A : Matrix01 h 4) :
    quad N ω (fun u v w => term r u v w A) =
      (N:ℂ)^3 * ∑ k ∈ range (h+1),
        (if valid 2 (fun _ => k) A then (1:ℂ) else 0) * (r^4)^k := by
  by_cases H : ∀ j, weight (A j) ≤ 2
  · simp only [term,ite_eq_left H]
    rw [wave_sum ho hN r (margin_le _ _) (margin_le _ _) (margin_le _ _) (margin_le _ _),
      sum_eq_single_of_mem (margin A 0) (mem_range.mpr (Nat.lt_succ_of_le (margin_le _ _)))]
    · have he : valid 2 (fun _ => ↑(margin A 0)) A ↔
          margin A 0 = margin A 1 ∧ margin A 0 = margin A 2 ∧ margin A 0 = margin A 3 := by
        simp [valid,H,← margin_int]
        constructor
        · intro e; exact ⟨(e 1).symm,(e 2).symm,(e 3).symm⟩
        intro e i
        rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> omega
      simp only [he]
      split <;> simp
    intro k _ hne
    have hh : ¬valid 2 (fun _ => (k:ℤ)) A := by
      intro hv
      have := hv.1 0
      rw [← margin_int] at this
      exact hne (Int.natCast_inj.mp this.symm)
    simp [hh]
  simp [quad,term,H,valid]

theorem quadrature (ho : IsPrimitiveRoot ω N) (hN : 2*h < N)
    {r : ℂ} {x : ℝ} (hr : r^4 = -(x:ℂ)) :
    quad N ω (fun u v w => signal r u v w ^ h) = (N:ℂ)^3 * (val h x:ℂ) := by
  have eq : quad N ω (fun u v w => signal r u v w ^ h) =
      ∑ A : Matrix01 h 4, quad N ω (fun u v w => term r u v w A) := by
    simp only [quad,signal_pow]
    rw [sum_comm (s:=univ)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s:=univ)]
    apply sum_congr rfl
    intro j _
    rw [sum_comm (s:=univ)]
  rw [eq]
  simp_rw [term_sum ho hN,← mul_sum,hr]
  congr 1
  rw [sum_comm]
  simp only [← sum_mul]
  have hh : val h x = ∑ k ∈ range (h+1), (a h 4 2 k:ℝ) * (-x)^k := by
    unfold val
    rw [Polynomial.eval_eq_sum_range]
    refine (sum_subset (range_mono (Nat.succ_le_succ (show (P h 4 2).natDegree ≤ h by rw [degree];omega)))
      (f:=fun i => (P h 4 2).coeff i * (-x)^i) ?_).trans ?_
    · intro i _ hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hi;omega),zero_mul]
    simp [params.coeff]
  simp [hh,a,C]

private def pack (a b c d : Bool) : Row 4 :=
  fun i => if i=0 then a else if i=1 then b else if i=2 then c else d

private theorem all_rows (F : Row 4 → ℂ) :
    ∑ s, F s = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, F (pack a b c d) := by
  let E : Row 4 ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun s => (s 0,s 1,s 2,s 3)
      invFun := fun p => pack p.1 p.2.1 p.2.2.1 p.2.2.2
      left_inv := by
        intro s
        ext i
        rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> simp [pack]
      right_inv := by intro p; simp [pack] }
  rw [← E.symm.sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 800000 in
theorem signal_eq (r u v w : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    signal r u v w = 1 +
      r*(u*v*w + u/v/w + v/u/w + w/u/v) +
      r^2*(u^2+v^2+w^2+1/u^2+1/v^2+1/w^2) := by
  rw [signal,all_rows]
  have hp (a b c d) : weight (pack a b c d) = bit a + bit b + bit c + bit d := by
    simp [weight,Fin.sum_univ_succ,bits,pack,add_assoc]
  simp only [Fintype.sum_bool,hp]
  norm_num [digit,bits,bit,pack,wave,pulse,hu,hv,hw,div_eq_mul_inv]
  ring

end
end BalancedArrays.U24
