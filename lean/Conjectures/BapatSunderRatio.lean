import Conjectures.BapatSunderFock
import Mathlib.Algebra.Polynomial.Roots

/-!
# Bapat–Sunder: transfer to matrices at bounded additive loss

The two-variable packets of BapatSunderCircles are lifted to homogeneous
polynomials on three variables. In real mode conjugation and an equatorial
swap exchange the disjoint branches. The final theorem eigen_two_fields
concerns the suprema of largest eigenvalue ratios, at order n+1.
-/

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

abbrev Tri := Poly (Fin 3)
def idx (c a b : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 c + Finsupp.single 1 a + Finsupp.single 2 b

def atom (c a b : ℕ) (z : ℂ) : Tri := monomial (idx c a b) z

theorem atom_mul (c a b d i j : ℕ) (z t : ℂ) :
    atom c a b z * atom d i j t = atom (c+d) (a+i) (b+j) (z*t) := by
  simp only [atom, monomial_mul_monomial, idx, Finsupp.single_add]
  congr 2
  abel

theorem atom_C (z : ℂ) : atom 0 0 0 z = C z := by simp [atom,idx]

theorem atom_X (z w t : ℂ) :
    form ![z,w,t] = atom 1 0 0 z + atom 0 1 0 w + atom 0 0 1 t := by
  simp [form, Fin.sum_univ_succ, atom, idx, X, C_mul_monomial, add_assoc]

theorem idx_inj (c a b d i j : ℕ) (h : idx c a b = idx d i j) :
    c = d ∧ a = i ∧ b = j := by
  refine ⟨?_,?_,?_⟩
  · simpa [idx, Finsupp.single_apply] using DFunLike.congr_fun h (0 : Fin 3)
  · simpa [idx, Finsupp.single_apply] using DFunLike.congr_fun h (1 : Fin 3)
  · simpa [idx, Finsupp.single_apply] using DFunLike.congr_fun h (2 : Fin 3)

theorem fac_idx (c a b : ℕ) :
    fac (idx c a b) = (a.factorial:ℝ) * b.factorial * c.factorial := by
  simp [fac, idx, Fin.prod_univ_succ, Finsupp.single_apply]
  ring

/-- Homogenization with horizontal scale N; a linear relation. -/
inductive Lift (N : ℝ) : ℕ → P → Tri → Prop
  | mono (c a b : ℕ) (z : ℂ) :
    Lift N (c+(a+b)) (term a b z) (atom c a b (z*(N:ℂ)^(a+b)))
  | add {d p q f g} (h : Lift N d p f) (k : Lift N d q g) :
    Lift N d (p+q) (f+g)

namespace Lift
variable {N : ℝ} {d e : ℕ} {p q : P} {f g : Tri}

theorem zero (N : ℝ) (d : ℕ) : Lift N d 0 0 := by
  simpa [term, atom] using Lift.mono (N := N) d 0 0 0

theorem const (N : ℝ) (z : ℂ) : Lift N 0 (C z) (C z) := by
  simpa [term_zero,atom_C] using Lift.mono (N := N) 0 0 0 z

theorem up (N : ℝ) (d : ℕ) : Lift N d 1 (X 0 ^ d) := by
  simpa [term_zero, atom, idx, X_pow_eq_monomial] using Lift.mono (N := N) d 0 0 1

theorem mul (h : Lift N d p f) (k : Lift N e q g) :
    Lift N (d+e) (p*q) (f*g) := by
  induction h with
  | add _ _ h₁ h₂ =>
    rw [add_mul,add_mul]; exact h₁.add h₂
  | mono c a b z =>
    induction k with
    | add _ _ k₁ k₂ => rw [mul_add,mul_add]; exact k₁.add k₂
    | mono t i j w =>
      rw [term_mul, atom_mul, show c+(a+b)+(t+(i+j)) = c+t+(a+i+(b+j)) by omega,
        show z*(N:ℂ)^(a+b)*(w*N^(i+j)) = z*w*(N:ℂ)^(a+i+(b+j)) by
          rw [show a+i+(b+j) = a+b+(i+j) by omega,pow_add]; ring]
      exact .mono ..

theorem scale (z : ℂ) (h : Lift N d p f) : Lift N d (C z * p) (C z * f) := by
  simpa using (const N z).mul h

theorem expand (h : Lift N d p f) {n : ℕ} (hd : d ≤ n) :
    f = ∑ u ∈ box n, atom (d-(u.1+u.2)) u.1 u.2
      (p.coeff (index u.1 u.2) * (N:ℂ)^(u.1+u.2)) := by
  induction h with
  | add h k ih ik =>
    rw [ih hd, ik hd, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    simp [atom, add_mul]
  | mono c a b z =>
    rw [sum_eq_single (a,b)]
    · simp [term,coeff_monomial]
    · rintro ⟨i,j⟩ _ hne
      have hh : index a b ≠ index i j := fun h =>
        hne (Prod.ext (index_inj _ _ _ _ h).1.symm (index_inj _ _ _ _ h).2.symm)
      simp [atom,term,coeff_monomial,hh]
    · simp [box]; omega

theorem index_bound (h : Lift N d p f) (a b : ℕ) (hab : d < a+b) :
    p.coeff (index a b) = 0 := by
  induction h with
  | add h k ih ik => simp [ih hab,ik hab]
  | mono c i j z =>
    have hne : index i j ≠ index a b := by
      intro he; obtain ⟨rfl,rfl⟩ := index_inj _ _ _ _ he; omega
    simp [term,coeff_monomial,hne]

theorem formula (h : Lift N d p f) {n : ℕ} (hd : d ≤ n) :
    sq f = ∑ u ∈ box n, ‖p.coeff (index u.1 u.2) * (N:ℂ)^(u.1+u.2)‖^2 *
      ((u.1.factorial:ℝ)*u.2.factorial*(d-(u.1+u.2)).factorial) := by
  rw [sq, h.expand hd, pair_sum, Complex.re_sum]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  rw [pair_sum', sum_eq_single (a,b)]
  · simp only [atom, pair_mono,coeff_monomial,ite_true,fac_idx]
    rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · rintro ⟨i,j⟩ _ hne
    simp only [atom,pair_mono,coeff_monomial]
    rw [ite_eq_right (by
      intro he
      obtain ⟨_,rfl,rfl⟩ := idx_inj _ _ _ _ _ _ he
      exact hne rfl)]
    simp
  · exact fun hn => False.elim (hn hab)

end Lift

theorem energy_scale (n : ℕ) (p : P) (c : ℂ) :
    energy n (C c * p) = ‖c‖^2 * energy n p := by
  rw [energy, energy,mul_sum]
  apply sum_congr rfl
  intros
  simp only [entry,coeff_C_mul,norm_mul]
  ring

theorem entry_formula (n : ℕ) (p : P) (u : ℕ × ℕ) :
    n.factorial * entry n p u ^ 2 =
      ‖p.coeff (index u.1 u.2) * ((sqrt n:ℝ):ℂ)^(u.1+u.2)‖^2 *
        ((u.1.factorial:ℝ) * u.2.factorial * (n-(u.1+u.2)).factorial) := by
  have hw : weight n u ^ 2 = (n:ℝ)^(u.1+u.2) * u.1.factorial * u.2.factorial *
      (n-(u.1+u.2)).factorial / n.factorial :=
    Real.sq_sqrt (by positivity)
  have he : ‖((sqrt n:ℝ):ℂ)^(u.1+u.2)‖^2 = (n:ℝ)^(u.1+u.2) := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      ← pow_mul,mul_comm _ 2,pow_mul,Real.sq_sqrt (by positivity)]
  rw [entry,mul_pow,hw,norm_mul,mul_pow,he]
  have hs : (0:ℝ) < n.factorial := by positivity
  field_simp

theorem Lift.energy_h {n : ℕ} {p : P} {f : Tri} (h : Lift (sqrt n) n p f) :
    sq f = n.factorial * energy n p := by
  rw [h.formula (le_refl n), energy,mul_sum]
  exact sum_congr rfl fun u _ => (entry_formula n p u).symm

theorem Lift.energy_t {n : ℕ} {p : P} {f : Tri} (h : Lift (sqrt n) (n-1) p f)
    (hn : 0 < n) :
    n.factorial * energy n p ≤ (n:ℝ) * sq f := by
  rw [h.formula (Nat.sub_le n 1), energy,mul_sum,mul_sum]
  apply sum_le_sum
  rintro ⟨a,b⟩ _
  by_cases hh : n-1 < a+b
  · simp [entry,h.index_bound a b hh]
  have hfac : ((n-(a+b)).factorial:ℝ) ≤ n * ((n-1-(a+b)).factorial:ℝ) := by
    rw [show n-(a+b) = (n-1-(a+b))+1 by omega,Nat.factorial_succ,Nat.cast_mul]
    gcongr; omega
  rw [entry_formula,mul_left_comm (n:ℝ),mul_left_comm (n:ℝ)]
  gcongr

end BapatSunder
end

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-- Swap the two equatorial variables and conjugate coefficients.
The extra index bounds each individual degree. -/
inductive Flip : ℕ → Tri → Tri → Prop
 | mono {d : ℕ} (a b c : ℕ) (z : ℂ) (ha : a ≤ d) (hb : b ≤ d) :
    Flip d (atom a b c z) (atom b a c (conj z))
 | add {d f g p q} (h : Flip d f g) (k : Flip d p q) : Flip d (f+p) (g+q)

namespace Flip
variable {d e : ℕ} {f g p q : Tri}

theorem scalar (d : ℕ) (z : ℂ) : Flip d (C z) (C (conj z)) := by
  simpa only [atom_C] using mono 0 0 0 z (Nat.zero_le d) (Nat.zero_le d)

theorem one (d : ℕ) : Flip d 1 1 := by simpa using scalar d 1

theorem zero (d : ℕ) : Flip d 0 0 := by simpa using scalar d 0

theorem mul (h : Flip d f g) (k : Flip e p q) : Flip (d+e) (f*p) (g*q) := by
  induction h with
  | add _ _ h₁ h₂ =>
    rw [add_mul,add_mul]; exact h₁.add h₂
  | mono a b c z ha hb =>
    induction k with
    | add _ _ k₁ k₂ => rw [mul_add,mul_add]; exact k₁.add k₂
    | mono i j l w hi hj =>
      rw [atom_mul, atom_mul, ← map_mul]
      exact .mono _ _ _ _ (by omega) (by omega)

theorem paired (h : Flip d f g) (k : Flip e p q) : pair g q = conj (pair f p) := by
  induction h with
  | add _ _ h₁ h₂ => rw [pair_add,pair_add,h₁,h₂,map_add]
  | mono a b c z ha hb =>
    induction k with
    | add _ _ k₁ k₂ => rw [pair_add',pair_add',k₁,k₂,map_add]
    | mono i j l w hi hj =>
      simp only [atom,pair_mono,coeff_monomial,fac_idx]
      by_cases he : idx i j l = idx a b c
      · obtain ⟨rfl,rfl,rfl⟩ := idx_inj _ _ _ _ _ _ he
        simp only [ite_true,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
        ring
      · have ht : idx j i l ≠ idx b a c := by
          intro h
          obtain ⟨rfl,rfl,rfl⟩ := idx_inj _ _ _ _ _ _ h
          exact he rfl
        simp [he,ht]

theorem powers (m : ℕ) :
    (X 0 ^ m : Tri) = atom m 0 0 1 ∧ (X 1 ^ m : Tri) = atom 0 m 0 1 := by
  simp [atom,idx,X_pow_eq_monomial]

theorem separate (h : Flip d f g) (k : Flip e p q) {m : ℕ} (hm : e < m) :
    pair (X 0 ^ m * f) (X 1 ^ m * q) = 0 := by
  induction h with
  | add _ _ h₁ h₂ => rw [mul_add,pair_add,h₁,h₂,add_zero]
  | mono a b c z ha hb =>
    induction k with
    | add _ _ k₁ k₂ => rw [mul_add,pair_add',k₁,k₂,add_zero]
    | mono i j l w hi hj =>
      rw [(powers m).1,(powers m).2,atom_mul,atom_mul]
      simp only [atom,pair_mono,coeff_monomial]
      rw [ite_eq_right (by intro h; have := (idx_inj _ _ _ _ _ _ h).1; omega)]
      simp

theorem branches {m : ℕ} (hm : d < m) (h : Flip d f f) :
    sq (((X 0 : Tri)^m - X 1^m) * f) = 2 * sq (X 0^m * f) := by
  have hh : Flip m (X 0^m) (X 1^m) := by
    rw [(powers m).1,(powers m).2]
    simpa using mono m 0 0 1 (le_refl m) (Nat.zero_le m)
  have he := (hh.mul h).paired (hh.mul h)
  have hz := separate h h hm
  have hz' : pair (X 1^m * f) (X 0^m * f) = 0 := by rw [pair_swap, hz, map_zero]
  rw [sub_mul, sub_eq_add_neg, ← neg_one_mul (X 1^m * f), ← map_one (C : ℂ →+* Tri),
    ← map_neg]
  simp only [sq,pair_add,pair_add',pair_C,pair_C',he,hz,hz']
  simp only [map_neg,map_one,neg_mul,
    one_mul,neg_zero,add_zero,zero_add,neg_neg,Complex.add_re,Complex.conj_re]
  ring

end Flip

end BapatSunder
end

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

abbrev Vec := Fin 3 → ℂ

def RealRow (w : Vec) : Prop := w 1 = conj (w 0) ∧ conj (w 2) = w 2

structure Cloud where
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  w : I → Vec
  x : I → ℂ

attribute [instance] Cloud.finite Cloud.dec

namespace Cloud
def size (A : Cloud) := Fintype.card A.I
def H (A : Cloud) := total A.w
def T (A : Cloud) := marked A.w A.x 2
def L (A : Cloud) := len A.x

def GoodRows (r : ℝ) (A : Cloud) : Prop :=
  ∀ i, A.w i 0 ≠ 0 ∧ (r = 1 → RealRow (A.w i) ∧ conj (A.x i) = A.x i)

def append (A B : Cloud) : Cloud :=
  { I := A.I ⊕ B.I, w := Sum.elim A.w B.w, x := Sum.elim A.x B.x }

theorem size_add (A B : Cloud) : (A.append B).size = A.size + B.size := by
  exact Fintype.card_sum

theorem H_add (A B : Cloud) : (A.append B).H = A.H * B.H := by
  exact Fintype.prod_sum_type (fun i => form (Sum.elim A.w B.w i))

theorem T_add (A B : Cloud) : (A.append B).T = A.T * B.H + A.H * B.T := by
  change marked (Sum.elim A.w B.w) (Sum.elim A.x B.x) 2 = _
  simp only [T,H,total,marked_alt,Fintype.sum_sum_type,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
    Sum.inr_ne_inl,ite_false,sum_mul,mul_sum]
  congr 1
  · apply sum_congr rfl
    intros
    ring
  · apply sum_congr rfl
    intros
    ring

theorem L_add (A B : Cloud) : (A.append B).L = A.L + B.L := by
  exact Fintype.sum_sum_type (fun i => ‖Sum.elim A.x B.x i‖^2)

theorem good_add {r : ℝ} {A B : Cloud} (h : A.GoodRows r) (k : B.GoodRows r) :
    (A.append B).GoodRows r := by
  rintro (i|i)
  · exact h i
  · exact k i

theorem real_flip {A : Cloud} (h : A.GoodRows 1) :
    Flip A.size A.H A.H ∧ Flip A.size A.T A.T := by
  have hf (i : A.I) : Flip 1 (form (A.w i)) (form (A.w i)) := by
    obtain ⟨h1,h2⟩ := ((h i).2 rfl).1
    have he : A.w i = ![A.w i 0,A.w i 1,A.w i 2] := by
      funext j
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ ?_)) j
      · rfl
      · rfl
      · rfl
      · exact fun j => Fin.elim0 j
    rw [he,atom_X]
    have hn := Flip.add (Flip.add (Flip.mono 1 0 0 (A.w i 0) (le_refl 1) (by decide))
      (Flip.mono 0 1 0 (A.w i 1) (by decide) (le_refl 1)))
      (Flip.mono 0 0 1 (A.w i 2) (by decide) (by decide))
    rw [h1,h2,starRingEnd_self_apply,add_comm (atom 0 1 0 _)] at hn
    rw [h1]
    exact hn
  have hp (s : Finset A.I) :
      Flip s.card (∏ i ∈ s, form (A.w i)) (∏ i ∈ s, form (A.w i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using Flip.one 0
    | @insert i s hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi,add_comm]
      exact (hf i).mul ih
  constructor
  · have hh := hp univ
    rw [card_univ] at hh
    exact hh
  · have hs (s : Finset A.I) : Flip A.size
        (∑ i ∈ s, C (A.x i * A.w i 2) * ∏ j ∈ univ.erase i, form (A.w j))
        (∑ i ∈ s, C (A.x i * A.w i 2) * ∏ j ∈ univ.erase i, form (A.w j)) := by
      induction s using Finset.induction_on with
      | empty => simpa using Flip.zero A.size
      | @insert i s hi ih =>
        rw [sum_insert hi]
        apply Flip.add _ ih
        have h1 := Flip.scalar 1 (A.x i * A.w i 2)
        rw [map_mul (conj : ℂ →+* ℂ), ((h i).2 rfl).2, ((h i).2 rfl).1.2] at h1
        have ht := h1.mul (hp (univ.erase i))
        rw [add_comm,card_erase_add_one (mem_univ i),card_univ] at ht
        exact ht
    exact hs univ

end Cloud

structure Fit (N r : ℝ) (p : Packet) (A : Cloud) (z : ℂ) : Prop where
  good : A.GoodRows r
  nz : z ≠ 0
  len_eq : A.L = p.L
  main : Lift N A.size (C z * p.H) A.H
  tag : Lift N A.size (C ((N:ℂ)*z) * p.T) (X 0 * A.T)

theorem Fit.join {N r : ℝ} {p q : Packet} {A B : Cloud} {z w : ℂ}
    (h : Fit N r p A z) (k : Fit N r q B w) :
    Fit N r (p.join q) (A.append B) (z*w) := by
  refine ⟨Cloud.good_add h.good k.good,mul_ne_zero h.nz k.nz,?_,?_,?_⟩
  · rw [Cloud.L_add,h.len_eq,k.len_eq]; rfl
  · rw [Cloud.size_add, Cloud.H_add]
    convert h.main.mul k.main using 1
    simp only [Packet.join,map_mul]
    ring
  · rw [Cloud.size_add, Cloud.T_add]
    convert (h.tag.mul k.main).add (h.main.mul k.tag) using 1
    · simp only [Packet.join,map_mul]
      ring
    · ring

def emptyCloud : Cloud := { I := Empty, w := Empty.elim, x := Empty.elim }

theorem empty_fit (N r : ℝ) : Fit N r ⟨1,0,0⟩ emptyCloud 1 := by
  refine ⟨fun i => Empty.elim i,one_ne_zero,?_,?_,?_⟩
  · change len (Empty.elim : Empty → ℂ) = 0
    simp [len]
  · change Lift N (Fintype.card Empty) (C 1 * 1) (total (Empty.elim : Empty → Vec))
    simpa [total] using Lift.const N 1
  · change Lift N (Fintype.card Empty) (C ((N:ℂ)*1) * 0)
      (X 0 * marked (Empty.elim : Empty → Vec) Empty.elim 2)
    simpa [marked] using Lift.zero N 0

end BapatSunder
end

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

def Choice (r γ : ℝ) := (r = 1 ∧ γ = 1/2) ∨ (r = 0 ∧ γ = 1)

theorem Choice.mode {r γ : ℝ} (h : Choice r γ) : Mode r γ := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> norm_num

theorem unit_root {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ∈ roots m) :
    conj z * z = 1 := by
  have hn : ‖z‖ = 1 := by
    have hu := congrArg norm ((mem_roots hm).mp hz)
    rw [norm_pow,norm_one] at hu
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp (by rwa [one_pow])
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn,one_pow,Complex.ofReal_one]

theorem cancel_sq {m : ℕ} (hm : 2 < m) : ∑ z ∈ roots m, z^2 = 0 := by
  have hp : 0 < m := by omega
  let u := Complex.exp (2 * Real.pi * Complex.I / m)
  have hu : IsPrimitiveRoot u m := Complex.isPrimitiveRoot_exp m hp.ne'
  have hn : u ≠ 0 := hu.ne_zero hp.ne'
  have h : u^2 * ∑ z ∈ roots m, z^2 = ∑ z ∈ roots m, z^2 := by
    rw [mul_sum]
    apply sum_nbij' (fun z => u*z) (fun z => u⁻¹*z)
    · intro z hz
      rw [mem_roots hp, mul_pow, hu.pow_eq_one, (mem_roots hp).mp hz,one_mul]
    · intro z hz
      rw [mem_roots hp, mul_pow, inv_pow, hu.pow_eq_one, (mem_roots hp).mp hz,inv_one,one_mul]
    · intro z _
      exact inv_mul_cancel_left₀ hn z
    · intro z _
      exact mul_inv_cancel_left₀ hn z
    · intros
      rw [mul_pow]
  exact (mul_eq_zero.mp (show (u^2-1) * (∑ z ∈ roots m, z^2) = 0 by
    rw [sub_mul,one_mul,h,sub_self])).resolve_left
      (sub_ne_zero.mpr (hu.pow_ne_one_of_pos_of_lt (by decide) hm))

def ringVec (N r B : ℝ) (z : ℂ) : Vec :=
  ![conj z, (r:ℂ)*z, ((N*B:ℝ):ℂ)]
def test (r γ B : ℝ) (z : ℂ) := (γ:ℂ)*B*(conj z + r*z)

theorem test_mass {r γ : ℝ} (h : Choice r γ) (B : ℝ) {m : ℕ} (hm : 2 < m) :
    ∑ z ∈ roots m, ‖test r γ B z‖^2 = m * (γ*B^2) := by
  have hp : 0 < m := by omega
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have ht (z : ℂ) (hz : z ∈ roots m) :
      ((‖test r γ B z‖^2:ℝ):ℂ) =
      ((γ*B^2:ℝ):ℂ) + ((r*γ^2*B^2:ℝ):ℂ) * (z^2 + conj (z^2)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have he := unit_root hp hz
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have htwo : conj (2:ℂ) = 2 := by
        rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
      simp [test,htwo]
      linear_combination ((B:ℂ)^2/2) * he
    · simp [test]
      linear_combination ((B:ℂ)^2) * he
  rw [sum_congr rfl ht, sum_add_distrib, sum_const, roots_card hp, nsmul_eq_mul,
    ← mul_sum,sum_add_distrib, ← map_sum,cancel_sq hm]
  simp

theorem pointLift {N : ℝ} (hN : 0 < N) (r B : ℝ) {z : ℂ} (hz : conj z * z = 1) :
    Lift N 1 (C (conj z) * factor (r/N) B z) (form (ringVec N r B z)) := by
  have hn : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have h := ((Lift.mono (N := N) 1 0 0 (conj z)).add
    (Lift.mono (N := N) 0 1 0 ((r:ℂ)*z/N))).add (Lift.mono (N := N) 0 0 1 (B:ℂ))
  rw [ringVec, atom_X]
  convert h using 1
  · have hc (a b : ℕ) (u v : ℂ) : C u * term a b v = term a b (u*v) := by
      simp [term,C_mul_monomial]
    rw [factor,mul_add,mul_add,mul_one,← mul_assoc,← map_mul,hz,map_one,one_mul,
      ← mul_assoc, ← map_mul, pow_two, ← mul_assoc,hz,one_mul,hc,term_zero,Complex.ofReal_div]
    rw [show z*((r:ℂ)/N) = r*z/N by ring]
    abel
  · simp only [zero_add,add_zero,pow_zero,pow_one,mul_one,div_mul_cancel₀ _ hn,
      Complex.ofReal_mul,mul_comm (B:ℂ)]

theorem tagLift {N : ℝ} (r γ B : ℝ) (z : ℂ) (hz : conj z * z = 1) :
    Lift N 1 (C ((N:ℂ)*conj z) * mark (γ*B^2) r z)
      (X 0 * C (test r γ B z * ringVec N r B z 2)) := by
  let t := test r γ B z * ringVec N r B z 2
  have hh : C ((N:ℂ)*conj z) * mark (γ*B^2) r z = (C t : P) := by
    unfold mark
    rw [← map_mul, ← map_add, ← map_mul]
    congr 1
    simp [t,test,ringVec]
    linear_combination ((N:ℂ)*r*γ*B^2*z) * hz
  rw [hh, mul_comm (X 0)]
  simpa only [mul_one,pow_one] using (Lift.up N 1).scale t

theorem lifts_prod {I : Type} (s : Finset I) (N : ℝ) (u : I → P) (w : I → Tri)
    (h : ∀ i ∈ s, Lift N 1 (u i) (w i)) :
    Lift N s.card (∏ i ∈ s, u i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lift.const N 1
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha,add_comm]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem lifts_sum {I : Type} (s : Finset I) (N : ℝ) (d : ℕ) (u : I → P) (w : I → Tri)
    (h : ∀ i ∈ s, Lift N d (u i) (w i)) :
    Lift N d (∑ i ∈ s, u i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lift.zero N d
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

def cloudOn (s : Finset ℂ) (w : ℂ → Vec) (x : ℂ → ℂ) : Cloud :=
  { I := ↥s, w := fun i => w i, x := fun i => x i }

theorem on_formulas (s : Finset ℂ) (w : ℂ → Vec) (x : ℂ → ℂ) :
    let A := cloudOn s w x
    A.size = s.card ∧ A.L = ∑ z ∈ s, ‖x z‖^2 ∧
    A.H = ∏ z ∈ s, form (w z) ∧
    A.T = ∑ z ∈ s, C (x z * w z 2) * ∏ i ∈ s.erase z, form (w i) := by
  refine ⟨Fintype.card_coe _,?_,?_,?_⟩
  · exact sum_attach _ (fun z => ‖x z‖^2)
  · exact prod_attach _ (fun z => form (w z))
  · change marked (fun z : s => w z) (fun z : s => x z) 2 = _
    rw [marked_alt,← sum_attach s]
    apply sum_congr rfl
    intro z _
    congr 1
    trans ∏ i ∈ s, (if i = z.val then 1 else form (w i))
    · rw [← prod_attach s]
      apply prod_congr rfl
      intro i _
      by_cases hi : i = z
      · rw [if_pos hi,if_pos (congrArg Subtype.val hi)]
      · rw [if_neg hi,if_neg (fun h => hi (Subtype.ext h))]
    · rw [← mul_prod_erase s (fun i => if i = z.val then 1 else form (w i)) z.property]
      simp only [ite_true, one_mul]
      exact prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1

theorem circle_fit {N r γ : ℝ} (h : Choice r γ) (hN : 0 < N) (j : ℝ)
    {m : ℕ} (hm : 2 < m) :
    ∃ (A : Cloud) (z : ℂ), A.size = m ∧ Fit N r (circle m N j r γ) A z := by
  have hp : 0 < m := by omega
  let B := invRadius N j
  let w := ringVec N r B
  let x := test r γ B
  let s := roots m
  let A := cloudOn s w x
  let b := ∏ z ∈ s, conj z
  have hs : s.card = m := roots_card hp
  obtain ⟨hsize,hl,hh,ht⟩ := on_formulas s w x
  have hz (z : ℂ) (h : z ∈ s) : conj z ≠ 0 :=
    left_ne_zero_of_mul ((unit_root hp h).trans_ne one_ne_zero)
  have hv (t : Finset ℂ) := lifts_prod t (N := N) (u := fun i => C (conj i) * factor (r/N) B i)
    (w := fun i => form (w i))
  refine ⟨A,b,hsize.trans hs,?_,prod_ne_zero_iff.mpr hz,?_,?_,?_⟩
  · intro i
    change conj i.val ≠ 0 ∧ (r = 1 → RealRow (w i.val) ∧ conj (x i.val) = x i.val)
    refine ⟨hz _ i.property,?_⟩
    intro hr
    subst r
    simp [RealRow,w,ringVec,x,test,add_comm]
  · exact hl.trans (test_mass h B hm)
  · rw [hh,hsize]
    have he := hv s fun z hz => pointLift hN r B (unit_root hp hz)
    rw [prod_mul_distrib,← map_prod] at he
    simpa only [circle,blockH,one_mul] using he
  · rw [ht,hsize,mul_sum]
    simp only [circle,blockT,one_mul,mul_sum]
    apply lifts_sum
    intro z hz
    have he := (tagLift (N := N) r γ B z (unit_root hp hz)).mul
      (hv (s.erase z) fun i hi => pointLift hN r B (unit_root hp (mem_of_mem_erase hi)))
    rw [add_comm,card_erase_add_one hz,prod_mul_distrib,← map_prod] at he
    unfold b
    rw [← mul_prod_erase s (fun i => conj i) hz]
    convert he using 1
    · simp only [map_mul]
      ring
    · ring

theorem tower_fit {N r γ : ℝ} (h : Choice r γ) (hN : 0 < N) (i : ℕ) :
    ∃ (A : Cloud) (z : ℂ), A.size ≤ i^2 ∧ Fit N r (tower N r γ i) A z := by
  induction i with
  | zero => exact ⟨emptyCloud,1,by change Fintype.card Empty ≤ _; simp,empty_fit N r⟩
  | succ i ih =>
    rw [tower]
    split
    · exact ⟨emptyCloud,1,by change Fintype.card Empty ≤ _; simp,empty_fit N r⟩
    · obtain ⟨A,z,ha,fa⟩ := ih
      obtain ⟨B,w,hb,fb⟩ := circle_fit h hN (i+1) (show 2 < 2*i+1 by omega)
      exact ⟨A.append B,z*w,by rw [Cloud.size_add,hb]; nlinarith,fa.join fb⟩

end BapatSunder
end

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

theorem equator_product (m : ℕ) (hm : 0 < m) :
    ∏ z ∈ roots m, (X 0 - C z * X 1 : Tri) = X 0 ^ m - X 1 ^ m := by
  classical
  let v : Tri := X 1
  let f : Polynomial Tri := Polynomial.X ^ m - Polynomial.C (v^m)
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
  have hv : v ≠ 0 := X_ne_zero _
  let a (z : ℂ) := C z * v
  have ha : Function.Injective a := by
    intro z t ht
    have := mul_right_cancel₀ hv ht
    simpa using congrArg constantCoeff this
  have hsub : ((roots m).image a).val ≤ f.roots := by
    apply Multiset.le_iff_count.mpr
    intro b
    by_cases h : b ∈ (roots m).image a
    · have h1 : Multiset.count b ((roots m).image a).val = 1 :=
        Multiset.count_eq_one_of_mem ((roots m).image a).nodup h
      rw [h1]
      apply Multiset.count_pos.mpr
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      rw [Polynomial.mem_roots hf.ne_zero]
      simp [Polynomial.IsRoot,f,a,mul_pow,← map_pow,(mem_roots hm).mp hz]
    · rw [Multiset.count_eq_zero_of_notMem h]
      omega
  have hd : f.natDegree = m := Polynomial.natDegree_X_pow_sub_C ..
  have he : ((roots m).image a).val = f.roots := by
    apply Multiset.eq_of_le_of_card_le hsub
    rw [← Finset.card_def,card_image_of_injective _ ha,roots_card hm,← hd]
    exact Polynomial.card_roots' _
  have hn : f.roots.card = f.natDegree := by rw [← he, ← Finset.card_def,
    card_image_of_injective _ ha,roots_card hm,hd]
  have hh := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hn
  rw [← he] at hh
  have ht := congrArg (Polynomial.eval (X 0 : Tri)) hh
  change Polynomial.eval (X 0 : Tri)
    (∏ t ∈ (roots m).image a, (Polynomial.X - Polynomial.C t)) = _ at ht
  rw [prod_image ha.injOn, Polynomial.eval_prod] at ht
  simpa [f,a,v] using ht

def coeffEq (z : ℂ) := if z = 1 then Complex.I else 1 - conj z

theorem eq_point (z : ℂ) (hz : conj z*z = 1) :
    coeffEq z ≠ 0 ∧ conj (coeffEq z) = -(coeffEq z*z) := by
  by_cases h : z = 1
  · subst z; simp [coeffEq]
  rw [coeffEq,ite_eq_right h]
  refine ⟨sub_ne_zero.mpr ?_,?_⟩
  · intro hh
    have := congrArg (conj : ℂ → ℂ) hh
    simp [h,Ne.symm h] at this
  · rw [map_sub,map_one,starRingEnd_self_apply,sub_mul,hz,one_mul]
    ring

def equator (m : ℕ) (r : ℝ) :=
  cloudOn (roots m)
    (fun z => ![coeffEq z, (r:ℂ)*conj (coeffEq z),0]) (fun _ => 0)

def poles (m : ℕ) (r : ℝ) : Tri := X 0 ^ m - C (r:ℂ) * X 1 ^ m

theorem eq_cloud {r γ : ℝ} (h : Choice r γ) {m : ℕ} (hm : 0 < m) :
    ∃ (E : Cloud) (b : ℂ), E.GoodRows r ∧ E.size = m ∧ b ≠ 0 ∧
    E.H = C b * poles m r ∧ E.T = 0 ∧ E.L = 0 := by
  let w (z : ℂ) : Vec := ![coeffEq z,(r:ℂ)*conj (coeffEq z),0]
  have hc (z : ℂ) (hz : z ∈ roots m) := eq_point z (unit_root hm hz)
  obtain ⟨hs,hl,hh,ht⟩ := on_formulas (roots m) w (fun _ => 0)
  refine ⟨cloudOn (roots m) w (fun _ => 0),∏ z ∈ roots m, coeffEq z,?_,
    hs.trans (roots_card hm),prod_ne_zero_iff.mpr (fun z hz => (hc z hz).1),?_,?_,?_⟩
  · intro i
    change ↥(roots m) at i
    refine ⟨(hc i.val i.property).1,?_⟩
    intro hr
    simp [cloudOn,RealRow,w,hr]
  · have he (z : ℂ) (hz : z ∈ roots m) :
        form (w z) = C (coeffEq z) * (X 0 - C (r:ℂ) * (C z * X 1)) := by
      simp [form,w,Fin.sum_univ_succ,(hc z hz).2]
      ring
    rw [hh,prod_congr rfl he,prod_mul_distrib,← map_prod,poles]
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
    · simp [equator_product m hm]
    · simp [prod_const,roots_card hm]
  · simp [ht]
  · simp [hl]

theorem pole_sq {r γ : ℝ} (h : Choice r γ) {A : Cloud} (hg : A.GoodRows r)
    {m : ℕ} (hm : A.size < m) :
    sq (poles m r * A.H) = (1+r)*sq (X 0^m * A.H) ∧
    sq (poles m r * A.T) = (1+r)*sq (X 0^m * A.T) := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · obtain ⟨hh,ht⟩ := Cloud.real_flip hg
    norm_num [poles, Flip.branches hm hh, Flip.branches hm ht]
  · simp [poles]

end BapatSunder
end

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

theorem real_gram {w v : Vec} (a : RealRow w) (b : RealRow v) :
    conj (gram w v) = gram w v := by
  simp [gram,Fin.sum_univ_succ,a.1,b.1,a.2,b.2]
  ring

theorem chart_witness {r γ : ℝ} (h : Choice r γ) {n : ℕ} (hn : 160000^2 ≤ n+1) :
    ∃ b ∈ ratios r n, γ * log (n+1) - remainder ≤ b := by
  let N := sqrt ↑(n+1)
  let p := frame (n+1) r γ
  have hn' : 0 < n+1 := Nat.succ_pos _
  have hnN : 0 < N := by unfold N; positivity
  obtain ⟨A,z,ha,fa⟩ := tower_fit h hnN (cutoff (n+1))
  change Fit N r p A z at fa
  obtain ⟨_,_,hc⟩ := cutoff_bounds hn
  let m := n+1 - A.size
  have hm : A.size < m := by unfold m; omega
  have hm' : 0 < m := by omega
  have hs : m + A.size = n+1 := by unfold m; omega
  obtain ⟨E,b,hg,he,hb,hH,hT,hL⟩ := eq_cloud h hm'
  let W := E.append A
  have hw : W.GoodRows r := Cloud.good_add hg fa.good
  have hw' : Fintype.card W.I = n+1 := by
    change W.size = _
    rw [show W = E.append A from rfl,Cloud.size_add,he,hs]
  have hwpos (i : W.I) : 0 < len (W.w i) := by
    exact (pow_pos (norm_pos_iff.mpr (hw i).1) 2).trans_le
      (single_le_sum (f := fun j => ‖W.w i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ _))
  have hr : r = 1 → (∀ i j, conj (mat W.w i j) = mat W.w i j) ∧ ∀ i, conj (W.x i) = W.x i := by
    intro hr
    exact ⟨fun i j => real_gram ((hw i).2 hr).1 ((hw j).2 hr).1,
      fun i => ((hw i).2 hr).2⟩
  have hlen : len W.x = p.L := by
    change (E.append A).L = _
    rw [Cloud.L_add,hL,zero_add,fa.len_eq]
  obtain ⟨_,hpos,hconst,_⟩ := chart_control hn h.mode
  have hpos' : 0 < len W.x := hlen.symm ▸ hpos
  refine ⟨_, normalize (Fintype.equivFinOfCardEq hw').symm W.w W.x hwpos hpos' r hr,?_⟩
  let c := ‖b‖^2 * (1+r) * (n+1).factorial * ‖z‖^2
  have hr0 := h.mode.v0
  have hz := fa.nz
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨poleH,poleT⟩ := pole_sq h fa.good hm
  have main : sq (total W.w) = c * energy (n+1) p.H := by
    have hh := (Lift.up N m).mul fa.main
    rw [hs,one_mul] at hh
    have hd := Lift.energy_h hh
    rw [energy_scale] at hd
    change sq ((E.append A).H) = _
    rw [Cloud.H_add,hH,mul_assoc,sq_C,poleH,hd]
    unfold c
    ring
  have tag : c * energy (n+1) p.T ≤ score W.w W.x := by
    have ht := (Lift.up N (m-1)).mul fa.tag
    rw [show m-1 + A.size = (n+1)-1 by omega,one_mul,← mul_assoc,← pow_succ,
      Nat.sub_add_cancel hm'] at ht
    have hd := Lift.energy_t ht hn'
    rw [energy_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnN.le,
      mul_pow,show N^2 = (↑(n+1):ℝ) from Real.sq_sqrt (by positivity)] at hd
    have ha' : ((n+1).factorial:ℝ) * ‖z‖^2 * energy (n+1) p.T ≤ sq (X 0^m * A.T) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(n+1) by positivity)
      linarith only [hd]
    apply le_trans _ (single_le_sum (f := fun j => sq (marked W.w W.x j))
      (fun _ _ => sq_nn _) (mem_univ 2))
    change _ ≤ sq ((E.append A).T)
    rw [Cloud.T_add,hT,zero_mul,zero_add,hH,mul_assoc (C b),sq_C,poleT]
    unfold c
    nlinarith only [mul_le_mul_of_nonneg_left ha'
      (show 0 ≤ ‖b‖^2 * (1+r) by positivity)]
  have hepos : 0 < energy (n+1) p.H := lt_of_lt_of_le zero_lt_one (energy_ge_one _ hconst)
  rw [main,hlen,mul_left_comm p.L]
  refine le_trans ?_ (div_le_div_of_nonneg_right tag (mul_pos cp (mul_pos hpos hepos)).le)
  rw [mul_div_mul_left _ _ cp.ne']
  simpa only [Nat.cast_add,Nat.cast_one] using chart_bound hn h.mode

/-- Supremum over correlation matrices and nonzero Rayleigh vectors.
The order parameter is the predecessor of the order. -/
def ratioSup (r : ℝ) (n : ℕ) := sSup (ratios r n)

theorem bounded_remainder {r γ : ℝ} (h : Choice r γ) {n : ℕ} (hn : 160000^2 ≤ n+1) :
    γ * log (n+1) - remainder ≤ ratioSup r n ∧ ratioSup r n ≤ γ * log (n+1) + 5*γ := by
  obtain ⟨b,hb,hl⟩ := chart_witness h hn
  exact ⟨hl.trans (le_csSup ⟨_,fun _ ha => ratio_upper h ha⟩ hb),
    csSup_le ⟨b,hb⟩ (fun _ ha => ratio_upper h ha)⟩

theorem two_fields {n : ℕ} (hn : 160000^2 ≤ n+1) :
    (1/2)*log (n+1) - remainder ≤ ratioSup 1 n ∧
    ratioSup 1 n ≤ (1/2)*log (n+1) + 5/2 ∧
    log (n+1) - remainder ≤ ratioSup 0 n ∧
    ratioSup 0 n ≤ log (n+1) + 5 := by
  have hr := bounded_remainder (r := 1) (γ := 1/2) (Or.inl ⟨rfl,rfl⟩) hn
  have hc := bounded_remainder (r := 0) (γ := 1) (Or.inr ⟨rfl,rfl⟩) hn
  rw [one_mul,mul_one] at hc
  rw [show (5:ℝ)*(1/2) = 5/2 by ring] at hr
  exact ⟨hr.1,hr.2,hc⟩

end BapatSunder
end

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {n : ℕ}

theorem real_factor {d : ℕ} (v : Fin n → Fin d → ℂ)
    (h : ∀ i j, conj (mat v i j) = mat v i j) :
    ∃ (e : ℕ) (u : Fin n → Fin e → ℝ),
      mat v = mat (fun i j => (u i j : ℂ)) := by
  let f := (Fintype.equivFin (Fin d ⊕ Fin d)).symm
  let w (i : Fin n) : Fin d ⊕ Fin d → ℝ := Sum.elim (fun p => (v i p).re) (fun p => (v i p).im)
  refine ⟨_,fun i j => w i (f j),?_⟩
  funext i j
  have he : mat v i j = ((mat v i j).re:ℂ) := by
    have hh := congrArg Complex.im (h i j)
    rw [Complex.conj_im] at hh
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]; linarith
  rw [he]
  trans ∑ p, conj ((w i p:ℝ):ℂ) * (w j p:ℂ)
  · simp only [Fintype.sum_sum_type,w,Sum.elim_inl,Sum.elim_inr,mat,gram,
      Complex.re_sum,Complex.ofReal_sum,← sum_add_distrib,Complex.conj_ofReal]
    apply sum_congr rfl
    intro p _
    simp [Complex.mul_re]
  · symm
    exact Fintype.sum_equiv f _ _ (fun j => rfl)

/-- Correlation matrices as in EP. In the real case the Gram vectors
themselves (not merely the entries) can be taken over the reals. -/
def Correlation (r : ℝ) (A : Fin n → Fin n → ℂ) : Prop :=
  (∀ i, A i i = 1) ∧ (∃ (d : ℕ) (v : Fin n → Fin d → ℂ), A = mat v) ∧
  (r = 1 → ∃ (e : ℕ) (u : Fin n → Fin e → ℝ), A = mat (fun i j => (u i j : ℂ)))

theorem correlation_iff {r : ℝ} {A : Fin n → Fin n → ℂ} :
    Correlation r A ↔ ∃ (d : ℕ) (v : Fin n → Fin d → ℂ),
      A = mat v ∧ (∀ i, mat v i i = 1) ∧ (r = 1 → ∀ i j, conj (mat v i j) = mat v i j) := by
  constructor
  · rintro ⟨hd,⟨d,v,rfl⟩,hr⟩
    refine ⟨d,v,rfl,hd,?_⟩
    intro h i j
    obtain ⟨e,u,he⟩ := hr h
    rw [he]
    simp [mat,gram]
  · rintro ⟨d,v,rfl,hd,hr⟩
    exact ⟨hd,⟨d,v,rfl⟩,fun h => real_factor v (hr h)⟩

theorem correlation_perm {r : ℝ} {A : Fin n → Fin n → ℂ} (ha : Correlation r A) :
    perm A = ((perm A).re : ℂ) ∧ 0 < (perm A).re := by
  obtain ⟨d,v,rfl,hd,_⟩ := correlation_iff.mp ha
  rw [gram_perm_real,Complex.ofReal_re]
  refine ⟨rfl,total_pos ?_⟩
  intro i
  have he := hd i
  rw [mat,gram_self] at he
  have : len (v i) = 1 := by exact_mod_cast he
  rw [this]; norm_num

def eigenRatios (r : ℝ) (n : ℕ) : Set ℝ :=
  {b | ∃ (A : Fin (n+1) → Fin (n+1) → ℂ) (l : ℝ),
    Correlation r A ∧ Largest (bs A) l ∧ b = l / (perm A).re}

/-- The extremal eigenvalue ratio at order n+1 (r=1 real, r=0 complex). -/
def bapatSunder (r : ℝ) (n : ℕ) : ℝ := sSup (eigenRatios r n)

theorem eigen_in_ratios {r b : ℝ} (hb : b ∈ eigenRatios r n) : b ∈ ratios r n := by
  obtain ⟨A,l,ha,hl,rfl⟩ := hb
  obtain ⟨d,v,rfl,hd,hr⟩ := correlation_iff.mp ha
  obtain ⟨x,hx,he,hre⟩ : ∃ x, x ≠ 0 ∧ (∀ i, row (bs (mat v)) x i = l * x i) ∧
      (r = 1 → ∀ i, conj (x i) = x i) := by
    by_cases h : r = 1
    · obtain ⟨x,hx,he,hr'⟩ := real_eigen (F := bs (mat v)) (by
        intro i j
        simp only [bs,perm,map_mul,map_sum,map_prod,hr h]) hl.1
      exact ⟨x,hx,he,fun _ => hr'⟩
    · obtain ⟨x,hx,he⟩ := hl.1
      exact ⟨x,hx,he,by simp [h]⟩
  have hp := len_pos hx
  refine ⟨d,v,x,hd,fun h => ⟨hr h,hre h⟩,hp,?_⟩
  rw [quad_cross,eigen_cross he,← Complex.ofReal_mul,Complex.ofReal_re,
    mul_comm l,mul_div_mul_left _ _ hp.ne']

theorem ratio_le_eigen {r b : ℝ} (hb : b ∈ ratios r n) :
    ∃ c ∈ eigenRatios r n, b ≤ c := by
  obtain ⟨d,v,x,hd,hr,hx,rfl⟩ := hb
  have ha : Correlation r (mat v) :=
    correlation_iff.mpr ⟨d,v,rfl,hd,fun h => (hr h).1⟩
  obtain ⟨l,hl,hb⟩ := has_largest (bs_hermitian v)
  refine ⟨_,⟨_,l,ha,hl,rfl⟩,?_⟩
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hx).mpr (hb x)) (correlation_perm ha).2.le

theorem eigen_bounds {r γ : ℝ} (h : Choice r γ) (hn : 160000^2 ≤ n+1) :
    γ*log (n+1) - remainder ≤ bapatSunder r n ∧ bapatSunder r n ≤ γ*log (n+1) + 5*γ := by
  obtain ⟨b,hb,hl⟩ := chart_witness h hn
  obtain ⟨c,hc,hbc⟩ := ratio_le_eigen hb
  have hu : ∀ t ∈ eigenRatios r n, t ≤ γ*log (n+1) + 5*γ :=
    fun _ ht => ratio_upper h (eigen_in_ratios ht)
  exact ⟨(hl.trans hbc).trans (le_csSup ⟨_,hu⟩ hc),csSup_le ⟨c,hc⟩ hu⟩

theorem eigen_two_fields (hn : 160000^2 ≤ n+1) :
    (1/2)*log (n+1) - remainder ≤ bapatSunder 1 n ∧
    bapatSunder 1 n ≤ (1/2)*log (n+1) + 5/2 ∧
    log (n+1) - remainder ≤ bapatSunder 0 n ∧
    bapatSunder 0 n ≤ log (n+1) + 5 := by
  have hr := eigen_bounds (r := 1) (γ := 1/2) (Or.inl ⟨rfl,rfl⟩) hn
  have hc := eigen_bounds (r := 0) (γ := 1) (Or.inr ⟨rfl,rfl⟩) hn
  rw [one_mul,mul_one] at hc
  rw [show (5:ℝ)*(1/2) = 5/2 by ring] at hr
  exact ⟨hr.1,hr.2,hc⟩

end BapatSunder
end
