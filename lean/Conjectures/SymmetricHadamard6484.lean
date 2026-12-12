import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A symmetric Hadamard matrix of order 6484

The case q = 1621 of Problem 3 of Đoković et al., arXiv:2612.12658v1.
The theorem `symmetric_hadamard_6484` at the end uses integer entries,
with symmetry and the row dot products stated pointwise.

Four functions on a group of order 405 give a Goethals–Seidel array.
An extra symmetry lets us feed it into Kumar's construction (Theorem 18
of the survey). We prove the lift for this field and an arbitrary
quadratic nonresidue; there is no need to specify which one.
-/

namespace Symmetric6484
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-! ## Certificate and reduction of the autocorrelation check -/

abbrev E := ZMod 3
abbrev D := ZMod 5
abbrev G := E × E × E × E × D

def mu : G → G
  | (a,b,c,d,e) => (-b, a, -d, c, e+e)

-- This additive bijection permutes the four functions up to reversal.
def step : G → G
  | (a,b,c,d,e) => (-a-d, -b+c, -a-b-c-d, a-b+c-d, e+e)

lemma mu_add (x y : G) : mu (x+y) = mu x + mu y := by
  obtain ⟨a,b,c,d,e⟩ := x
  obtain ⟨u,v,w,t,s⟩ := y
  simp [mu, add_comm, add_left_comm]

lemma mu_neg (x : G) : mu (-x) = -mu x := by
  obtain ⟨a,b,c,d,e⟩ := x
  simp [mu]

lemma mu_sq (x : G) : mu (mu x) = -x := by
  obtain ⟨a,b,c,d,e⟩ := x
  have ht : ∀ z : Fin 5, z+z+(z+z) = -z := by decide
  simp [mu, show e+e+(e+e) = -e from ht e]

lemma step_add (x y : G) : step (x+y) = step x + step y := by
  obtain ⟨a,b,c,d,e⟩ := x
  obtain ⟨u,v,w,t,s⟩ := y
  simp [step, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

def sgn (m : ℕ) (n : ℕ) : ℤ := if m.testBit n then 1 else -1

def layer (i j k : ℕ) : G → ℤ
  | (a,b,c,d,e) => sgn (if e.val = 0 then i else if e.val = 1 ∨ e.val = 4 then j else k)
      (a.val + 3*b.val + 9*c.val + 27*d.val)

-- Each mask gives the layer on (Z/3)^4 at fifth coordinate 0, ±1, ±2 respectively.
def A := layer 1438659153089431056627570 2320047725885350093048213 551654328496667448216830
def B := layer 2022376413073993661434321 1590276960696431757987814 754294412639627167888938
def C (x : G) := B (mu x)
def L (x : G) := A (mu x)

-- This symmetry reduces the 405 shifts to 5 choices of first four coordinates
-- times 5 choices of last coordinate. We certify coverage and the action on
-- functions pointwise, then use additivity to transport whole sums.
def test (x : G) : Prop :=
  A (step x) = L x ∧ B (step x) = C x ∧
  C (step x) = B (-x) ∧ L (step x) = A (-x)

def covered : G → Bool
  | (a,b,c,d,_) => decide (a.val + 3*b.val + 9*c.val + 27*d.val ∈ ([0,1,9,50,75] : List ℕ))

def hits : ℕ → G → Bool
  | 0, x => covered x
  | n+1, x => covered x || hits n (step x)

lemma phase : ∀ x : G, test x ∧ hits 19 x = true ∧ (step x = 0 → x = 0) := by
  unfold test
  decide +kernel

def paf (f : G → ℤ) (d : G) := ∑ x, f x * f (x + d)
def score (d : G) := paf A d + paf B d + paf C d + paf L d

def three (f : E → ℤ) := f 0 + f 1 + f 2
def five (f : D → ℤ) := f 0 + f 1 + f 2 + f 3 + f 4
lemma st (f : E → ℤ) : ∑ i, f i = three f := by
  have aux (g : Fin 3 → ℤ) : ∑ i, g i = g 0 + g 1 + g 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    exact (add_assoc _ _ _).symm
  exact aux f

lemma sf (f : D → ℤ) : ∑ i, f i = five f := by
  have aux (g : Fin 5 → ℤ) : ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [add_assoc]
    rfl
  exact aux f

def check (d : G) :=
  three fun a => three fun b => three fun c => three fun r => five fun s =>
    let x := (a,b,c,r,s)
    A x * A (x+d) + B x * B (x+d) + C x * C (x+d) + L x * L (x+d)

lemma score_eq (d : G) : score d = check d := by
  unfold score paf
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  simp only [Fintype.sum_prod_type, st, sf, check]

-- Only the 25 representative shifts need a dot product computed in the kernel.
def checked (d : G) := check d = if d = 0 then 1620 else 0

lemma check_1 : ∀ s : D, checked (1,0,0,0,s) := by unfold checked; decide +kernel
lemma check_2 : ∀ s : D, checked (0,0,1,0,s) := by unfold checked; decide +kernel
lemma check_3 : ∀ s : D, checked (2,1,2,1,s) := by unfold checked; decide +kernel
lemma check_4 : ∀ s : D, checked (0,1,2,2,s) := by unfold checked; decide +kernel
lemma check_5 : ∀ s : D, checked (0,0,0,0,s) := by unfold checked; decide +kernel

def sign (x : ℤ) := x = 1 ∨ x = -1
lemma negsign {x} (h : sign x) : sign (-x) := by
  rcases h with h | h <;> simp [sign, h]
lemma mulsign {x y} (h : sign x) (g : sign y) : sign (x*y) := by
  rcases h with h | h <;> simp [h, g, negsign g]

def rev (f : G → ℤ) (x : G) := f (-x)

def shift (x : G) : G ≃ G := Equiv.addRight x

def refl (x : G) : G ≃ G where
  toFun z := x - z
  invFun z := x - z
  left_inv z := sub_sub_cancel x z
  right_inv z := sub_sub_cancel x z

lemma paf_rev (f : G → ℤ) (d : G) : paf (rev f) d = paf f d := by
  apply Fintype.sum_equiv (refl (-d))
  intro z
  change f (-z) * f (-(z+d)) = f (-d-z) * f (-d-z+d)
  rw [mul_comm, show -(z+d) = -d-z by abel, show -d-z+d = -z by abel]

lemma paf_neg (f : G → ℤ) (d : G) : paf (fun z => -f z) d = paf f d := by
  simp [paf]

lemma paf_shift (f : G → ℤ) (x y : G) :
    (∑ z, f (z+x) * f (z+y)) = paf f (y-x) := by
  apply Fintype.sum_equiv (shift x)
  intro z
  change _ = f (z+x) * f (z+x+(y-x))
  rw [show z+x+(y-x) = z+y by abel]

lemma paf_sub (f : G → ℤ) (x y : G) :
    (∑ z, f (z-x) * f (z-y)) = paf f (y-x) := by
  apply Fintype.sum_equiv (shift (-y))
  intro z
  change _ = f (z + -y) * f (z + -y + (y-x))
  rw [mul_comm, show z + -y = z-y by abel, show z-y+(y-x) = z-x by abel]

lemma cr (f g : G → ℤ) (x y : G) :
    (∑ z, f (z-x) * g (z+y)) = ∑ z, g (z+x) * f (z-y) := by
  apply Fintype.sum_equiv (shift (y-x))
  intro z
  change _ = g (z+(y-x)+x) * f (z+(y-x)-y)
  rw [mul_comm, show z+(y-x)+x = z+y by abel, show z+(y-x)-y = z-x by abel]

lemma rr (f g : G → ℤ) (x y : G) :
    (∑ z, rev f (z+x) * g (z+y)) = ∑ z, rev g (z+x) * f (z+y) := by
  apply Fintype.sum_equiv (refl (-x-y))
  intro z
  change f (-(z+x)) * g (z+y) = g (-(-x-y-z+x)) * f (-x-y-z+y)
  rw [mul_comm, show -(-x-y-z+x) = z+y by abel, show -x-y-z+y = -(z+x) by abel]

lemma rr' (f g : G → ℤ) (x y : G) :
    (∑ z, rev f (z+x) * rev g (z+y)) = ∑ z, g (z+x) * f (z+y) := by
  apply Fintype.sum_equiv (refl (-x-y))
  intro z
  change f (-(z+x)) * g (-(z+y)) = g (-x-y-z+x) * f (-x-y-z+y)
  rw [mul_comm, show -x-y-z+x = -(z+y) by abel, show -x-y-z+y = -(z+x) by abel]

lemma rr'' (f g : G → ℤ) (x y : G) :
    (∑ z, f (z+x) * rev g (z+y)) = ∑ z, g (z+x) * rev f (z+y) := by
  simpa only [mul_comm (rev _ _) _] using rr g f y x

/-! ## The Goethals–Seidel array and its two involutions -/

abbrev J := Fin 4 × G

def gs (a b c d : G → ℤ) (p q : J) : ℤ :=
  let x := p.2
  let z := q.2
  ![![a (z-x), rev b (z+x), rev c (z+x), rev d (z+x)],
    ![-rev b (z+x), a (z-x), -d (z+x), c (z+x)],
    ![-rev c (z+x), d (z+x), a (z-x), -b (z+x)],
    ![-rev d (z+x), -c (z+x), b (z+x), a (z-x)]] p.1 q.1

def orth {I : Type} [Fintype I] [DecidableEq I] (K : I → I → ℤ) :=
  ∀ i j, (∑ k, K i k * K j k) = if i = j then 1620 else 0

lemma gs_orth (a b c d : G → ℤ)
    (h : ∀ t, paf a t + paf b t + paf c t + paf d t = if t = 0 then 1620 else 0) :
    orth (gs a b c d) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have e := h (y-x)
  simp only [sub_eq_zero, eq_comm (a := y) (b := x)] at e
  fin_cases i <;> fin_cases j <;>
    simp [gs, sum_neg_distrib, paf_sub, paf_shift, paf_rev, neg_mul, mul_neg]
  all_goals first
    | exact e
    | (rw [← e]; ring)
    | (rw [cr a (rev b), rr'' c d]; ring)
    | (rw [cr a (rev c), rr'' b d]; ring)
    | (rw [cr a (rev d), rr'' b c]; ring)
    | (rw [cr a (rev b), rr c d]; ring)
    | (rw [cr a (rev c), rr b d]; ring)
    | (rw [cr a (rev d), rr b c]; ring)
    | (rw [cr a d, rr' b c]; ring)
    | (rw [cr a d, rr' c b]; ring)
    | (rw [cr a c, rr' b d]; ring)
    | (rw [cr a c, rr' d b]; ring)
    | (rw [cr a b, rr' c d]; ring)
    | (rw [cr a b, rr' d c]; ring)

def K := gs A B C L

lemma Kt (x y : J) : K x y = gs (rev A) (fun u => -B u)
    (fun u => -C u) (fun u => -L u) y x := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  fin_cases i <;> fin_cases j <;> simp [K, gs, rev, add_comm]

def rho (p : J) : J :=
  (![1,0,3,2] p.1, ![mu p.2,-mu p.2,-mu p.2,mu p.2] p.1)
def sigma (p : J) : J :=
  (![2,3,0,1] p.1, ![-mu p.2,mu p.2,mu p.2,-mu p.2] p.1)
def twist (p : J) : ℤ := ![1,1,-1,1] p.1

lemma rho_inv : Function.Involutive rho := by
  rintro ⟨i,x⟩
  fin_cases i <;> simp [rho, mu_neg, mu_sq]
lemma sigma_inv : Function.Involutive sigma := by
  rintro ⟨i,x⟩
  fin_cases i <;> simp [sigma, mu_neg, mu_sq]
lemma rho_free (p : J) : rho p ≠ p := by
  obtain ⟨i,x⟩ := p
  fin_cases i <;> simp [rho]
lemma sigma_free (p : J) : sigma p ≠ p := by
  obtain ⟨i,x⟩ := p
  fin_cases i <;> simp [sigma]
lemma twist_sign (p : J) : sign (twist p) := by
  obtain ⟨i,x⟩ := p
  fin_cases i <;> simp [sign, twist]

lemma K_sign (p q : J) : sign (K p q) := by
  have ha (x) : sign (A x) := by simp [A, layer, sgn, sign]
  have hb (x) : sign (B x) := by simp [B, layer, sgn, sign]
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  fin_cases i <;> fin_cases j <;> simp [K, gs, C, L, rev] <;>
    first | apply ha | apply hb | apply negsign; first | apply ha | apply hb

lemma K_inv (p q : J) :
    twist (sigma q) * K (rho p) (sigma q) = twist q * K p q := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  fin_cases i <;> fin_cases j <;>
    simp [K, gs, rho, sigma, twist, C, L, rev, sub_eq_add_neg, mu_add, mu_neg, mu_sq, add_comm]

/-! ## Transport the checks along the shift orbits -/

lemma st_zero (x : G) : step x = 0 ↔ x = 0 := by
  exact ⟨(phase x).2.2, by rintro rfl; rfl⟩

lemma st_bij : Function.Bijective step := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  have hn : step (-y) + step y = 0 := by rw [← step_add, neg_add_cancel]; rfl
  have h : step (-y+x) = 0 := by rw [step_add, he, hn]
  exact ((neg_add_eq_zero.mp ((st_zero _).mp h))).symm

lemma st_paf (f : G → ℤ) (d : G) : paf f (step d) = paf (fun z => f (step z)) d := by
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective step st_bij)
  intro x
  change _ = f (step x) * f (step x + step d)
  simp only [step_add]

lemma st_score (d : G) : score (step d) = score d := by
  have h (x : G) := (phase x).1
  have h₁ : (fun x => A (step x)) = L := funext fun x => (h x).1
  have h₂ : (fun x => B (step x)) = C := funext fun x => (h x).2.1
  have h₃ : (fun x => C (step x)) = rev B := funext fun x => (h x).2.2.1
  have h₄ : (fun x => L (step x)) = rev A := funext fun x => (h x).2.2.2
  unfold score
  rw [st_paf, st_paf B, st_paf C, st_paf L, h₁,h₂,h₃,h₄,paf_rev,paf_rev]
  abel

lemma covered_ok (x : G) (h : covered x = true) :
    score x = if x = 0 then 1620 else 0 := by
  rw [score_eq]
  obtain ⟨a,b,c,d,e⟩ := x
  have classify : ∀ i j k l : E, covered (i,j,k,l,0) = true →
      (i,j,k,l) ∈ ([(0,0,0,0),(1,0,0,0),(0,0,1,0),(2,1,2,1),(0,1,2,2)] : List (E × E × E × E)) := by
    decide +kernel
  have hc := classify a b c d h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    first | exact check_1 e | exact check_2 e | exact check_3 e | exact check_4 e | exact check_5 e

lemma score_ok (x : G) : score x = if x = 0 then 1620 else 0 := by
  suffices hh : ∀ n y, hits n y = true → score y = if y = 0 then 1620 else 0 from
    hh 19 x (phase x).2.1
  intro n
  induction n with
  | zero => exact covered_ok
  | succ n ih =>
    intro y h
    simp only [hits, Bool.or_eq_true] at h
    rcases h with h | h
    · exact covered_ok _ h
    · simpa only [st_score, st_zero] using ih _ h

lemma rows : orth K := gs_orth A B C L score_ok
lemma cols : orth (fun p q => K q p) := by
  have h := gs_orth (rev A) (fun u => -B u) (fun u => -C u) (fun u => -L u)
     (by intro x; simpa only [paf_neg,paf_rev,score] using score_ok x)
  intro i j
  simp only [Kt]
  exact h i j

/-! ## Conjugacy of free involutions and relabeling the array -/

section Relabel
variable {I I' : Type} [Fintype I] [Fintype I']

-- Select one representative from every two-cycle using an arbitrary numbering.
noncomputable def first (p : I → I) (x : I) := Fintype.equivFin I x < Fintype.equivFin I (p x)

noncomputable def splitPairs (p : I → I) (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i) :
    (Bool × {x // first p x}) ≃ I := by
  classical
  have hn (x : I) : first p (p x) ↔ ¬first p x := by
    have hh := (Fintype.equivFin I).injective.ne (hf x)
    unfold first
    rw [hi, not_lt, le_iff_lt_or_eq]
    simp [hh]
  refine Equiv.ofBijective (fun q => if q.1 then p q.2.val else q.2.val) ⟨?_, ?_⟩
  · rintro ⟨b,⟨x,hx⟩⟩ ⟨c,⟨y,hy⟩⟩ h
    cases b <;> cases c <;> simp at h ⊢
    · exact h
    · subst x; exact False.elim ((hn _).mp hx hy)
    · subst y; exact False.elim ((hn _).mp hy hx)
    · exact hi.injective h
  · intro x
    by_cases h : first p x
    · exact ⟨(false,⟨x,h⟩),rfl⟩
    · exact ⟨(true,⟨p x,(hn x).mpr h⟩), hi x⟩

lemma pair_match (p : I → I) (r : I' → I') (hi : Function.Involutive p)
    (hj : Function.Involutive r) (hf : ∀ i, p i ≠ i) (hg : ∀ i, r i ≠ i)
    (hc : Fintype.card I = Fintype.card I') :
    ∃ e : I ≃ I', ∀ x, e (p x) = r (e x) := by
  classical
  let f := splitPairs p hi hf
  let g := splitPairs r hj hg
  have hk := (Fintype.card_congr f).trans (hc.trans (Fintype.card_congr g).symm)
  simp only [Fintype.card_prod, Fintype.card_bool] at hk
  let k := Fintype.equivOfCardEq (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk)
  let e := f.symm.trans ((Equiv.prodCongr (Equiv.refl Bool) k).trans g)
  refine ⟨e, ?_⟩
  intro x
  obtain ⟨⟨b,i⟩,rfl⟩ := f.surjective x
  have hp : p (f (b,i)) = f (!b,i) := by
    cases b
    · rfl
    · exact hi _
  rw [hp]
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  cases b
  · rfl
  · exact (hj _).symm

lemma transport (r t : I → I) (hr : Function.Involutive r) (ht : Function.Involutive t)
    (fr : ∀ i, r i ≠ i) (ft : ∀ i, t i ≠ i) (hc : Fintype.card I = 1620) [DecidableEq I] :
    ∃ k : I → I → ℤ, (∀ x y, sign (k x y)) ∧ orth k ∧ orth (fun i j => k j i) ∧
       ∀ x y, k (r x) (t y) = k x y := by
  have card : Fintype.card I = Fintype.card J := by simp [hc,J,G,E,D,ZMod.card]
  obtain ⟨f,hf⟩ := pair_match r rho hr rho_inv fr rho_free card
  obtain ⟨g,hg⟩ := pair_match t sigma ht sigma_inv ft sigma_free card
  refine ⟨fun i j => twist (g j)*K (f i) (g j),
    fun _ _ => mulsign (twist_sign _) (K_sign _ _), ?_, ?_, ?_⟩
  · intro i j
    have hv := rows (f i) (f j)
    simp only [f.injective.eq_iff] at hv
    rw [← hv]
    apply Fintype.sum_equiv g
    intro x
    rcases twist_sign (g x) with h | h <;> simp [h]
  · intro i j
    have he : (∑ x, K (f x) (g i) * K (f x) (g j)) = if i=j then 1620 else 0 := by
      simpa only [g.injective.eq_iff] using
        (Fintype.sum_equiv f (fun x => K (f x) (g i)*K (f x) (g j)) (fun y => K y (g i)*K y (g j)) (fun _ => rfl)).trans (cols (g i) (g j))
    simp_rw [mul_mul_mul_comm (twist (g i)) _ (twist (g j)), ← mul_sum, he]
    by_cases h : i = j
    · subst j; rcases twist_sign (g i) with h | h <;> simp [h]
    · simp [h]
  · intro i j
    simp only [hf,hg,K_inv]

end Relabel

/-! ## Character sums in the field of order 1621 -/

abbrev F := ZMod 1621

instance prime : Fact (Nat.Prime 1621) := ⟨by decide +kernel⟩

abbrev X := Fˣ
abbrev W := Bool ⊕ X

lemma oddF : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide

noncomputable section

def chi : F → ℤ := quadraticChar F

lemma chi_mul (x y : F) : chi (x*y) = chi x * chi y := map_mul _ _ _
lemma chi_zero : chi 0 = 0 := quadraticChar_zero
lemma chi_sgn (x : F) (hx : x ≠ 0) : sign (chi x) := quadraticChar_dichotomy hx
lemma chi_sq (x : F) (hx : x ≠ 0) : chi x * chi x = 1 := by
  rw [← sq]
  exact quadraticChar_sq_one hx

lemma chi_sum : ∑ x, chi x = 0 := quadraticChar_sum_zero oddF
lemma chi_neg (x : F) : chi (-x) = chi x := by
  have hn : chi (-1) = 1 := by
    rw [show (-1:F) = 166^2 by decide +kernel]
    exact quadraticChar_sq_one' (by decide +kernel)
  rw [← neg_one_mul, chi_mul, hn, one_mul]

lemma chi_shift (x : F) : ∑ z, chi (x+z) = 0 := by
  rw [← chi_sum]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun z => rfl)

lemma chi_dot (x y : F) :
    (∑ z, chi (x+z) * chi (y+z)) = (if x=y then 1621 else 0) - 1 := by
  by_cases h : x = y
  · subst y
    have hu : ∀ z, chi (x+z) * chi (x+z) = 1 - if z = -x then 1 else 0 := by
      intro z
      split
      · subst z; simp [chi_zero]
      · rename_i hn
        rw [chi_sq, sub_zero]
        exact fun e => hn (eq_neg_of_add_eq_zero_right e)
    simp_rw [hu, sum_sub_distrib]
    simp [F, ZMod.card]
  · have hn := sub_ne_zero.mpr h
    let r : F → F := fun z => 1 + (x-y)*(y+z)⁻¹
    have hr : Function.Bijective r := by
      apply Finite.injective_iff_bijective.mp
      intro a b hab
      exact add_left_cancel (inv_injective (mul_left_cancel₀ hn (add_left_cancel hab)))
    have hu : ∀ z, chi (x+z)*chi (y+z) = chi (r z) - if z = -y then 1 else 0 := by
      intro z
      split
      · subst z; simp [r, chi_zero, show chi 1 = 1 from map_one (quadraticChar F)]
      · rename_i hh
        have nz : y+z ≠ 0 := fun e => hh (eq_neg_of_add_eq_zero_right e)
        have he : x+z = r z * (y+z) := by
          unfold r
          rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ nz, mul_one]
          ring
        rw [he, chi_mul, mul_assoc, chi_sq _ nz, mul_one, sub_zero]
    have hv : ∑ z, chi (r z) = 0 :=
      (Fintype.sum_equiv (Equiv.ofBijective r hr) (fun z => chi (r z)) chi (fun _ => rfl)).trans chi_sum
    simp_rw [hu, sum_sub_distrib]
    simp [hv, h]

lemma sumX (f : F → ℤ) : (∑ x : X, f x.val) = (∑ x, f x) - f 0 := by
  let e : Option X → F := fun z => z.elim 0 Units.val
  have he : Function.Bijective e := by
    constructor
    · rintro (_|a) (_|b) h
      · rfl
      · exact False.elim (b.ne_zero h.symm)
      · exact False.elim (a.ne_zero h)
      · exact congrArg some (Units.ext h)
    · intro x
      by_cases h : x = 0
      · exact ⟨none,h.symm⟩
      · exact ⟨some (Units.mk0 x h),rfl⟩
  have ht := Fintype.sum_equiv (Equiv.ofBijective e he) (fun x => f (e x)) f (fun _ => rfl)
  rw [Fintype.sum_option] at ht
  change f 0 + (∑ x : X, f x.val) = _ at ht
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans ht)

lemma cardX : Fintype.card X = 1620 := by
  have h := sumX (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, F, ZMod.card] at h
  have t : (Fintype.card X : ℤ) = 1620 := h
  exact_mod_cast t

def ch (x : X) := chi x.val
def T (x y : X) := chi (x.val + y.val)

lemma cj : ∑ x, ch x = 0 := by
  unfold ch
  rw [sumX chi, chi_sum, chi_zero, sub_zero]
lemma cc (x) : ch x * ch x = 1 := chi_sq _ x.ne_zero
lemma tj (x : X) : ∑ y, T x y = -ch x := by
  unfold T ch
  rw [sumX (fun y => chi (x.val+y)), chi_shift, add_zero, zero_sub]
lemma tc (x : X) : ∑ y, T x y * ch y = -1 := by
  have h := chi_dot x.val 0
  simp only [zero_add, ite_eq_right x.ne_zero] at h
  unfold T ch
  rw [sumX (fun y => chi (x.val+y)*chi y), h, chi_zero, mul_zero, sub_zero, zero_sub]
lemma tt (x y : X) :
    (∑ z, T x z * T y z) = (if x=y then 1621 else 0) - 1 - ch x * ch y := by
  unfold T ch
  rw [sumX (fun z => chi (x.val+z)*chi (y.val+z)), chi_dot, add_zero, add_zero]
  simp [Units.val_inj]
lemma rot_free (x : X) : -x ≠ x := by
  intro h
  have he : (-1:F) * x.val = 1 * x.val := by simpa using congrArg Units.val h
  exact (by decide +kernel : (-1:F) ≠ 1) (mul_right_cancel₀ x.ne_zero he)

variable (v : X) (hv : ch v = -1)

def tau (x : X) := v / x

lemma tau_inv : Function.Involutive (tau v) := by
  intro x
  simp [tau]
include hv in
lemma tau_free (x : X) : tau v x ≠ x := by
  intro h
  have he : v = x*x := div_eq_iff_eq_mul'.mp h
  rw [he] at hv
  unfold ch at hv
  rw [Units.val_mul, chi_mul, chi_sq _ x.ne_zero] at hv
  contradiction

/-! ## Signed row permutation of the conference matrix -/

def V : W → W → ℤ
  | .inl false, .inl false => 1
  | .inl true, .inl true => -1
  | .inl _, .inl _ => 0
  | .inl false, .inr y => ch y
  | .inl true, .inr _ => -1
  | .inr x, .inl false => ch x
  | .inr _, .inl true => -1
  | .inr x, .inr y => chi (x.val * y.val - v.val)

def perm : W → W
  | .inl b => .inl (!b)
  | .inr x => .inr (tau v x)

def pol : W → ℤ
  | .inl _ => 1
  | .inr _ => -1

lemma vsym (x y) : V v x y = V v y x := by
  rcases x with (_|_)|x <;> rcases y with (_|_)|y <;> simp [V, mul_comm]

lemma vent (x y : X) : V v (.inr x) (.inr y) = ch x * T (-(tau v x)) y := by
  unfold T ch
  rw [Units.val_neg, ← chi_mul, mul_add, mul_neg, show x.val * (tau v x).val = v.val by
    change (↑(x * (v / x)) : F) = _
    rw [mul_div_cancel]]
  simp [V,add_comm, sub_eq_add_neg]

lemma ch_sgn (x : X) : sign (ch x) := chi_sgn _ x.ne_zero
lemma tsign (x y : X) (h : y ≠ -x) : sign (T x y) :=
  chi_sgn _ (fun he => h (Units.ext (eq_neg_of_add_eq_zero_right he)))

lemma vzero (x) : V v x (perm v x) = 0 := by
  rcases x with (_|_)|x
  · rfl
  · rfl
  · rw [perm, vent]
    simp [T, chi_zero]
lemma vsign (x y) (h : y ≠ perm v x) : sign (V v x y) := by
  rcases x with (_|_)|x <;> rcases y with (_|_)|y <;>
    simp [perm,vent] at h ⊢
  all_goals first
    | exact ch_sgn _
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (apply mulsign (ch_sgn x); apply tsign; simpa using h)

include hv in
lemma ct (x) : ch x * ch (-(tau v x)) = -1 := by
  unfold ch
  rw [Units.val_neg, chi_neg, ← chi_mul]
  have h : x * tau v x = v := by simp [tau]
  rw [← Units.val_mul, h]
  exact hv

lemma sumcc : ∑ x, ch x * ch x = 1620 := by
  simp only [cc, sum_const, card_univ, cardX, nsmul_eq_mul]
  norm_num

include hv in
lemma vv (x y) : (∑ z, V v x z * V v y z) = if x=y then 1621 else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  rcases x with (_|_)|x <;> rcases y with (_|_)|y
  all_goals
    try simp only [vent]
  all_goals
    simp only [V, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
      one_mul, neg_mul, mul_neg, mul_one, neg_neg, mul_zero, zero_mul,
      sum_neg_distrib, cj, sumcc, sum_const, card_univ, cardX, nsmul_eq_mul]
  all_goals try norm_num
  · simp_rw [mul_left_comm (ch _) (ch y), ← mul_sum, mul_comm (ch _) (T _ _), tc]
    ring
  · rw [← mul_sum, tj, mul_neg, ct v hv]; ring
  · simp_rw [mul_assoc, ← mul_sum, tc]
    ring
  · rw [← mul_sum, tj, mul_neg, ct v hv]; ring
  · simp_rw [mul_mul_mul_comm (ch x) _ (ch y), ← mul_sum, tt]
    simp only [neg_inj, (tau_inv v).injective.eq_iff]
    have hxy : ch x * ch y * (ch (-tau v x) * ch (-tau v y)) = 1 := by
      rw [mul_mul_mul_comm, ct v hv, ct v hv]; norm_num
    rw [mul_sub, mul_sub, hxy]
    by_cases h : x = y
    · subst y; simp only [↓reduceIte, cc]; ring
    · simp only [h, ↓reduceIte]; ring

/-! ## Kumar lift: two sign channels on each of the top and bottom indices -/
def eps (b : Bool) : ℤ := if b then -1 else 1

abbrev Top := X × Bool
abbrev Bot := W × Bool
abbrev Idx := Top ⊕ Bot

variable (k : X → X → ℤ)

def U (x y : Top) :=
  T x.1 y.1 + (if y.1 = -x.1 then eps x.2 * eps y.2 else 0)

def Y (x : Top) : W → ℤ
  | .inl false => 1
  | .inl true => ch x.1
  | .inr y => eps x.2 * k x.1 y

def VV (x y : Bot) :=
  (if y.1 = perm v x.1 then pol x.1 else 0) + eps x.2 * eps y.2 * V v x.1 y.1

def H : Idx → Idx → ℤ
  | .inl x, .inl y => U x y
  | .inl x, .inr y => Y k x y.1
  | .inr x, .inl y => Y k y x.1
  | .inr x, .inr y => VV v x y

lemma eps_sign (b) : sign (eps b) := by cases b <;> simp [sign,eps]
lemma pp : Function.Involutive (perm v) := by
  rintro ((_ | _) | x)
  · rfl
  · rfl
  · exact congrArg Sum.inr (tau_inv v x)

lemma polperm (x) : pol (perm v x) = pol x := by cases x <;> rfl
lemma polsq (x) : pol x * pol x = 1 := by cases x <;> simp [pol]
lemma UU_sym (x y) : U x y = U y x := by
  have he : x.1 = -y.1 ↔ y.1 = -x.1 :=
    ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
  simp only [U, T, he, add_comm x.1.val y.1.val, mul_comm (eps x.2)]

lemma VV_sym (x y) : VV v x y = VV v y x := by
  unfold VV
  simp only [vsym v x.1 y.1, mul_comm (eps x.2), show x.1 = perm v y.1 ↔ y.1 = perm v x.1 from
    ⟨fun h => by rw [h, pp v], fun h => by rw [h, pp v]⟩]
  by_cases h : y.1 = perm v x.1 <;> simp [h,polperm]

lemma H_sym (x y) : H v k x y = H v k y x := by
  cases x <;> cases y <;> simp only [H, UU_sym, VV_sym]

lemma H_sign (hk : ∀ i j, sign (k i j)) (x y) : sign (H v k x y) := by
  have hy (u t) : sign (Y k u t) := by
    rcases t with (_|_)|z
    · exact Or.inl rfl
    · apply ch_sgn
    · exact mulsign (eps_sign _) (hk _ _)
  rcases x with x|x <;> rcases y with y|y
  · change sign (U x y)
    unfold U
    split
    · rename_i h
      rw [h, show T x.1 (-x.1) = 0 by simp [T,chi_zero], zero_add]
      exact mulsign (eps_sign _) (eps_sign _)
    · rw [add_zero]; apply tsign; assumption
  · exact hy _ _
  · exact hy _ _
  · change sign (VV v x y)
    unfold VV
    split
    · rename_i h
      rw [h, vzero, mul_zero, add_zero]
      cases x.1 <;> simp [sign,pol]
    · rename_i h
      rw [zero_add]
      exact mulsign (mulsign (eps_sign _) (eps_sign _)) (vsign _ _ _ h)

variable (hk : orth k) (hc : orth (fun i j => k j i))
   (hinv : ∀ i j, k (-i) (tau v j) = k i j)

include hk in
lemma YY (x y : Top) :
    (∑ z, Y k x z * Y k y z) =
    1 + ch x.1 * ch y.1 + eps x.2 * eps y.2 * (if x.1 = y.1 then 1620 else 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [Y, mul_mul_mul_comm (eps x.2) _ (eps y.2), ← mul_sum, hk x.1 y.1]
  ring

lemma UU (x y : Top) :
    (∑ z, U x z * U y z) =
    2 * ((if x.1 = y.1 then 1621 else 0) - 1 - ch x.1 * ch y.1)
     + (if x.1 = y.1 then 2 * eps x.2 * eps y.2 else 0) := by
  have he (z : X) : (∑ a : Bool, U x (z,a)*U y (z,a)) =
      2 * (T x.1 z * T y.1 z) +
      (if z = -x.1 then if z = -y.1 then 2 * eps x.2 * eps y.2 else 0 else 0) := by
    rw [Fintype.sum_bool]
    unfold U
    simp only [eps, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> ring
  rw [Fintype.sum_prod_type]
  simp_rw [he, sum_add_distrib, ← mul_sum, tt]
  simp

include hc in
lemma YtY (x y : W) :
    (∑ z, Y k z x * Y k z y) = if x=y then 3240 else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  have hcol (a b) : (∑ z, k z a * k z b) = if a=b then 1620 else 0 := hc a b
  rcases x with (_|_)|x <;> rcases y with (_|_)|y <;>
    simp only [Y, eps, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, one_mul, mul_one, neg_mul, mul_neg, neg_neg, neg_add_cancel,
      cc, sum_add_distrib, hcol, cj, sum_const, card_univ, cardX, nsmul_eq_mul]
  all_goals try split
  all_goals norm_num

include hinv in
lemma UY (x : Top) (y : W) :
    (∑ z, U x z * Y k z y) = -2 * pol y * Y k x (perm v y) := by
  rw [Fintype.sum_prod_type]
  rcases y with (_|_)|y
  · have hh (z : X) : (∑ a, U x (z,a)*Y k (z,a) (.inl false)) = 2*T x.1 z := by
      simp [U,Y,eps]; split <;> ring
    simp_rw [hh, ← mul_sum, tj]
    simp [Y,perm,pol]
  · have hh (z : X) : (∑ a, U x (z,a)*Y k (z,a) (.inl true)) = 2*(T x.1 z * ch z) := by
      simp [U,Y,eps]; split <;> ring
    simp_rw [hh, ← mul_sum, tc]
    simp [Y,perm,pol]
  · have hh (z : X) : (∑ a, U x (z,a)*Y k (z,a) (.inr y)) =
        if z = -x.1 then 2*eps x.2*k z y else 0 := by
      simp only [Fintype.sum_bool,U,Y,eps,Bool.false_eq_true,↓reduceIte]
      split_ifs <;> ring
    have hi : k (-x.1) y = k x.1 (tau v y) := by
      simpa only [tau_inv v y] using hinv x.1 (tau v y)
    simp_rw [hh]
    simp [hi, Y,perm,pol]
    ring

lemma YV (x : Top) (y : Bot) :
    (∑ z : Bot, Y k x z.1 * VV v y z) = 2 * pol y.1 * Y k x (perm v y.1) := by
  have h (z : W) : (∑ a, Y k x z * VV v y (z,a)) =
      if z = perm v y.1 then 2*pol y.1*Y k x z else 0 := by
    rw [Fintype.sum_bool]
    simp only [VV,eps,Bool.false_eq_true,↓reduceIte]
    split <;> ring
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  rw [sum_ite_eq']
  simp

include hv in
lemma VVsq (x y : Bot) :
    (∑ z, VV v x z * VV v y z) =
    2 * eps x.2 * eps y.2 * (if x.1 = y.1 then 1621 else 0) +
      (if x.1 = y.1 then 2 else 0) := by
  have hh (z : W) : (∑ a, VV v x (z,a) * VV v y (z,a)) =
      2 * eps x.2 * eps y.2 * (V v x.1 z * V v y.1 z) +
      (if z = perm v x.1 then if z = perm v y.1 then 2*(pol x.1*pol y.1) else 0 else 0) := by
    rw [Fintype.sum_bool]
    simp only [VV,eps,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> ring
  rw [Fintype.sum_prod_type]
  simp_rw [hh, sum_add_distrib, ← mul_sum, vv v hv]
  simp [(pp v).injective.eq_iff]
  split
  · rename_i h; rw [h,polsq]; ring
  · rfl

include hv hk hc hinv in
lemma H_dot (x y : Idx) :
    (∑ z, H v k x z * H v k y z) = if x=y then 6484 else 0 := by
  have hb (u : Top) (w : Bot) : (∑ z, H v k (.inl u) z * H v k (.inr w) z) = 0 := by
    rw [Fintype.sum_sum_type]
    change (∑ z, U u z * Y k z w.1) + (∑ z : Bot, Y k u z.1 * VV v w z) = _
    rw [UY v k hinv, YV]; ring
  rcases x with x|x <;> rcases y with y|y
  · rw [Fintype.sum_sum_type]
    change (∑ z, U x z * U y z) + (∑ z : Bot, Y k x z.1 * Y k y z.1) = _
    rw [UU, Fintype.sum_prod_type (α₁ := W)]
    simp_rw [Fintype.sum_bool, sum_add_distrib, YY k hk]
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    cases a <;> cases b <;> by_cases he : i=j <;> simp [eps,he] <;> ring
  · simpa using hb x y
  · simp_rw [mul_comm (H v k (.inr x) _), hb]
    simp
  · rw [Fintype.sum_sum_type]
    change (∑ z, Y k z x.1 * Y k z y.1) + (∑ z, VV v x z * VV v y z) = _
    rw [YtY k hc, VVsq v hv]
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    cases a <;> cases b <;> by_cases he : i=j <;> simp [eps,he]

lemma reindex {I : Type} [Fintype I] [DecidableEq I] (hcard : Fintype.card I = 6484)
    (M : I → I → ℤ) (hs : ∀ i j, sign (M i j)) (ht : ∀ i j, M i j = M j i)
    (hd : ∀ i j, (∑ l, M i l * M j l) = if i=j then 6484 else 0) :
    ∃ M : Fin 6484 → Fin 6484 → ℤ, (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      (∀ i j, M i j = M j i) ∧
      ∀ i j, (∑ l, M i l * M j l) = if i=j then 6484 else 0 := by
  let e : Fin 6484 ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i j => M (e i) (e j), fun _ _ => hs _ _, fun _ _ => ht _ _, ?_⟩
  intro i j
  have he := hd (e i) (e j)
  simp only [e.injective.eq_iff] at he
  rw [← he]
  apply Fintype.sum_equiv e
  intro z
  rfl

-- Keep the cardinal arithmetic abstract so the kernel need not reduce
-- an enumeration of pairs of field elements to count the units.
lemma cardLayout (I : Type) [Fintype I] (hi : Fintype.card I = 1620) :
    Fintype.card ((I × Bool) ⊕ ((Bool ⊕ I) × Bool)) = 6484 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hi]

lemma cardIdx : Fintype.card Idx = 6484 := cardLayout X cardX

/-- Existence of a symmetric Hadamard matrix of order 4 × 1621. -/
theorem symmetric_hadamard_6484 :
    ∃ M : Fin 6484 → Fin 6484 → ℤ, (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      (∀ i j, M i j = M j i) ∧
      ∀ i j, (∑ l, M i l * M j l) = if i=j then 6484 else 0 := by
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' oddF
  change ch u = -1 at hu
  obtain ⟨a,hs,hr,hc,hi⟩ := transport (fun x : X => -x) (tau u)
    neg_neg (tau_inv u) rot_free (tau_free u hu) cardX
  exact reindex cardIdx (H u a) (H_sign u a hs) (H_sym u a) (H_dot u hu a hr hc hi)
end
end Symmetric6484
