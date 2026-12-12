import Conjectures.Schrijver.Filter
import Conjectures.Schrijver.Four

/-! A common nine-state realization of the mixed four/five-grid filter.
Only half-edges at high vertices need to be scaled by D. -/
namespace SchrijverEulerianOrientations.Mix
open Finset Five
open scoped Classical

noncomputable section
set_option maxHeartbeats 1500000

def r := Real.sqrt (4 - phi^2)
def z : ℂ := (-(phi:ℂ) - Complex.I*r)/2
def t : ℂ := (-(phi:ℂ) + Complex.I*r)/2

theorem rsq : r^2 = 4-phi^2 :=
  Real.sq_sqrt (by rw [phi_eq]; linarith [phi_bounds.2])

theorem phi_range : 16180339887498948 ≤ 10^16*phi ∧ 10^16*phi ≤ 16180339887498949 := by
  constructor <;> nlinarith [phi_eq,phi_bounds.1]

theorem r_range : 11755705045849462 ≤ 10^16*r ∧ 10^16*r ≤ 11755705045849463 := by
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs := rsq
  rw [phi_eq] at hs
  constructor <;> nlinarith [phi_range.1,phi_range.2]

theorem pr_range : 19021130325903065 ≤ 10^16*(phi*r) ∧ 10^16*(phi*r) ≤ 19021130325903080 := by
  have h := mul_le_mul phi_range.1 r_range.1 (by norm_num)
    (phi_range.1.trans' (by norm_num))
  have g := mul_le_mul phi_range.2 r_range.2 (r_range.1.trans' (by norm_num)) (by norm_num)
  constructor <;> linarith

theorem zt : z*t=1 := by
  have hs : (r:ℂ)^2 = 4-(phi:ℂ)^2 := by exact_mod_cast rsq
  unfold z t
  linear_combination -(r:ℂ)^2/4 * Complex.I_sq + hs / 4

theorem add_zt : z+t = -(phi:ℂ) := by unfold z t; ring
theorem psi : z^5 = 1 ∧ t^5 = 1 := by
  have hv : (phi:ℂ)^2 = (phi:ℂ) + 1 := by exact_mod_cast phi_eq
  have aux (x y : ℂ) (h : x*y = 1) (k : x+y = -(phi:ℂ)) : x^5 = 1 := by
    have e : x^2 + (phi:ℂ)*x + 1 = 0 := by linear_combination x*k - h
    linear_combination (x-1)*(x^2 + (1-(phi:ℂ))*x+1)*e + (x-1)*x^2*hv
  exact ⟨aux z t zt add_zt,aux _ _ (by rw [mul_comm,zt]) (by rw [add_comm,add_zt])⟩

def re (i : F) : ℝ := match i.val with
  | 0 => 2 | 1 | 4 => -phi | _ => phi-1
def im (i : F) : ℝ := match i.val with
  | 0 => 0 | 1 => -r | 2 => phi*r | 3 => -(phi*r) | _ => r

theorem coords (i : F) :
    z^i.val + t^i.val = (re i:ℂ) ∧
    Complex.I * (t^i.val - z^i.val) = (im i:ℂ) := by
  have h1 : Complex.I * (t - z) = -(r:ℂ) := by
    unfold z t; linear_combination (r:ℂ)*Complex.I_sq
  have hv : (phi:ℂ)^2 = (phi:ℂ) + 1 := by exact_mod_cast phi_eq
  have h2 : z^2+t^2 = (phi:ℂ)-1 := by linear_combination (z+t-(phi:ℂ))*add_zt - 2*zt + hv
  have h3 : Complex.I * (t^2-z^2) = (phi:ℂ)*r := by
    linear_combination (t+z)*h1 - (r:ℂ)*add_zt
  have e3 : z^3 = t^2 := by
    calc
      _ = z^3 * (z*t)^2 := by rw [zt]; ring
      _ = z^5 * t^2 := by ring
      _ = _ := by rw [psi.1,one_mul]
  have e4 : z^4 = t := by
    calc
      _ = z^4 * (z*t) := by rw [zt,mul_one]
      _ = z^5 * t := by ring
      _ = _ := by rw [psi.1,one_mul]
  have f3 : t^3 = z^2 := by
    rw [← e4, ← pow_mul, show 4*3=5*2+2 by decide,pow_add,pow_mul,psi.1]; ring
  have f4 : t^4 = z := by
    rw [← e4, ← pow_mul, show 4*4=5*3+1 by decide,pow_add,pow_mul,psi.1]; ring
  fin_cases i <;> norm_num [re,im,e3,e4,f3,f4] <;> constructor <;>
    first | exact add_zt | exact h1 | exact h2 | exact h3 |
      linear_combination add_zt | linear_combination -h1 |
      linear_combination h2 | linear_combination -h3

def mixval (x : Color) (i : F) :=
  D * (((Four.four.a x).1:ℝ)*re i + (Four.four.a x).2*im i)/2

theorem cross_ok (x : Color) (i : F) : |mixval x i| ≤ (cross x i:ℝ) := by
  fin_cases x <;> fin_cases i <;> rw [abs_le] <;>
    norm_num [mixval,Four.four,D,re,im,cross] <;>
    constructor <;> linarith [phi_range.1,phi_range.2,r_range.1,r_range.2,pr_range.1,pr_range.2]

def pair : C → C → ℝ
  | .inl x,.inl y => Four.four.mat x y
  | .inl x,.inr y => mixval x y
  | .inr y,.inl x => mixval x y
  | .inr x,.inr y => (D:ℝ)^2 * signed x y

theorem dominates (x y : C) : |pair x y| ≤ (M x y:ℝ) := by
  cases x <;> cases y
  · next i j =>
    have he : ∀ i j, (Four.four.mat i j).natAbs = Four.M i j := by decide +kernel
    change |((Four.four.mat i j:ℤ):ℝ)| ≤ (Four.M i j:ℝ)
    rw [← he,← Int.cast_abs]; simp
  · exact cross_ok _ _
  · exact cross_ok _ _
  · simp only [pair,M,big,signed]
    split_ifs <;> rw [abs_le] <;> constructor <;> norm_num [D] <;>
      linarith [phi_range.1,phi_range.2]

def A : C → ℂ
  | .inl i => Four.four.A Complex.I i
  | .inr i => D * z^i.val
def B : C → ℂ
  | .inl i => Four.four.B Complex.I i
  | .inr i => D * t^i.val

theorem edge_cross (x : Color) (i : F) :
    (mixval x i:ℂ) = A (.inl x)*B (.inr i) + B (.inl x)*A (.inr i) := by
  have hd : Four.four.den = 2 := rfl
  simp only [A,B,Grid.A,Grid.B,hd,QPair.ev,QPair.bar,mixval]
  push_cast
  rw [← (coords i).1,← (coords i).2]; ring

theorem edge (x y : C) : (pair x y:ℂ) = A x * B y + B x * A y := by
  cases x <;> cases y
  · exact Grid.contract (T := Four.four) (z := Complex.I) (by simp [Four.four]) _ _
  · exact edge_cross _ _
  · next i j =>
    rw [mul_comm (A _),mul_comm (B (Sum.inr _)),add_comm]
    exact edge_cross j i
  · next i j =>
    simp only [pair,A,B,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
      Five.contraction zt add_zt psi.1 psi.2]
    ring

end
end SchrijverEulerianOrientations.Mix
