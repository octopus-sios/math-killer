import Conjectures.BalancedArrays.U24Mesh
import Conjectures.BalancedArrays.U24Cone

/-! The two lifts of the real three-angle coordinates. -/
namespace BalancedArrays.U24
noncomputable section
open Complex
open scoped ComplexConjugate

def ray (u : ℝ) : ℂ := u*(1+I)
def peak (u : ℝ) : ℂ := 1+4*ray u+6*ray u^2
def flip (x y z : ℂ) : Bool := decide (mode x y z < 0)

def point (u e c h : ℝ) : ℂ :=
  1 + 4*ray u*(c-I*h) + 6*ray u^2*e

theorem ray_pow (u : ℝ) : ray u ^ 4 = -((↑(4*u^4 : ℝ):ℂ)) := by
  unfold ray
  push_cast
  apply Complex.ext <;> simp [pow_succ]; ring

theorem to_point (u : ℝ) {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) :
    signal (ray u) x y z =
      point u (mode x y z) (x.re*y.re*z.re) (x.im*y.im*z.im) := by
  have hn {t : ℂ} (ht : ‖t‖ = 1) : t ≠ 0 := by intro h; simp [h] at ht
  have ht (x : ℂ) : x^2+(conj x)^2 = 2*((x^2).re:ℂ) := by
    rw [← map_pow]
    apply Complex.ext <;> simp only [add_re,add_im,conj_re,conj_im,mul_re,mul_im,ofReal_re,ofReal_im,re_ofNat,im_ofNat] <;> ring
  have hc : x*y*z + x*conj y*conj z + y*conj x*conj z + z*conj x*conj y =
      4*((↑(x.re*y.re*z.re):ℂ)-I*↑(x.im*y.im*z.im)) := by
    apply Complex.ext <;> simp <;> ring
  rw [signal_eq _ _ _ _ (hn hx) (hn hy) (hn hz)]
  simp only [div_eq_mul_inv,one_mul,← inv_pow,Complex.inv_eq_conj hx,
    Complex.inv_eq_conj hy,Complex.inv_eq_conj hz,hc,point,mode,axis]
  push_cast
  linear_combination ray u^2 * ht x + ray u^2 * ht y + ray u^2 * ht z

structure Corner (e c h : ℝ) : Prop where
  low : 0 ≤ e
  high : e ≤ 1
  cdist : |c-e| ≤ (1-e)/2
  hdist : |h| ≤ (1-e)/2

private theorem trig {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |x*y*z| ≤ (x^2+y^2+z^2)/3 ∧
    1-|x*y*z| ≤ 3-(x^2+y^2+z^2) ∧ |x*y*z| ≤ 1 := by
  rw [abs_mul,abs_mul]
  have hx' := abs_nonneg x
  have hy' := abs_nonneg y
  have hz' := abs_nonneg z
  have hp := mul_le_mul hx hy hy' (by norm_num)
  constructor
  · have H (a b : ℝ) : 2*|a| * |b| ≤ a^2+b^2 := by
      nlinarith [sq_abs a,sq_abs b,sq_nonneg (|a|-|b|)]
    linarith [H x y,H y z,H x z,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ |y| * |z| by positivity),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ |x| * |z| by positivity),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ |x| * |y| by positivity)]
  have he (a : ℝ) (ha : |a| ≤ 1) : a^2 ≤ |a| := by
    nlinarith [sq_abs a,abs_nonneg a]
  constructor
  · linarith [he x hx,he y hy,he z hz,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hz)]
  exact (mul_le_mul hp hz hz' (by norm_num)).trans (by norm_num)

private theorem pairs (u e c h : ℝ) :
    point u e (-c) (-h) = point (-u) e c h := by
  simp only [point,ray,ofReal_neg]
  ring

private theorem turn (u e c h : ℝ) :
    conj (point u e c h) = point u (-e) h c := by
  unfold point ray
  apply Complex.ext <;> simp [pow_two] <;> ring

theorem corners (u : ℝ) {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) :
    ∃ c h, Corner |mode x y z| c h ∧
      ∀ j : ℕ, orient flip (ray u) x y z ^ j + orient flip (ray (-u)) x y z ^ j =
        point u |mode x y z| c h ^ j + point (-u) |mode x y z| c h ^ j := by
  let c := x.re*y.re*z.re
  let h := x.im*y.im*z.im
  obtain ⟨rx,hx₁,hx₂⟩ := unit_bits hx
  obtain ⟨ry,hy₁,hy₂⟩ := unit_bits hy
  obtain ⟨rz,hz₁,hz₂⟩ := unit_bits hz
  have ha := trig hx₁ hy₁ hz₁
  have hb := trig hx₂ hy₂ hz₂
  have he : mode x y z = (x.re^2+y.re^2+z.re^2-(x.im^2+y.im^2+z.im^2))/3 := by
    simp [mode,axis,pow_two]
    ring
  have H : ∃ a b, |a|-|mode x y z| ≤ (1-|mode x y z|)/2 ∧ |mode x y z|-|a| ≤ (1-|mode x y z|)/2 ∧
      |b| ≤ (1-|mode x y z|)/2 ∧
      orient flip (ray u) x y z = point u |mode x y z| a b ∧
      orient flip (ray (-u)) x y z = point (-u) |mode x y z| a b := by
    simp only [orient,flip,decide_eq_true_eq,to_point _ hx hy hz]
    rcases lt_or_ge (mode x y z) 0 with hp|hp
    · simp only [hp,↓reduceIte,turn,abs_of_neg hp]
      exact ⟨x.im*y.im*z.im,x.re*y.re*z.re,by linarith [hb.1],by linarith [hb.2.1,abs_nonneg (x.im*y.im*z.im)],by linarith [ha.1],rfl,rfl⟩
    simp only [not_lt.mpr hp,↓reduceIte,abs_of_nonneg hp]
    exact ⟨x.re*y.re*z.re,x.im*y.im*z.im,by linarith [ha.1],by linarith [ha.2.1,abs_nonneg (x.re*y.re*z.re)],by linarith [hb.1],rfl,rfl⟩
  obtain ⟨a,b,ha',hb',hd,h₁,h₂⟩ := H
  have hk : |mode x y z| ≤ 1 := by linarith [abs_nonneg b]
  rcases le_total 0 a with hh|hh
  · rw [abs_of_nonneg hh] at ha' hb'
    exact ⟨a,b,⟨abs_nonneg _,hk,abs_le.mpr ⟨by linarith,by linarith⟩,hd⟩,
      fun j => by rw [h₁,h₂]⟩
  rw [abs_of_nonpos hh] at ha' hb'
  refine ⟨-a,-b,⟨abs_nonneg _,hk,abs_le.mpr ⟨by linarith,by linarith⟩,by simpa using hd⟩,?_⟩
  intro j
  rw [h₁,h₂,pairs,pairs,neg_neg,add_comm]

end
end BalancedArrays.U24
