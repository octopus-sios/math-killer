import Conjectures.BalancedArrays.U24Fourier

/-! A comparison of finite even moments by lifting the three angles.
The estimate is independent of the mesh size once aliasing is excluded. -/
namespace BalancedArrays.U24
noncomputable section
open Finset Complex
open scoped ComplexConjugate

variable {N m : ℕ} {ω : ℂ}

private theorem monomial_sum (ho : IsPrimitiveRoot ω N) {z : ℂ} (hz : ‖z‖ = 1)
    {d : ℕ} (hd : 0 < d) {a b : ℕ} (ha : d*a < N) (hb : d*b < N) :
    ∑ i ∈ range N, (z*(ω^i)^d)^a * (conj (z*(ω^i)^d))^b =
      if a=b then (N:ℂ) else 0 := by
  have hw := ho.norm'_eq_one (by omega)
  have he (i : ℕ) : (z*(ω^i)^d)^a * (conj (z*(ω^i)^d))^b =
      pulse z a b * pulse (ω^i) (d*a) (d*b) := by
    have H : ‖z*(ω^i)^d‖ = 1 := by simp [hz,hw]
    rw [← Complex.inv_eq_conj H,mul_pow,inv_pow,mul_pow,← pow_mul,← pow_mul,pulse,pulse]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  simp_rw [he,← mul_sum]
  simp only [pulse_sum ho ha hb,mul_right_inj' hd.ne']
  split
  · rename_i h
    subst b
    have hz' : z ≠ 0 := by intro h; simp [h] at hz
    simp [pulse,hz']
  simp

private theorem re_pow_sum (ho : IsPrimitiveRoot ω N) (hm : 2*m < N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ i ∈ range N, (z*ω^i).re^m = ∑ i ∈ range N, ((ω^i)^2).re^m := by
  suffices h : ∑ i ∈ range N, (z*ω^i+conj (z*ω^i))^m =
      ∑ i ∈ range N, ((ω^i)^2+conj ((ω^i)^2))^m by
    have ha (z : ℂ) : z+conj z = (2:ℂ)*z.re := by apply Complex.ext <;> simp; ring
    simp only [ha,mul_pow,← mul_sum] at h
    have hh := mul_left_cancel₀ (show (2:ℂ)^m ≠ 0 by exact pow_ne_zero m (by norm_num)) h
    exact_mod_cast hh
  simp only [add_pow]
  rw [sum_comm,sum_comm (s:=range N)]
  apply sum_congr rfl
  intro i hi
  rw [← sum_mul,← sum_mul]
  congr 1
  have h := mem_range.mp hi
  have H := monomial_sum ho hz (d:=1) (by decide)
    (a:=i) (b:=m-i) (by omega) (by omega)
  have G := monomial_sum ho (z:=1) (by simp) (d:=2) (by decide)
    (a:=i) (b:=m-i) (by omega) (by omega)
  simpa only [one_mul,pow_one] using H.trans G.symm

private theorem shift_sum (ho : IsPrimitiveRoot ω N) (hm : 2*m < N)
    {z : ℂ} (hz : ‖z‖ = 1) (b : ℝ) :
    ∑ i ∈ range N, (((z*ω^i).re+b)/3)^m =
    ∑ i ∈ range N, ((((ω^i)^2).re+b)/3)^m := by
  simp only [div_eq_mul_inv,mul_pow,← sum_mul,add_pow]
  congr 1
  rw [sum_comm,sum_comm (s:=range N)]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [← sum_mul,← sum_mul,← sum_mul,← sum_mul,re_pow_sum ho (m:=i) (by omega) hz]

abbrev Grid (N : ℕ) := Fin N × Fin N × Fin N

def mesh (ω : ℂ) (f : ℂ → ℂ → ℂ → ℝ) (i : Grid N) : ℝ :=
  f (ω^i.1.val) (ω^i.2.1.val) (ω^i.2.2.val)

def axis (u v w : ℂ) := (u.re+v.re+w.re)/3
def mode (u v w : ℂ) := axis (u^2) (v^2) (w^2)

theorem mesh_sum (f : ℂ → ℂ → ℂ → ℝ) :
    ∑ i : Grid N, mesh ω f i =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, f (ω^i) (ω^j) (ω^k) := by
  simp only [Fintype.sum_prod_type,mesh,Finset.sum_range]

theorem shift_axes (ho : IsPrimitiveRoot ω N) (hm : 2*m < N)
    {p q r : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) :
    ∑ i : Grid N, mesh ω (fun u v w => axis (p*u) (q*v) (r*w) ^ m) i =
    ∑ i : Grid N, mesh ω (fun u v w => mode u v w ^ m) i := by
  rw [mesh_sum,mesh_sum]
  unfold mode axis
  have H (a : ℝ) :
      ∑ i ∈ range N, ∑ j ∈ range N, ((a+(q*ω^i).re+(r*ω^j).re)/3)^m =
      ∑ i ∈ range N, ∑ j ∈ range N, ((a+((ω^i)^2).re+((ω^j)^2).re)/3)^m := by
    simp_rw [add_comm (a+_) _,shift_sum ho hm hr]
    rw [sum_comm,sum_comm (s:=range N) (f:=fun i j => ((((ω^j)^2).re+(a+((ω^i)^2).re))/3)^m)]
    apply sum_congr rfl
    intro j _
    simp_rw [← add_assoc,add_comm (_+a) _]
    exact shift_sum ho hm hq _
  simp_rw [H,add_assoc]
  rw [sum_comm,sum_comm (s:=range N)
    (f:=fun i j => ∑ k ∈ range N, ((((ω^i)^2).re+(((ω^j)^2).re+((ω^k)^2).re))/3)^m)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm,sum_comm (s:=range N)
    (f:=fun i k => ((((ω^i)^2).re+(((ω^j)^2).re+((ω^k)^2).re))/3)^m)]
  apply sum_congr rfl
  intro k _
  exact shift_sum ho hm hp _

def basis (b : Bool) : ℂ := if b then -1 else 1

theorem unit_bits {z : ℂ} (hz : ‖z‖ = 1) :
    z.re^2+z.im^2 = 1 ∧ |z.re| ≤ 1 ∧ |z.im| ≤ 1 := by
  have H := normSq_eq_norm_sq z
  rw [hz,normSq_apply] at H
  exact ⟨by linarith,(abs_re_le_norm z).trans_eq hz,(abs_im_le_norm z).trans_eq hz⟩

private theorem signs (z : ℂ) :
    ∃ b : Bool, (basis b*z).re = |z.re| := by
  rcases le_total 0 z.re with hz|hz
  · exact ⟨false,by simp [basis,abs_of_nonneg hz]⟩
  exact ⟨true,by simp [basis,abs_of_nonpos hz]⟩

private theorem lift_sq {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ (z : Bool) (a b : Bool),
      (1+|mode u v w|)/2 ≤ |axis (basis a*(if z then I else 1)*u)
        (basis b*(if z then I else 1)*v) ((if z then I else 1)*w)| := by
  have H (t : ℂ) (ht : ‖t‖=1) :
      ∃ (a b : Bool),
        ((t*u).re^2+(t*v).re^2+(t*w).re^2)/3 ≤ |axis (basis a*t*u) (basis b*t*v) (t*w)| := by
    obtain ⟨a,ha⟩ := signs (t*u)
    obtain ⟨b,hb⟩ := signs (t*v)
    have h (x : ℂ) (hx : ‖x‖=1) : (t*x).re^2 ≤ |(t*x).re| := by
      have hh := (unit_bits (show ‖t*x‖=1 by simp [hx,ht])).2.1
      nlinarith [sq_abs (t*x).re, abs_nonneg (t*x).re]
    rcases le_total 0 (t*w).re with hp|hp
    · refine ⟨a,b,?_⟩
      unfold axis
      rw [mul_assoc,mul_assoc (basis b),ha,hb]
      apply le_trans _ (le_abs_self _)
      linarith [h u hu,h v hv,h w hw,abs_of_nonneg hp]
    refine ⟨!a,!b,?_⟩
    have H' (a) : basis (!a) = -basis a := by cases a <;> simp [basis]
    unfold axis
    rw [H',H',neg_mul,neg_mul,neg_mul,neg_mul,mul_assoc,mul_assoc (basis b),
      neg_re,neg_re,ha,hb]
    apply le_trans _ (neg_le_abs _)
    linarith [h u hu,h v hv,h w hw,abs_of_nonpos hp]
  rcases le_total 0 (mode u v w) with hp|hp
  · obtain ⟨a,b,h⟩ := H 1 (by simp)
    refine ⟨false,a,b,?_⟩
    rw [abs_of_nonneg hp]
    simp only [Bool.false_eq_true,↓reduceIte]
    apply le_trans _ h
    simp only [one_mul,mode,axis,pow_two,mul_re]
    linarith [(unit_bits hu).1,(unit_bits hv).1,(unit_bits hw).1]
  obtain ⟨a,b,h⟩ := H I (by simp)
  refine ⟨true,a,b,?_⟩
  rw [abs_of_nonpos hp]
  simp only [↓reduceIte]
  apply le_trans _ h
  simp only [mode,axis,pow_two,mul_re,I_re,I_im]
  linarith [(unit_bits hu).1,(unit_bits hv).1,(unit_bits hw).1]

theorem eighth (ho : IsPrimitiveRoot ω N) (hm : 2*m < N) (he : Even m) :
    ∑ i : Grid N, ((1+|mesh ω mode i|)/2)^m ≤
      8 * ∑ i : Grid N, |mesh ω mode i|^m := by
  let t (j : Bool × Bool × Bool) : ℂ := if j.1 then I else 1
  let f (j : Bool × Bool × Bool) (u v w : ℂ) :=
    axis (basis j.2.1*t j*u) (basis j.2.2*t j*v) (t j*w) ^ m
  have hz : ‖ω‖ = 1 := ho.norm'_eq_one (by omega)
  calc
    _ ≤ ∑ i : Grid N, ∑ j, mesh ω (f j) i := by
      apply sum_le_sum
      rintro ⟨i,k,l⟩ _
      obtain ⟨z,a,b,h⟩ := lift_sq (u:=ω^i.val) (v:=ω^k.val) (w:=ω^l.val)
        (by simp [hz]) (by simp [hz]) (by simp [hz])
      have hh := pow_le_pow_left₀ (by positivity) h m
      rw [he.pow_abs] at hh
      refine le_trans (b:=mesh ω (f (z,a,b)) (i,k,l)) hh ?_
      apply single_le_sum (f:=fun j => mesh ω (f j) (i,k,l)) _ (mem_univ (z,a,b))
      exact fun _ _ => he.pow_nonneg _
    _ = _ := by
      have h (j : Bool × Bool × Bool) :
          ∑ i : Grid N, mesh ω (f j) i = ∑ i : Grid N, |mesh ω mode i|^m := by
        have ht : ‖t j‖ = 1 := by unfold t; split <;> simp
        have hb (a) : ‖basis a‖ = 1 := by unfold basis; split <;> simp
        simp only [he.pow_abs]
        exact shift_axes ho hm (by simp [ht,hb]) (by simp [ht,hb]) ht
      rw [sum_comm]
      simp_rw [h]
      norm_num [Fintype.card_prod]

end
end BalancedArrays.U24
