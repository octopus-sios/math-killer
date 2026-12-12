import Conjectures.BalancedArrays.U24Fold
import Conjectures.BalancedArrays.U24Translated

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! Average all translated quadrature rules over the cube.
No passage to a limit is needed. -/
open MeasureTheory Finset

def phaseZ (a : ℝ) : ℂ := Complex.exp (a*Complex.I)

lemma phase_abs (a : ℝ) : ‖phaseZ a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma to_symbol (u : ℝ) (v : Space) :
    signal (ray u) (phaseZ (v 0)) (phaseZ (v 1)) (phaseZ (v 2)) =
      point u (modeQ (freq v)) (cosine v) (sine v) := by
  rw [to_point u (phase_abs _) (phase_abs _) (phase_abs _)]
  simp only [mode,axis,phaseZ,pow_two,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,cosine,cp,sine,sp,modeQ,freq,sine2,len2]
  congr 1
  linarith only [sin_sq_add_cos_sq (v 0),sin_sq_add_cos_sq (v 1),sin_sq_add_cos_sq (v 2)]

def raw (u : ℝ) (m : ℕ) (v : Space) :=
  (signal (ray u) (phaseZ (v 0)) (phaseZ (v 1)) (phaseZ (v 2)) ^ m).re

lemma four_raw (u : ℝ) (m : ℕ) (v : Space) :
    four u m v = raw u m v + raw u m (-v) + (raw (-u) m v + raw (-u) m (-v)) := by
  have he : freq (-v) = freq v := by simp [freq,sine2,len2]
  have hc : cosine (-v) = cosine v := by simp [cosine,cp]
  have hs : sine (-v) = -sine v := by simp [sine,sp]
  have ht (a b c : ℝ) : point (-u) a b c = point u a (-b) (-c) := by
    simp only [point,ray,Complex.ofReal_neg]; ring
  simp only [four,atom,raw,to_symbol,he,hc,hs,ht,neg_neg]
  ring

def root (N : ℕ) := Complex.exp (2*π*Complex.I/N)
def step (N i : ℕ) : ℝ := π*i/N
def mesh (N i j k : ℕ) : Space := !₂[step N i,step N j,step N k]

lemma stepZ (a : ℝ) (N i : ℕ) :
    phaseZ (a+step N i+step N i) = phaseZ a * root N ^ i ∧
    phaseZ (-(a+step N i+step N i)) = phaseZ (-a) * (root N)⁻¹ ^ i := by
  unfold phaseZ root step
  constructor
  · rw [← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← Complex.exp_neg,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1; push_cast;ring

variable {N m : ℕ}

lemma mesh_raw (hN : 2*m < N) (u : ℝ) (v : Space) :
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
      raw u m (v+mesh N i j k+mesh N i j k)) = (N:ℝ)^3 * val m (4*u^4) ∧
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
      raw u m (-(v+mesh N i j k+mesh N i j k))) = (N:ℝ)^3 * val m (4*u^4) := by
  have ho : IsPrimitiveRoot (root N) N := Complex.isPrimitiveRoot_exp _ (by omega)
  have he (a : ℝ) : phaseZ a ≠ 0 := Complex.exp_ne_zero _
  have aux {w : ℂ} (hw : IsPrimitiveRoot w N) (a b c : ℝ) := congrArg Complex.re
    (translated hw hN (ray_pow u) _ _ _ (he a) (he b) (he c))
  have p := aux ho (v 0) (v 1) (v 2)
  have q := aux ho.inv (-v 0) (-v 1) (-v 2)
  have hr : ((N:ℂ)^3 * (val m (4*u^4):ℂ)).re = (N:ℝ)^3 * val m (4*u^4) := by
    exact (congrArg Complex.re (show (N:ℂ)^3 * (val m (4*u^4):ℂ) = ((↑((N:ℝ)^3 * val m (4*u^4))):ℂ) by push_cast;rfl))
  simp only [quad,Complex.re_sum,hr] at p q
  have hp (a : ℝ) (i : ℕ) := (stepZ a N i).1
  have hq (a : ℝ) (i : ℕ) := (stepZ a N i).2
  constructor
  · convert p using 1
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    simp [raw,mesh,hp]
  convert q using 1
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  change (signal (ray u) (phaseZ (-(v 0+step N i+step N i)))
    (phaseZ (-(v 1+step N j+step N j))) (phaseZ (-(v 2+step N k+step N k))) ^ m).re = _
  rw [hq,hq,hq]

lemma mesh_average (hN : 2*m < N) (u : ℝ) (v : Space) :
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
      four u m (v+mesh N i j k+mesh N i j k)) = 4*(N:ℝ)^3*val m (4*u^4) := by
  simp only [four_raw,sum_add_distrib,(mesh_raw hN u v).1,(mesh_raw hN u v).2,
    (mesh_raw hN (-u) v).1,(mesh_raw hN (-u) v).2]
  rw [show (-u)^4=u^4 by ring];ring

lemma mesh_range {i j k : ℕ} (hi : i ∈ range N) (hj : j ∈ range N) (hk : k ∈ range N)
    (l : Fin 3) : 0 ≤ mesh N i j k l ∧ mesh N i j k l ≤ π := by
  have he (a : ℕ) (h : a ∈ range N) : 0 ≤ step N a ∧ step N a ≤ π := by
    have hh := mem_range.mp h
    have hn : 0 < N := by omega
    unfold step
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hh.le) pi_pos.le)⟩
  fin_cases l
  · exact he i hi
  · exact he j hj
  exact he k hk

theorem cube_average (u : ℝ) (m : ℕ) :
    (∫ v in box, four u m v) = 4*π^3*val m (4*u^4) := by
  let N := 2*m+1
  have hN : 2*m < N := by omega
  let f (i j k : ℕ) (v : Space) := four u m (v+mesh N i j k+mesh N i j k)
  have hf (i j k : ℕ) : IntegrableOn (f i j k) box :=
    box_integrable ((four_cont u m).comp (by fun_prop : Continuous (fun v => v+mesh N i j k+mesh N i j k)))
  have he (i j k : ℕ) (hi : i ∈ range N) (hj : j ∈ range N) (hk : k ∈ range N) :
      (∫ v in box, f i j k v) = ∫ v in box, four u m v := by
    have H := mesh_range hi hj hk
    have hp := four_per u m
    have hh := hp.three (box_integrable (four_cont u m)) _ H
    exact (((hp.translate _).three hh.1 _ H).2.trans hh.2)
  have hh (i j : ℕ) (hi : i ∈ range N) (hj : j ∈ range N) :
      (∫ v in box, ∑ k ∈ range N, f i j k v) = N * ∫ v in box, four u m v := by
    rw [integral_finsetSum _ (fun k _ => hf i j k)]
    rw [sum_congr rfl (fun k hk => he i j k hi hj hk)]
    simp
  have hs (i : ℕ) (hi : i ∈ range N) :
      (∫ v in box, ∑ j ∈ range N, ∑ k ∈ range N, f i j k v) =
        N * (N * ∫ v in box, four u m v) := by
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hf i j k))]
    rw [sum_congr rfl (fun j hj => hh i j hi hj)]
    simp
  have ha : (∫ v in box, ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, f i j k v) =
      N * (N * (N * ∫ v in box, four u m v)) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => integrable_finsetSum _ (fun k _ => hf i j k)))]
    rw [sum_congr rfl hs];simp
  unfold f at ha
  simp_rw [mesh_average hN] at ha
  rw [setIntegral_const,real_box,smul_eq_mul] at ha
  apply mul_left_cancel₀ (show (N:ℝ)^3 ≠ 0 by
    have hn : 0 < N := by omega
    positivity)
  linarith only [ha]

end
end BalancedArrays.U24.Shell
