import Conjectures.ManickamMiklosSinghi.Odds

/-! Ten two-ideal tests for the final bias band in dimension seven. -/

namespace ManickamMiklosSinghi.Small
open Finset Ideals
noncomputable section

theorem scalar (a b c d e t r : ℝ) (ht : 0 < t) (hr : t ≤ r)
    (hb : 15 ≤ b) (hc : 20 ≤ c) (hd : 15 ≤ d) (he : 6 ≤ e)
    (hl : 0 ≤ a-6+2*t*(b-15))
    (h : 0 < -1+(a-6)*t+(b-15)*t^2+(c-20)*t^3+(d-15)*t^4+(e-6)*t^5) :
    r*(1+r)^6 < a*r^2+b*r^3+c*r^4+d*r^5+e*r^6+r^7 := by
  have hh : 0 < -1+(a-6)*r+(b-15)*r^2+(c-20)*r^3+(d-15)*r^4+(e-6)*r^5 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hr) hl
    have h2 := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (r-t))
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hr 3) (sub_nonneg.mpr hc)
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hr 4) (sub_nonneg.mpr hd)
    have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hr 5) (sub_nonneg.mpr he)
    linear_combination h + h1 + h2 + h3 + h4 + h5
  have heq : a*r^2+b*r^3+c*r^4+d*r^5+e*r^6+r^7 - r*(1+r)^6 =
      r*(-1+(a-6)*r+(b-15)*r^2+(c-20)*r^3+(d-15)*r^4+(e-6)*r^5) := by ring
  apply sub_pos.mp
  rw [heq]
  exact mul_pos (ht.trans_le hr) hh

structure Test (x : ℕ → ℝ) (p r : ℝ) : Prop where
  ord : Ordered 7 x
  lo : 1/3 ≤ r
  low : poly 7 (fun j => (winners 7 x p j).card) r ≤ r*(1+r)^6

theorem cut {x p r} (h : Test x p r) (l u : List ℕ)
    (hl : ∀ i ∈ l,i ≤ 7) (hu : ∀ i ∈ u,i ≤ 7) (a b c d e : ℕ)
    (hc : (List.range 8).map (unionCount 7 l u) = [0,0,a,b,c,d,e,1])
    (hs : r*(1+r)^6 < a*r^2+b*r^3+c*r^4+d*r^5+e*r^6+r^7)
    (hw : p < value x l) : value x u ≤ p := by
  by_contra! hv
  have he : poly 7 (unionCount 7 l u) r = a*r^2+b*r^3+c*r^4+d*r^5+e*r^6+r^7 := by
    change [unionCount 7 l u 0,unionCount 7 l u 1,unionCount 7 l u 2,
      unionCount 7 l u 3,unionCount 7 l u 4,unionCount 7 l u 5,unionCount 7 l u 6,
      unionCount 7 l u 7] = _ at hc
    simp only [List.cons.injEq] at hc
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,_⟩ := hc
    norm_num [poly,sum_range_succ,h0,h1,h2,h3,h4,h5,h6,h7]
  have hh := poly_bound h.ord l u hl hu hw hv (by linarith [h.lo] : 0 ≤ r)
  rw [he] at hh
  exact hs.not_ge (hh.trans h.low)

variable {x : ℕ → ℝ} {p r : ℝ} (h : Test x p r)
include h
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem cut23_23 (hp : p < x 3 + x 2) : x 3 + x 2 ≤ p := by
  have hs := scalar 6 22 31 21 7 (1/3) r (by norm_num) h.lo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cut h [4,3] [4,3] (by simp) (by simp) 6 22 31 21 7
    (by decide +kernel) (by simpa using hs) (by norm_num [value]; linarith)
  norm_num [value] at hc
  linarith

theorem cut13_04 (hp : p < x 3 + x 1) : x 4 + x 0 ≤ p := by
  have hs := scalar 6 21 29 20 7 (1/3) r (by norm_num) h.lo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cut h [4,2] [5,1] (by simp) (by simp) 6 21 29 20 7
    (by decide +kernel) (by simpa using hs) (by norm_num [value]; linarith)
  norm_num [value] at hc
  linarith

theorem cut13_156 (hp : p < x 3 + x 1) : x 6 + x 5 + x 1 ≤ p := by
  have hs := scalar 5 25 30 20 7 (1/3) r (by norm_num) h.lo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cut h [4,2] [7,6,2] (by simp) (by simp) 5 25 30 20 7
    (by decide +kernel) (by simpa using hs) (by norm_num [value]; linarith)
  norm_num [value] at hc
  linarith

theorem cut06_145 (hp : p < x 6 + x 0) : x 5 + x 4 + x 1 ≤ p := by
  have hs := scalar 6 21 30 20 7 (1/3) r (by norm_num) h.lo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cut h [7,1] [6,5,2] (by simp) (by simp) 6 21 30 20 7
    (by decide +kernel) (by simpa using hs) (by norm_num [value]; linarith)
  norm_num [value] at hc
  linarith

theorem cut06_235 (hp : p < x 6 + x 0) : x 5 + x 3 + x 2 ≤ p := by
  have hs := scalar 6 22 32 21 7 (1/3) r (by norm_num) h.lo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cut h [7,1] [6,4,3] (by simp) (by simp) 6 22 32 21 7
    (by decide +kernel) (by simpa using hs) (by norm_num [value]; linarith)
  norm_num [value] at hc
  linarith

theorem cut05_245 (hp : p < x 5 + x 0) : x 5 + x 4 + x 2 ≤ p := by
  have hs := scalar 5 24 34 21 7 (1/3) r (by norm_num) h.lo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cut h [6,1] [6,5,3] (by simp) (by simp) 5 24 34 21 7
    (by decide +kernel) (by simpa using hs) (by norm_num [value]; linarith)
  norm_num [value] at hc
  linarith

theorem cut12_246 (hp : p < x 2 + x 1) : x 6 + x 4 + x 2 ≤ p := by
  have hs := scalar 3 28 34 21 7 (1/3) r (by norm_num) h.lo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cut h [3,2] [7,5,3] (by simp) (by simp) 3 28 34 21 7
    (by decide +kernel) (by simpa using hs) (by norm_num [value]; linarith)
  norm_num [value] at hc
  linarith

theorem cut03_246 (hp : p < x 3 + x 0) : x 6 + x 4 + x 2 ≤ p := by
  have hs := scalar 3 28 34 21 7 (1/3) r (by norm_num) h.lo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cut h [4,1] [7,5,3] (by simp) (by simp) 3 28 34 21 7
    (by decide +kernel) (by simpa using hs) (by norm_num [value]; linarith)
  norm_num [value] at hc
  linarith

theorem cut01_356 (hp : p < x 1 + x 0) : x 6 + x 5 + x 3 ≤ p := by
  have hs := scalar 1 34 35 21 7 (1/3) r (by norm_num) h.lo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cut h [2,1] [7,6,4] (by simp) (by simp) 1 34 35 21 7
    (by decide +kernel) (by simpa using hs) (by norm_num [value]; linarith)
  norm_num [value] at hc
  linarith

theorem cut456_456 (hr : 9/26 ≤ r) (hp : p < x 6 + x 5 + x 4) : x 6 + x 5 + x 4 ≤ p := by
  have hs := scalar 0 35 35 21 7 (9/26) r (by norm_num) hr
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := cut h [7,6,5] [7,6,5] (by simp) (by simp) 0 35 35 21 7
    (by decide +kernel) (by simpa using hs) (by norm_num [value]; linarith)
  norm_num [value] at hc
  linarith

end
end ManickamMiklosSinghi.Small
