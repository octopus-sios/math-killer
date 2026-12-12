import Conjectures.PetrTemperateGradient

namespace PetrTemperateIntersecting.Weighted
open Finset
open PetrTemperateIntersecting.Slice
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    {D F : Finset (Finset α)} {Y : Finset α}

private theorem budget (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    (hy : Y.card = k+1) {z m a c : ℚ}
    (hp : ((present D Y).card:ℚ) = z) (hm : ((absent D Y).card:ℚ) = m)
    (hcn : 0 ≤ c)
    (hedge : ∀ x y : ℚ, a ≤ (1+x-y)^2 + c*(z*x^2 + m*y^2)) :
    (a-c)*z*m ≤ faceGrad k D Y := by
  subst z m
  let P := present D Y
  let M := absent D Y
  let b := Slice.coeff k D
  have hc : (∑ x ∈ P, b x^2) + (∑ x ∈ M, b x^2) ≤ 1 := by
    rw [show (∑ x ∈ P, b x^2) + (∑ x ∈ M, b x^2) = ∑ x ∈ Y, b x^2 from
      sum_filter_add_sum_filter_not Y (fun x => Y.erase x ∈ D) _]
    exact (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (coeff_norm hk hn D)
  have h : (∑ _x ∈ P, ∑ _y ∈ M, a) ≤
      ∑ x ∈ P, ∑ y ∈ M, ((1+b x-b y)^2 +
        c*((P.card:ℚ)*b x^2 + M.card*b y^2)) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => hedge (b x) (b y)
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at h
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ c*P.card*M.card by positivity)
  unfold P M b at *
  linarith only [h,hc',faceGrad_discord hn D hy]

theorem many_low_face (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (hy : Y.card = k+1) {l : ℚ} (hl : 2 ≤ l)
    (hz : 3 ≤ shadowCount D Y) (hu : shadowCount D Y + l ≤ (k:ℚ)+1)
    (hc : 2*l ≤ (shadowCount D Y)^2) :
    240*l ≤ faceGrad k D Y := by
  let z := shadowCount D Y
  let m := (k:ℚ)+1-z
  have hsum : z+m ≥ 65537 := by
    unfold m
    linarith [show (65536:ℚ) ≤ k by exact_mod_cast hk]
  have hp := present_card hd hy
  have hm := absent_card hd hy
  have hz' : 3 ≤ z := hz
  have hm' : l ≤ m := by unfold m z; linarith
  have h0 : 0 ≤ z := by linarith
  have h1 : 0 ≤ m := by linarith
  rcases le_total z 50 with h|h
  · have hh : 100 ≤ m := by linarith
    have hes (x y : ℚ) : 40/100 ≤ (1+x-y)^2 + 23/100*(z*x^2 + m*y^2) := by
      nlinarith only [sq_nonneg (3/5+x-y),sq_nonneg (3*x+100*y),sq_nonneg x,sq_nonneg y,
        mul_le_mul_of_nonneg_right hz' (sq_nonneg x),mul_le_mul_of_nonneg_right hh (sq_nonneg y)]
    refine le_trans ?_ (budget (by omega) hn hy hp hm (by norm_num) hes)
    change 240*l ≤ (40/100-23/100)*z*m
    change 2*l ≤ z^2 at hc
    linarith only [hc,mul_le_mul_of_nonneg_left h h0,
      mul_le_mul_of_nonneg_left (show 65487 ≤ m by linarith) h0,h0]
  rcases le_total z 4000 with h'|h'
  · have hh : 1000 ≤ m := by linarith
    have hes (x y : ℚ) : 85/100 ≤ (1+x-y)^2 + 12/100*(z*x^2 + m*y^2) := by
      nlinarith only [sq_nonneg (3/20+x-y),sq_nonneg (50*x+1000*y),sq_nonneg x,sq_nonneg y,
        mul_le_mul_of_nonneg_right h (sq_nonneg x),mul_le_mul_of_nonneg_right hh (sq_nonneg y)]
    refine le_trans ?_ (budget (by omega) hn hy hp hm (by norm_num) hes)
    change 240*l ≤ (85/100-12/100)*z*m
    have h2 : 350*l ≤ z*m := by
      rcases le_total z 350 with he|he
      · change 2*l ≤ z^2 at hc
        linarith only [hc,mul_le_mul_of_nonneg_left he h0,
          mul_le_mul_of_nonneg_left (show 61537 ≤ m by linarith) h0,h0]
      · linarith only [mul_le_mul_of_nonneg_right he h1,hm']
    linarith only [h2,hl]
  · have hh : 2 ≤ m := by linarith
    have hes (x y : ℚ) : 30/100 ≤ (1+x-y)^2 + 22/100*(z*x^2 + m*y^2) := by
      nlinarith only [sq_nonneg (7/10+x-y),sq_nonneg (4000*x+2*y),sq_nonneg x,sq_nonneg y,
        mul_le_mul_of_nonneg_right h' (sq_nonneg x),mul_le_mul_of_nonneg_right hh (sq_nonneg y)]
    refine le_trans ?_ (budget (by omega) hn hy hp hm (by norm_num) hes)
    change 240*l ≤ (30/100-22/100)*z*m
    linarith only [mul_le_mul_of_nonneg_right h' h1,hm',hl]

theorem many_low_bound (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k)
    (h : ∀ Y ∈ manyLow F k, 3 ≤ shadowCount D Y ∧
      shadowCount D Y + shadowCount (level F (k-1)) Y ≤ (k:ℚ)+1 ∧
      2*shadowCount (level F (k-1)) Y ≤ (shadowCount D Y)^2) :
    240 * L₂ F k ≤ V k D := by
  have he : manyLow F k ⊆ layer α (k+1) :=
    (filter_subset _ _).trans (level_sub (fun A _ => subset_univ A) _)
  rw [L₂, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := faceGrad k D) he
    (fun Y _ _ => faceGrad_nonneg k D Y))
  apply sum_le_sum
  intro Y hy
  obtain ⟨hz,hu,hc⟩ := h Y hy
  exact many_low_face hk hn hd (mem_powersetCard.mp (he hy)).2 (mem_filter.mp hy).2 hz hu hc


/-- (B), using only the two closure properties of the virtual middle layer. -/
theorem many_low_of_closure (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (ht : Temperate F)
    (hup : ∀ R ∈ level F (k-1), ∀ A ∈ layer α k, R ⊆ A → A ∈ D)
    (hdown : ∀ Y ∈ level F (k+1), ∀ A ∈ D, A ⊆ Y → A ∈ F) :
    240 * L₂ F k ≤ V k D := by
  apply many_low_bound hk hn hd
  intro Y hy
  obtain ⟨hf,hl⟩ := mem_filter.mp hy
  have hc : Y.card = k+1 := (mem_filter.mp hf).2
  have hp := low_pairs (by omega) hup hc
  have h₁ : 2 ≤ ((level F (k-1)).filter (· ⊆ Y)).card := by
    unfold shadowCount at hl
    exact_mod_cast hl
  refine ⟨?_,face_budget (by omega) hd ht hf (hdown Y hf),?_⟩
  · rw [← present_card hd hc]
    have h : 3 ≤ (present D Y).card := by
      by_contra! h
      have hh := Nat.choose_le_choose 2 (show (present D Y).card ≤ 2 by omega)
      have := h₁.trans (hp.trans hh)
      exact (by decide : ¬2 ≤ (2:ℕ).choose 2) this
    exact_mod_cast h
  · rw [← present_card hd hc]
    unfold shadowCount
    rw [Nat.choose_two_right] at hp
    have h : 2 * ((level F (k-1)).filter (· ⊆ Y)).card ≤ (present D Y).card ^ 2 := by
      rw [sq]
      exact le_trans (by omega) (Nat.mul_le_mul_left _ (Nat.sub_le (present D Y).card 1))
    exact_mod_cast h

end PetrTemperateIntersecting.Weighted
