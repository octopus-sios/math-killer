import Conjectures.PetrGradientWitnessCost

namespace PetrTemperateIntersecting.Gradient
open Finset
open PetrTemperateIntersecting.Slice

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {k : ℕ} {F : Finset (Finset α)}

theorem ratio_upper (hk : 100 ≤ k) :
    N k (k+3) / N k (k+1) ≤ lam k := by
  have hp := N_pos (k := k) (j := k+1) (by omega)
  have he : (100:ℚ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℚ) < k := by linarith
  have h₁ := N_step (k := k) (j := k+1) (by omega)
  have h₂ := N_step (k := k) (j := k+2) (by omega)
  push_cast at h₁ h₂
  calc
    _ = ((k:ℚ)-1)*(k-2)/((k+2)*(k+3)) := by
      field_simp
      linarith only [congrArg (fun x : ℚ => x * (k-2)) h₁,
        congrArg (fun x : ℚ => x * (k+2)) h₂]
    _ ≤ _ := by
      unfold lam
      field_simp
      nlinarith only [he]

theorem ratio_lower (hk : 100 ≤ k) :
    (2 * N k (k+2) - N k k) / N k (k+1) ≤ lam k := by
  have hp := N_pos (k := k) (j := k+1) (by omega)
  have he : (100:ℚ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℚ) < k := by linarith
  have h₁ := N_step (k := k) (j := k) (by omega)
  have h₂ := N_step (k := k) (j := k+1) (by omega)
  push_cast at h₁ h₂
  calc
    _ = 2*((k:ℚ)-1)/(k+2)-(k+1)/k := by
      field_simp
      linarith only [congrArg (fun x : ℚ => x * (k+2)) h₁,
        congrArg (fun x : ℚ => x * k) h₂]
    _ ≤ _ := by
      unfold lam
      field_simp
      linarith only [he]

theorem rate_eq (hk : 100 ≤ k) : rate k = 2/H k := by
  have hh := Hp hk
  have hkp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold rate
  field_simp
  linarith only [Heq k]

def Q (F : Finset (Finset α)) (k : ℕ) :=
  (∑ Z ∈ freeHit F k, capacity F k Z) / H k

theorem capacity_budget (hk : 100 ≤ k) (hi : Intersecting F) :
    deepL F k + Q F k + lowFree F k / H k ≤ (freeHit F k).card := by
  unfold deepL Q lowFree H
  rw [← add_div,← add_div,div_le_iff₀ (show (0:ℚ) < (k+1).choose 2 from Hp hk),
    add_comm _ (∑ Z ∈ freeHit F k, capacity F k Z)]
  exact capacity_total hi hk

theorem capacity_budget' (hk : 100 ≤ k) (F : Finset (Finset α)) :
    Q F k ≤ 51/100*((freeHit F k).card+(emptyFaces F k).card:ℚ) := by
  rw [Q,← Nat.cast_add,emptyFaces_card,div_le_iff₀ (Hp hk)]
  exact capacity_total_small F hk

theorem tau_supported (hk : 100 ≤ k) (hf : Filled F) {g : Finset α → ℚ}
    (hs : ∀ A, 0 < g A → ∃ B ∈ F, k+3 ≤ B.card ∧ A ⊆ B) :
    ∀ T, 0 < tau k g T → ∀ X ⊆ T, X.card = k+1 → (∃ A ∈ F, A ⊆ X) → X ∈ F := by
  rintro T ht X hxt _ ⟨A,hA,hax⟩
  unfold tau at ht
  split at ht
  · obtain ⟨B,hB,_,htb⟩ := highTau_support (by omega) hs ht
    exact hf B hB A hA X hax (hxt.trans htb)
  · exact (lt_irrefl _ ht).elim

theorem scaled_low (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    (ht : Temperate F) (hf : Filled F) :
    1000*(L₂ F k / (k:ℚ)^2) ≤ V k (virtualLayer F k) / (k:ℚ)^2 := by
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  apply many_low_of_closure hk hn (virtual_sub F k) ht
  · intro R hR A hA hs
    exact mem_virtualLayer.mpr ⟨(mem_powersetCard.mp hA).2,R,(mem_filter.mp hR).1,hs⟩
  · intro Y hY A hA hs
    exact middle_inside hf (mem_filter.mp hY).1 hA hs

theorem load_nonneg {τ : Finset α → ℚ} (ht : ∀ T, 0 ≤ τ T ∧ τ T ≤ 1)
    (U : Finset (Finset α)) : 0 ≤ ∑ X ∈ U, load τ Xᶜ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (ht _).1

theorem highU_nonneg (hk : 100 ≤ k) {g : Finset α → ℚ}
    (hτ : ∀ T, 0 ≤ tau k g T ∧ tau k g T ≤ 1) :
    0 ≤ highU k g := by
  by_contra! h
  have hbad := mul_neg_of_pos_of_neg (rp hk) h
  rw [r,← high_load_U (k := k) (by omega)] at hbad
  exact (load_nonneg hτ _).not_gt hbad

theorem highW_nonneg (hk : 100 ≤ k) (F : Finset (Finset α)) {g : Finset α → ℚ}
    (hτ : ∀ T, 0 ≤ tau k g T ∧ tau k g T ≤ 1) :
    0 ≤ highW k F g := by
  by_contra! h
  have hbad := mul_neg_of_pos_of_neg (rp hk) h
  rw [r,← high_load_W (k := k) (by omega)] at hbad
  exact (load_nonneg hτ _).not_gt hbad

/- The selected, empty and forced complementary faces can be charged
simultaneously. The unused virtual k-sets are paid for later. -/
set_option maxHeartbeats 1000000 in
theorem total_budget (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (ht : Temperate F) (hf : Filled F)
    {g : Finset α → ℚ} (hτ : ∀ T, 0 ≤ tau k g T ∧ tau k g T ≤ 1)
    (hs : ∀ A, 0 < g A → ∃ B ∈ F, k+3 ≤ B.card ∧ A ⊆ B) :
    lam k*highU k g - 2*highW k F g + linearPrice F k (tau k g) / H k +
      Q F k + 94/100*(V k (virtualLayer F k)/(k:ℚ)^2) + lam k*deepL F k +
      21/10*(1/(k:ℚ))*(freeHit F k).card + 4*(L₂ F k / (k:ℚ)^2) ≤
        (freeFaces F k).card + 99/100*(V k (virtualLayer F k)/(k:ℚ)^2) := by
  have hk' : 100 ≤ k := by omega
  have hkp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx : 1/(k:ℚ) ≤ 1/1000 := by
    field_simp
    linarith only [show (1000:ℚ) ≤ k by exact_mod_cast (show 1000 ≤ k by omega)]
  have he : ((freeHit F k).card:ℚ) + (emptyFaces F k).card = (freeFaces F k).card := by
    rw [← Nat.cast_add,emptyFaces_card]
  have hw := high_load_W (by omega : 3 ≤ k) F g
  have hu := high_load_U (by omega : 3 ≤ k) g
  have hs' := tau_supported hk' hf hs
  have hm := witness_est hk' hn hi hτ hs' hw
  have hp := price_total_bound hk' hn hi hτ hs' hu hw
  have hb := static_account (x := 1/(k:ℚ)) (f := lam k * (emptyFaces F k).card)
    (by positivity) hx
    (div_nonneg (V_nonneg _ _) (sq_nonneg _))
    (div_nonneg (show 0 ≤ L₂ F k from deepL₂_nonneg F k) (sq_nonneg _))
    (scaled_low hk hn ht hf)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (highW_nonneg hk' F hτ)
    (capacity_budget hk' hi) le_rfl hm le_rfl (capacity_budget' hk' F)
  unfold lam at hp ⊢
  simp only [lam] at hb
  linarith only [he,hp,hb]

theorem paid_low (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (ht : Temperate F) (hf : Filled F) :
    ((low F (k-1)).card : ℚ) - (virtualGap F k).card ≤
      lam k*deepL F k + 21/10*(1/(k:ℚ))*(freeHit F k).card + 4*(L₂ F k / (k:ℚ)^2) := by
  have hb := deep_bound hk hn hi ht hf
  have he := mul_le_mul_of_nonneg_right (ratio_lower hk) (deepL_nonneg F k)
  have hh := Hdiv hk (deepL₂_nonneg F k)
  change _ ≤ _ + _ + 4*(deepL₂ F k / (k:ℚ)^2)
  unfold H at hh
  simp only [div_eq_mul_inv] at hb he hh ⊢
  linarith only [hb,he,hh]

theorem paid_linear (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (ht : Temperate F) (hf : Filled F)
    {g : Finset α → ℚ} (hτ : ∀ T, 0 ≤ tau k g T ∧ tau k g T ≤ 1) :
    (∑ T ∈ level F (k+2), (1 - highTau k g T) * (rate k * shadowCount (virtualLayer F k) T)) ≤
      linearPrice F k (tau k g)/H k + Q F k + 94/100*(V k (virtualLayer F k)/(k:ℚ)^2) := by
  have hk' : 100 ≤ k := by omega
  have h := div_le_div_of_nonneg_right (linear_loss hk hn hi ht hf hτ) (Hp hk').le
  have he :
      (∑ T ∈ level F (k+2), (1 - highTau k g T) * (rate k * shadowCount (virtualLayer F k) T)) =
      (∑ T ∈ level F (k+2), (1 - tau k g T) * (2 * shadowCount (virtualLayer F k) T)) / H k := by
    rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro T hT
    rw [tau,ite_eq_left (mem_filter.mp hT).2,rate_eq hk']
    ring
  rw [he]
  refine h.trans ?_
  have hd := Hdiv hk' (V_nonneg k (virtualLayer F k))
  unfold linearPrice Q r
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hd]

set_option maxHeartbeats 1000000 in
theorem filled_bound (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (ht : Temperate F) (hf : Filled F) :
    F.card ≤ target k := by
  have hk' : 100 ≤ k := by omega
  have hd := virtual_sub F k
  obtain ⟨g,hg,hs,hC⟩ := high_layer hn (by omega) ht hd
    (fun A hA _ K hK hKA => middle_inside hf hA hK hKA)
  have hτ := tau_bounds hn (by omega) hg
  have hb := total_budget hk hn hi ht hf hτ hs
  have hc := paid_linear hk hn hi ht hf hτ
  have hlu := mul_le_mul_of_nonneg_right (ratio_upper hk') (highU_nonneg hk' hτ)
  have hl := paid_low hk' hn hi ht hf
  have ha := gradient_bound (by omega) hn hd (virtual_cap hi hn)
  have ht' := family_account hk' hn hi
  change ((virtualLayer F k).card : ℚ) +
      (∑ T ∈ univ.powersetCard (k+2), (1 - rate k / 2 * shadowCount (virtualLayer F k) T)^2)
      ≤ (target k:ℚ) - N k (k+1) - 99/100 * V k (virtualLayer F k) / k^2 at ha
  rw [mul_div_assoc] at ha
  apply (Nat.cast_le (α := ℚ)).mp
  linarith only [ha,hb,hc,hC,hlu,hl,ht']

end PetrTemperateIntersecting.Gradient

namespace PetrTemperateIntersecting

/-- Petr–Turek Conjecture 1.7 for all sufficiently large k. There is no
restriction on the ranks of the members. -/
theorem unrestricted_large {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    {F : Finset (Finset α)} (hi : Intersecting F) (ht : Temperate F) :
    F.card ≤ target k := by
  obtain ⟨G,he,hgi,hgt,hgf⟩ := exists_filled hi ht
  rw [← he]
  exact Gradient.filled_bound hk hn hgi hgt hgf

/-- The unrestricted maximum, including attainment. -/
theorem unrestricted_large_exact (k : ℕ) (hk : 10^18 ≤ k) :
    (∀ F : Finset (Finset (Fin (2*k))), Intersecting F → Temperate F →
      F.card ≤ (2*k).choose k / 2 + (2*k).choose (k+1) + (2*k-1).choose (k+2)) ∧
    (∃ F : Finset (Finset (Fin (2*k))), Intersecting F ∧ Temperate F ∧
      F.card = (2*k).choose k / 2 + (2*k).choose (k+1) + (2*k-1).choose (k+2)) := by
  exact ⟨fun _ hi ht => unrestricted_large hk (by simp) hi ht,
    lightning_lower_bound k (by omega)⟩

end PetrTemperateIntersecting
