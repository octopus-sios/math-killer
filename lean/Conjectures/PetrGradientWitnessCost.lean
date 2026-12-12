import Conjectures.PetrGradientPrice

namespace PetrTemperateIntersecting.Gradient
open Finset
open PetrTemperateIntersecting.Slice

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {k : ℕ} {F : Finset (Finset α)} {S : Finset α}

theorem weight_le (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hS : S ∈ level F (k-1)) :
    r k*(witnessWeight (level F (k-1)) S : ℚ) ≤ H k - uniques F k S := by
  have hh := witnessWeight_faces hk hn hS
  have hs : (singleFaces F k S).card ≤ (k+1).choose 2 := by
    have hu : singleFaces F k S ⊆
        ((univ : Finset α).powersetCard (k+1)).filter (S ⊆ ·) := by
      intro Y hy
      obtain ⟨hl,hs,_⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ Y,(mem_filter.mp hl).2⟩,hs⟩
    have hc : S.card = k-1 := (mem_filter.mp hS).2
    exact (card_le_card hu).trans_eq (by
      rw [above_count (subset_univ S) (by omega),hc,card_univ,hn,
        show 2*k-(k-1)=k+1 by omega,show k+1-(k-1)=2 by omega])
  have he := (Nat.cast_le (α := ℚ)).mpr hh
  rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,Nat.cast_sub hs] at he
  exact he

theorem discount_weight (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) :
    r k * (∑ S ∈ level F (k-1), (witnessWeight (level F (k-1)) S : ℚ)) / H k ≤
      20*(1/(k:ℚ))*((freeHit F k).card+(emptyFaces F k).card : ℚ) +
      12*(L₂ F k / (k:ℚ)^2) := by
  have h := witnessWeight_total hk hn hi
  have he : N k (k+1) - (level (paired F) (k+1)).card = ((freeFaces F k).card:ℚ) := by
    have hs : level (paired F) (k+1) ⊆ (univ : Finset α).powersetCard (k+1) :=
      level_sub (fun A _ => subset_univ A) _
    have hm : freeFaces F k =
        (univ : Finset α).powersetCard (k+1) \ level (paired F) (k+1) := by
      ext Y
      simp only [mem_sdiff,mem_freeFaces,level,mem_filter,mem_paired,mem_powersetCard,
        subset_univ,true_and]
      tauto
    rw [hm,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),card_powersetCard,card_univ,hn,N]
  rw [he] at h
  change _ ≤ 10*((freeFaces F k).card:ℚ) + 6*L₂ F k/k at h
  have hr := rp hk
  have hh := Hp hk
  have hkp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have he' : r k/H k ≤ 2/(k:ℚ) := by
    rw [div_le_div_iff₀ hh hkp]
    unfold r
    linarith only [Heq k,hkp]
  rw [← Nat.cast_add,emptyFaces_card]
  let w := ∑ S ∈ level F (k-1), (witnessWeight (level F (k-1)) S : ℚ)
  have hw : 0 ≤ w := sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    _ = r k/H k*w := by unfold w; ring
    _ ≤ 2/(k:ℚ)*w := mul_le_mul_of_nonneg_right he' hw
    _ ≤ 2/(k:ℚ)*(10*((freeFaces F k).card:ℚ)+6*L₂ F k/k) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp; ring

theorem Hdiv (hk : 100 ≤ k) {s : ℚ} (hs : 0 ≤ s) :
    s/H k ≤ 2*(s/(k:ℚ)^2) := by
  have hh := Hp hk
  have hkp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  field_simp
  linarith only [congrArg (fun y : ℚ => s*y) (Heq k),mul_nonneg hs hkp.le]

theorem rdiv (hk : 100 ≤ k) {e : ℚ} (he : 0 ≤ e) :
    e/r k ≤ 21/10*(1/(k:ℚ))*e := by
  have hr := rp hk
  have hkp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  field_simp
  unfold r
  linarith only [mul_le_mul_of_nonneg_right (show (100:ℚ) ≤ k by exact_mod_cast hk) he,he]

theorem witness_est (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F)
    {τ : Finset α → ℚ} (ht : ∀ T, 0 ≤ τ T ∧ τ T ≤ 1)
    (hs : ∀ T, 0 < τ T → ∀ X ⊆ T, X.card = k+1 → (∃ A ∈ F, A ⊆ X) → X ∈ F)
    {W : ℚ} (hw : (∑ X ∈ level F (k+1), load τ Xᶜ) = r k * W) :
    witnessMass F k τ ≤
      lam k * (lowFree F k / H k + 2*(L₂ F k / (k:ℚ)^2) + W +
        21/10*(1/(k:ℚ))*(emptyFaces F k).card) +
      (6*(1/(k:ℚ)))*(20*(1/(k:ℚ))*((freeHit F k).card+(emptyFaces F k).card : ℚ) +
        12*(L₂ F k / (k:ℚ)^2)) := by
  have hr := rp hk
  have hh := Hp hk
  have hl := lam_bounds hk
  have hx (S : Finset α) (hS : S ∈ level F (k-1)) :
      forcedPrice F k τ S ≤
        lam k * ((H k - uniques F k S) / H k + uniques F k S*load τ S/(r k*H k)) +
        (1-lam k)*r k*(witnessWeight (level F (k-1)) S : ℚ)/H k := by
    have ha := load_bounds hk ht (mem_filter.mp hS).2
    exact forced_account ha.1 ha.2 hr hh (Nat.cast_nonneg _) (weight_le hk hn hS) hl.1 hl.2
  have hb := sum_le_sum hx
  have sumdiv (B : Finset (Finset α)) (f : Finset α → ℚ) (d : ℚ) :
      (∑ x ∈ B, f x / d) = (∑ x ∈ B, f x)/d := by simp only [div_eq_mul_inv,sum_mul]
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sumdiv,sumdiv,sumdiv,← mul_sum] at hb
  have hmany : (∑ S ∈ level F (k-1), (H k - uniques F k S)) =
      lowFree F k + L₂ F k := other_cost (by omega) hn hi
  rw [hmany] at hb
  have hsingle := single_cost (by omega) hn (fun T => (ht T).1) (fun T => (ht T).2) hs
  rw [hw] at hsingle
  have hsmall : (∑ S ∈ level F (k-1), uniques F k S * load τ S)/(r k*H k) ≤
      W + (emptyFaces F k).card/r k := by
    refine le_trans (div_le_div_of_nonneg_right hsingle (mul_pos hr hh).le) ?_
    change H k * (r k*W+(emptyFaces F k).card)/(r k * H k) ≤ _
    exact le_of_eq (by field_simp)
  refine hb.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hl.1) ?_)
  · rw [add_div]
    linarith only [hsmall,Hdiv hk (show 0 ≤ L₂ F k from deepL₂_nonneg F k),
      rdiv hk (Nat.cast_nonneg (α := ℚ) (emptyFaces F k).card),
      show deepL₂ F k = L₂ F k from rfl]
  · rw [mul_assoc, mul_div_assoc, show 1 - lam k = 6*(1/(k:ℚ)) by unfold lam; ring]
    exact mul_le_mul_of_nonneg_left (discount_weight hk hn hi) (by positivity)

end PetrTemperateIntersecting.Gradient
