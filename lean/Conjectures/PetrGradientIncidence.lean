import Conjectures.PetrGradientSwap
import Conjectures.PetrHigh

/-! Face incidence forms for the high-layer dual and the witness bill. -/
namespace PetrTemperateIntersecting.Gradient
open Finset

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

omit [Fintype α] in
theorem erased_sum (T : Finset α) (hT : T.card = k+2) (f : Finset α → ℚ) :
    (∑ i ∈ T, f (T.erase i)) = ∑ X ∈ T.powersetCard (k+1), f X := by
  have hi : Set.InjOn (fun i => T.erase i) (↑T : Set α) := by
    intro i hi j hj he
    change T.erase i = T.erase j at he
    by_contra hn
    have hh : i ∈ T.erase j := mem_erase.mpr ⟨hn,hi⟩
    rw [← he] at hh
    exact notMem_erase _ _ hh
  have he : T.image (fun i => T.erase i) = T.powersetCard (k+1) := by
    apply eq_of_subset_of_card_le
    · intro X hX
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
      exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hi,hT]; omega⟩
    · rw [card_image_of_injOn hi,card_powersetCard,hT,Nat.choose_succ_self_right]
  rw [← he,sum_image hi]

theorem inserted_sum (X : Finset α) (hX : X.card = k+1) (f : Finset α → ℚ) :
    (∑ T ∈ univ.powersetCard (k+2) with X ⊆ T, f T) =
      ∑ i ∈ Xᶜ, f (insert i X) := by
  have hi : Set.InjOn (fun i => insert i X) (↑(Xᶜ) : Set α) := by
    intro i hi j hj he
    change insert i X = insert j X at he
    have hh : i ∈ insert j X := by rw [← he]; exact mem_insert_self _ _
    exact (mem_insert.mp hh).resolve_right (mem_compl.mp hi)
  have he : (Xᶜ).image (fun i => insert i X) =
      (univ.powersetCard (k+2)).filter (X ⊆ ·) := by
    apply eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨i,h,rfl⟩ := mem_image.mp hT
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_insert_of_notMem (mem_compl.mp h),hX]⟩,subset_insert _ _⟩
    · rw [card_image_of_injOn hi,above_count (subset_univ X) (by omega),card_compl,
        card_univ,hX,show k+2-(k+1) = 1 by omega,Nat.choose_one_right]
  rw [← he,sum_image hi]

theorem incidence (k : ℕ) (g f : Finset α → ℚ) :
    (∑ T ∈ univ.powersetCard (k+2), ∑ i ∈ T, g T * f (T.erase i)) =
      ∑ X ∈ univ.powersetCard (k+1), f X * load g Xᶜ := by
  calc
    _ = ∑ T ∈ univ.powersetCard (k+2), liftSum univ (k+1) f T * g T := by
      apply sum_congr rfl
      intro T hT
      rw [← mul_sum,erased_sum T (mem_powersetCard.mp hT).2, liftSum,
        below_eq (subset_univ T),mul_comm]
    _ = _ := by
      rw [lift_adj]
      apply sum_congr rfl
      intro X hX
      rw [dropSum,inserted_sum X (mem_powersetCard.mp hX).2,load,compl_compl]

theorem bill_incidence (hk : 3 ≤ k) (hn : Fintype.card α = 2*k)
    (τ f : Finset α → ℚ) :
    (∑ T ∈ univ.powersetCard (k+2), ∑ i ∈ T, (1-τ T) * f (T.erase i)) =
    ∑ X ∈ univ.powersetCard (k+1), ((k:ℚ)-1-load τ Xᶜ)*f X := by
  rw [incidence k (fun T => 1-τ T)]
  apply sum_congr rfl
  intro X hX
  have he : (Xᶜ).card = k-1 := by rw [card_compl,hn,(mem_powersetCard.mp hX).2]; omega
  unfold load
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,he,Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_one,mul_one,mul_comm]


/-- The extension by zero makes the weight a global [0,1]-valued map. -/
def tau (k : ℕ) (g : Finset α → ℚ) (T : Finset α) :=
  if T.card = k+2 then highTau k g T else 0

theorem tau_bounds (hn : Fintype.card α = 2*k) (hk : 3 ≤ k)
    {g : Finset α → ℚ} (hg : ∀ A ∈ univ.powersetCard (k+3), 0 ≤ g A ∧ g A ≤ 1) :
    ∀ T, 0 ≤ tau k g T ∧ tau k g T ≤ 1 := by
  intro T
  unfold tau
  split
  · exact highTau_bounds hn hk hg ‹_›
  · norm_num

theorem load_sum {P : Finset (Finset α)} (hp : P ⊆ univ.powersetCard (k+1))
    (g : Finset α → ℚ) :
    (∑ X ∈ P, load (tau k g) Xᶜ) =
      (∑ A ∈ univ.powersetCard (k+3), 2 * shadowCount P A * g A) / ((k:ℚ)-2) := by
  let f := fun X => if X ∈ P then (1:ℚ) else 0
  let U := (univ : Finset α)
  calc
    _ = ∑ X ∈ U.powersetCard (k+1), f X * dropSum U (k+1) (tau k g) X := by
      unfold f
      simp only [ite_mul,one_mul,zero_mul,← sum_filter]
      rw [filter_mem_eq_inter,inter_eq_right.mpr hp]
      apply sum_congr rfl
      intro X hX
      unfold U
      rw [dropSum,inserted_sum X (mem_powersetCard.mp (hp hX)).2,load,compl_compl]
    _ = (∑ T ∈ U.powersetCard (k+2), liftSum U (k+1) f T * dropSum U (k+2) g T) /
          ((k:ℚ)-2) := by
      rw [← lift_adj,div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro T hT
      rw [tau,ite_eq_left (mem_powersetCard.mp hT).2,highTau,div_eq_mul_inv,mul_assoc]
    _ = _ := by
      rw [← lift_adj]
      apply congrArg (· / ((k:ℚ)-2))
      apply sum_congr rfl
      intro A hA
      unfold f
      rw [double_lift U (k+1) P hp hA]

theorem high_load_ratio (hk : 3 ≤ k) :
    (((k:ℚ)-1) * (N k (k+1) / N k (k+3))) / (↑((k+3).choose 2) : ℚ) =
      2 / ((k:ℚ)-2) := by
  have hp := N_pos (k := k) (j := k+3) (by omega)
  have hc : (0:ℚ) < (k+3).choose 2 := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ k+3)
  have hq : (2:ℚ) < k := by exact_mod_cast (show 2 < k by omega)
  have h₁ := N_step (k := k) (j := k+1) (by omega)
  have h₂ := N_step (k := k) (j := k+2) (by omega)
  push_cast at h₁ h₂
  have hv : ((k+3).choose 2 : ℚ)*2 = ((k:ℚ)+3)*(k+2) := by
    have hm := Nat.choose_succ_right_eq (k+3) 1
    rw [Nat.choose_one_right,show k+3-1=k+2 by omega] at hm
    exact_mod_cast hm
  field_simp
  linarith only [congrArg (fun x : ℚ => x * (k-2)) h₁,
    congrArg (fun x : ℚ => x * (k+2)) h₂,congrArg (fun x : ℚ => x * N k (k+3)) hv]

theorem high_load_W (hk : 3 ≤ k) (F : Finset (Finset α)) (g : Finset α → ℚ) :
    (∑ X ∈ level F (k+1), load (tau k g) Xᶜ) = ((k:ℚ)-1) * highW k F g := by
  rw [load_sum (level_sub (fun A _ => subset_univ A) _) g, highW,← mul_assoc,mul_sum]
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro A _
  have hh := high_load_ratio hk
  simp only [div_eq_mul_inv] at hh
  linear_combination - (g A * shadowCount (level F (k+1)) A) * hh

theorem high_load_U (hk : 3 ≤ k) (g : Finset α → ℚ) :
    (∑ X ∈ univ.powersetCard (k+1), load (tau k g) Xᶜ) = ((k:ℚ)-1) * highU k g := by
  let U := (univ : Finset α)
  have hh := high_load_ratio hk
  have hc : (0:ℚ) < (k+3).choose 2 := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ k+3)
  rw [div_eq_iff hc.ne'] at hh
  rw [load_sum (k := k) (P := U.powersetCard (k+1)) (Subset.refl _) g,
    highU,← mul_assoc,hh,mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro A hA
  have he : shadowCount (U.powersetCard (k+1)) A = ((k+3).choose 2 : ℚ) := by
    rw [shadowCount,below_eq (subset_univ A),card_powersetCard,(mem_powersetCard.mp hA).2,
      Nat.choose_symm_of_eq_add (show k+3 = (k+1)+2 by omega)]
  rw [he]
  ring

end PetrTemperateIntersecting.Gradient
