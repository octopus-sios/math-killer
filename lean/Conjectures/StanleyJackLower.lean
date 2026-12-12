import Conjectures.StanleyJackHooks

/-! Lower hooks by row differences. The same initial-segment
telescoping used for the norm now tracks just the lower hooks. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

def Lcorr (r k : ℕ) := lin r k / lin r (k+1)
def Lrow (p : Rows N) (i : Fin N) := ∏ r ∈ range (p i), lin r (i.val+1)
def Lpair (p : Rows N) (i j : Fin N) :=
  ∏ r ∈ range (p j - p i), Lcorr r (j.val-i.val)

private theorem consecutive (p : Rows N) (hp : Monotone p) (j : Fin N) (c : ℕ) :
    (miss p j c).image Fin.val = range (miss p j c).card := by
  apply eq_of_subset_of_card_le _ (by rw [card_range,card_image_of_injective _ Fin.val_injective])
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  rw [mem_range, ← below_card]
  apply card_lt_card
  constructor
  · intro l hl
    have h := (mem_filter.mp hl).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_trans h
      (mem_filter.mp (mem_filter.mp ht).1).2⟩,(hp h.le).trans (mem_filter.mp ht).2⟩
  · exact fun he => lt_irrefl t (mem_filter.mp (he ht)).2

private theorem Ltel (r j n : ℕ) (h : n ≤ j) :
    lin r (j+1) * (∏ i ∈ range n, Lcorr r (j-i)) = lin r (j-n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ih (by omega), Lcorr,
      mul_comm, div_mul_cancel₀ _ (lin_ne r (j-n+1) (by omega)), show j-n = j-(n+1)+1 by omega]

private theorem lower_cell (p : Rows N) (hp : Monotone p) (j : Fin N) (c r : ℕ) :
    lin r (leg p j c + 1) =
      lin r (j.val+1) * ∏ i ∈ miss p j c, Lcorr r (j.val-i.val) := by
  have he := Ltel r j.val (miss p j c).card (by have := miss_leg p j c; omega)
  rw [← consecutive p hp, prod_image Fin.val_injective.injOn,
    show j.val - (miss p j c).card = leg p j c by have := miss_leg p j c; omega] at he
  exact he.symm

private theorem lower_row (p : Rows N) (hp : Monotone p) (j : Fin N) :
    (∏ r ∈ range (p j), lin r (leg p j (p j-1-r)+1)) =
      Lrow p j * (∏ i, if i < j then Lpair p i j else 1) := by
  simp_rw [lower_cell p hp]
  rw [prod_mul_distrib]
  unfold Lrow
  congr 1
  simp only [miss, prod_filter]
  rw [prod_comm, ← prod_filter]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  unfold Lpair
  refine prod_congr ?_ fun _ _ => rfl
  ext r
  simp only [mem_filter,mem_range]
  omega

theorem H_split (p : Rows N) (hp : Monotone p) :
    H p = (∏ i, Lrow p i) * tri (Lpair p) := by
  unfold H tri
  simp_rw [lower_row p hp]
  rw [prod_mul_distrib, prod_comm (f := fun i j => if i < j then Lpair p i j else 1)]

theorem Lright (r d : ℕ) (hd : 0 < d) :
    f α (α-1) (lin (r+1) d) * Lcorr r d = 1-1/lin (r+1) d := by
  have h₁ := lin_ne (r+1) d (by omega)
  have h₂ := lin_ne r d (by omega)
  have h₃ := lin_ne r (d+1) (by omega)
  unfold f Lcorr
  rw [show lin (r+1) d-α = lin r d by unfold lin; push_cast; ring]
  field_simp
  unfold lin
  push_cast
  ring

theorem Lleft (r d : ℕ) (hd : 0 < d) :
    Lcorr r d * (1-1/(-lin r d)) = 1 := by
  have h₂ := lin_ne r d (by omega)
  have h₃ := lin_ne r (d+1) (by omega)
  unfold Lcorr
  rw [div_neg_eq_neg_div]
  field_simp
  unfold lin
  push_cast
  ring

end
end StanleyJackNearPieri.Exchange
