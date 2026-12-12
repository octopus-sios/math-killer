import Conjectures.PetrGradientStatic
import Conjectures.PetrGradientLinear

namespace PetrTemperateIntersecting.Gradient
open Finset
open PetrTemperateIntersecting.Slice

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {k : ℕ} {F : Finset (Finset α)} {X S : Finset α}

def r (k : ℕ) := (k:ℚ)-1
def H (k : ℕ) := ((k+1).choose 2 : ℚ)
def lam (k : ℕ) := 1 - 6*(1/(k:ℚ))

theorem rp (hk : 100 ≤ k) : 0 < r k := by
  unfold r
  linarith [show (100:ℚ) ≤ k by exact_mod_cast hk]

theorem Hp (hk : 100 ≤ k) : 0 < H k := by
  unfold H
  exact_mod_cast Nat.choose_pos (show 2 ≤ k+1 by omega)

theorem Heq (k : ℕ) : H k * 2 = ((k:ℚ)+1)*k := by
  have hh := Nat.choose_succ_right_eq (k+1) 1
  rw [Nat.choose_one_right,Nat.add_sub_cancel] at hh
  unfold H
  exact_mod_cast hh

theorem lam_bounds (hk : 100 ≤ k) : 0 ≤ lam k ∧ lam k ≤ 1 := by
  have hp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold lam
  constructor
  · field_simp
    linarith [show (100:ℚ) ≤ k by exact_mod_cast hk]
  · exact sub_le_self _ (by positivity)

theorem free_scalar (hk : 100 ≤ k) {a : ℚ} (ha : a ≤ r k) :
    lam k * a / r k + (r k-a) * 2 / H k ≤ lam k := by
  have hr := rp hk
  have hh := Hp hk
  have h₁ : 2*r k ≤ lam k * H k := by
    have hl : 9/10 ≤ lam k := by
      have hp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
      unfold lam
      field_simp
      linarith [show (100:ℚ) ≤ k by exact_mod_cast hk]
    apply le_trans _ (mul_le_mul_of_nonneg_right hl hh.le)
    unfold r
    nlinarith only [Heq k,show (100:ℚ) ≤ k by exact_mod_cast hk]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha)]

theorem load_bounds (hk : 100 ≤ k) {τ : Finset α → ℚ} (ht : ∀ T, 0 ≤ τ T ∧ τ T ≤ 1)
    (hs : S.card = k-1) : 0 ≤ load τ S ∧ load τ S ≤ r k := by
  constructor
  · exact sum_nonneg fun _ _ => (ht _).1
  · have hh := sum_le_card_nsmul S (fun i => τ (insert i Sᶜ)) 1 (fun _ _ => (ht _).2)
    rw [nsmul_eq_mul,hs,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,mul_one] at hh
    exact hh

def forcedPrice (F : Finset (Finset α)) (k : ℕ) (τ : Finset α → ℚ) (S : Finset α) :=
  lam k * load τ S / r k +
    (r k-load τ S) * (witnessWeight (level F (k-1)) S : ℚ) / H k

def witnessMass (F : Finset (Finset α)) (k : ℕ) (τ : Finset α → ℚ) :=
  ∑ S ∈ level F (k-1), forcedPrice F k τ S

def linearPrice (F : Finset (Finset α)) (k : ℕ) (τ : Finset α → ℚ) :=
  ∑ X ∈ univ.powersetCard (k+1), (r k-load τ Xᶜ)*faceBill F k X

theorem price_one (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F)
    {τ : Finset α → ℚ} (ht : ∀ T, 0 ≤ τ T ∧ τ T ≤ 1)
    (hs : ∀ T, 0 < τ T → ∀ X ⊆ T, X.card = k+1 → (∃ A ∈ F, A ⊆ X) → X ∈ F)
    (hx : X.card = k+1) :
    lam k * load τ Xᶜ / r k + (r k-load τ Xᶜ)*faceBill F k X / H k ≤
      (if X ∈ level F (k+1) then lam k * load τ Xᶜ / r k else 0) +
      (if X ∈ emptyFaces F k then lam k else 0) +
      (if Xᶜ ∈ level F (k-1) then forcedPrice F k τ Xᶜ else 0) := by
  have hc : (Xᶜ).card = k-1 := by rw [card_compl,hn,hx]; omega
  by_cases h : X ∈ F
  · have hnot : Xᶜ ∉ F := fun h' => hi _ h _ h' disjoint_compl_right
    simp [faceBill,level,h,hx,hnot,mem_emptyFaces]
  by_cases h' : Xᶜ ∈ F
  · simp [faceBill,forcedPrice,level,h,h',hc,mem_emptyFaces]
  by_cases hit : ContainsMember F X
  · have hz : load τ Xᶜ = 0 := by
      apply sum_eq_zero
      intro i _
      rw [compl_compl]
      exact le_antisymm (le_of_not_gt fun hp =>
        h (hs _ hp _ (subset_insert i X) hx hit)) (ht _).1
    simp [faceBill,level,h,h',mem_emptyFaces,hit,hz]
  · simpa [faceBill,level,h,h',hx,mem_emptyFaces,hit] using
      free_scalar hk (load_bounds hk ht hc).2

theorem price_total_bound (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F)
    {τ : Finset α → ℚ} (ht : ∀ T, 0 ≤ τ T ∧ τ T ≤ 1)
    (hs : ∀ T, 0 < τ T → ∀ X ⊆ T, X.card = k+1 → (∃ A ∈ F, A ⊆ X) → X ∈ F)
    {u W : ℚ}
    (hu : (∑ X ∈ univ.powersetCard (k+1), load τ Xᶜ) = r k * u)
    (hw : (∑ X ∈ level F (k+1), load τ Xᶜ) = r k * W) :
    lam k*u + linearPrice F k τ / H k ≤
      lam k*W + lam k*(emptyFaces F k).card + witnessMass F k τ := by
  let U := (univ : Finset α).powersetCard (k+1)
  have he := sum_le_sum (s := U) (fun X h => price_one hk hn hi ht hs (mem_powersetCard.mp h).2)
  have hem : emptyFaces F k ⊆ U := fun _ h =>
    mem_powersetCard.mpr ⟨subset_univ _,(mem_emptyFaces.mp h).1⟩
  have hL : level F (k-1) ⊆ (univ : Finset α).powersetCard (k-1) :=
    level_sub (fun A _ => subset_univ A) _
  have hf : (∑ X ∈ U, if Xᶜ ∈ level F (k-1) then forcedPrice F k τ Xᶜ else 0) =
      witnessMass F k τ := by
    unfold U witnessMass
    rw [← compl_sum (by omega) hn (fun S => if S ∈ level F (k-1) then forcedPrice F k τ S else 0),
      sum_on hL]
  have sumdiv (B : Finset (Finset α)) (f : Finset α → ℚ) (d : ℚ) :
      (∑ x ∈ B, f x / d) = (∑ x ∈ B, f x)/d := by simp only [div_eq_mul_inv,sum_mul]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hf,
    sum_on (level_sub (F := F) (fun A _ => subset_univ A) (k+1)),
    sum_on hem,sum_const,nsmul_eq_mul,sumdiv,sumdiv,sumdiv,← mul_sum,← mul_sum] at he
  unfold U at he
  rw [hu,hw] at he
  have hr := rp hk
  have hd (x : ℚ) : lam k*(r k*x)/r k = lam k*x := by field_simp
  rw [hd,hd,mul_comm (↑(emptyFaces F k).card : ℚ)] at he
  exact he

end PetrTemperateIntersecting.Gradient
