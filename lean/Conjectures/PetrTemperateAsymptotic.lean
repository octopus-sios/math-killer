import Conjectures.PetrTemperateIntersecting

namespace PetrTemperateIntersecting
open Finset
variable {α : Type*} [DecidableEq α]

/-- Orthogonal to all affine functions on the jth slice. -/
def Residual (U : Finset α) (j : ℕ) (f : Finset α → ℚ) : Prop :=
  (∑ A ∈ U.powersetCard j, f A) = 0 ∧
  ∀ x ∈ U, (∑ A ∈ U.powersetCard j, (if x ∈ A then (1:ℚ) else 0) * f A) = 0

private theorem point_lift {U A : Finset α} (ha : A ∈ U.powersetCard (j+2)) (x : α) :
    liftSum U (j+1) (fun D => if x ∈ D then 1 else 0) A =
      ((j:ℚ)+1) * (if x ∈ A then 1 else 0) := by
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp ha
  rw [liftSum, below_eq hu, ← sum_filter]
  by_cases hx : x ∈ A
  · have eq : ((A.powersetCard (j+1)).filter (x ∈ ·)) =
        ((A.powersetCard (j+1)).filter (({x} : Finset α) ⊆ ·)) := by ext; simp
    rw [eq, sum_const, nsmul_eq_mul, above_count (singleton_subset_iff.mpr hx) (by simp)]
    simp [hc,hx,Nat.choose_succ_self_right]
  · have he : ((A.powersetCard (j+1)).filter (x ∈ ·)) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun D h =>
        hx ((mem_powersetCard.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
    simp [he,hx]

theorem Residual.drop {U : Finset α} {j : ℕ} {f : Finset α → ℚ}
    (hf : Residual U (j+2) f) : Residual U (j+1) (dropSum U (j+1) f) := by
  constructor
  · have hh := lift_adj U (j+1) (fun _ => 1) f
    simp only [one_mul] at hh
    rw [← hh]
    calc
      _ = ∑ A ∈ U.powersetCard (j+2), ((j:ℚ)+2)*f A := by
        apply sum_congr rfl
        intro A hA
        obtain ⟨hu,ha⟩ := mem_powersetCard.mp hA
        rw [liftSum, below_eq hu, sum_const, nsmul_eq_mul, card_powersetCard, ha, Nat.choose_succ_self_right]
        push_cast
        ring
      _ = 0 := by rw [← mul_sum, hf.1, mul_zero]
  · intro x hx
    rw [← lift_adj]
    conv_rhs => rw [← mul_zero ((j:ℚ)+1), ← hf.2 x hx, mul_sum]
    apply sum_congr rfl
    intro A hA
    rw [point_lift hA x, mul_assoc]

theorem Residual.lift {U : Finset α} {j : ℕ} {f : Finset α → ℚ}
    (hf : Residual U j f) (hj : j < U.card) : Residual U (j+1) (liftSum U j f) := by
  constructor
  · rw [lift_total U (by omega : j ≤ j+1), hf.1, mul_zero]
  · intro x hx
    simp_rw [mul_comm (ite (x ∈ _) (1:ℚ) 0)]
    rw [lift_adj]
    calc
      _ = ∑ D ∈ U.powersetCard j, (f D + ((U.card:ℚ) - j - 1) *
          ((if x ∈ D then 1 else 0) * f D)) := by
        apply sum_congr rfl
        intro D hD
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hD
        rw [dropSum, ← sum_filter]
        by_cases h : x ∈ D
        · have e : (((U.powersetCard (j+1)).filter (D ⊆ ·)).filter (x ∈ ·)) =
              (U.powersetCard (j+1)).filter (D ⊆ ·) := by
            exact filter_true_of_mem fun A ha => (mem_filter.mp ha).2 h
          rw [e, sum_const, nsmul_eq_mul, above_count hs (by omega), hc]
          simp [h, Nat.cast_sub hj.le]
          ring
        · have e : (((U.powersetCard (j+1)).filter (D ⊆ ·)).filter (x ∈ ·)) =
              (U.powersetCard (j+1)).filter (insert x D ⊆ ·) := by
            ext; simp [insert_subset_iff, and_assoc, and_left_comm, and_comm]
          have he : (insert x D).card = j+1 := by rw [card_insert_of_notMem h,hc]
          rw [e, sum_const, nsmul_eq_mul, above_count (insert_subset hx hs) he.le, he]
          simp [h]
      _ = 0 := by rw [sum_add_distrib, ← mul_sum, hf.1, hf.2 x hx]; ring

/-- Next eigenvalue after removing constants and point-linear terms. -/
theorem Residual.bound (U : Finset α) (j : ℕ) (hj : j+2 ≤ U.card) (f : Finset α → ℚ)
    (hf : Residual U (j+1) f) :
    ∑ A ∈ U.powersetCard (j+2), (liftSum U (j+1) f A)^2 ≤
      (j : ℚ) * (U.card - (j : ℚ) - 3) * ∑ D ∈ U.powersetCard (j+1), (f D)^2 := by
  induction j generalizing f with
  | zero =>
    have hv (D : Finset α) (hD : D ∈ U.powersetCard 1) : f D = 0 := by
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hD
      obtain ⟨x,rfl⟩ := card_eq_one.mp hc
      have hh := hf.2 x (singleton_subset_iff.mp hs)
      have e : (U.powersetCard 1).filter (x ∈ ·) = {{x}} := by
        ext B
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hb,hx⟩
          exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
            (by rw [(mem_powersetCard.mp hb).2,card_singleton])).symm
        · rintro rfl
          exact ⟨hD,mem_singleton_self x⟩
      simp only [ite_mul, one_mul, zero_mul, ← sum_filter, e, sum_singleton] at hh
      exact hh
    have hz (A : Finset α) : liftSum U 1 f A = 0 :=
      sum_eq_zero fun D hd => hv D (mem_filter.mp hd).1
    simp [hz]
  | succ j ih =>
    let g := dropSum U (j+1) f
    have hn := ih (by omega) g hf.drop
    have hc := sum_mul_sq_le_sq_mul_sq (U.powersetCard (j+2)) (liftSum U (j+1) g) f
    rw [lift_adj] at hc
    change (∑ D ∈ U.powersetCard (j+1), g D * g D)^2 ≤ _ at hc
    simp only [← sq] at hc
    have hs : 0 ≤ ∑ D ∈ U.powersetCard (j+2), (f D)^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hl : (∑ D ∈ U.powersetCard (j+1), (g D)^2) ≤
        (j : ℚ) * (U.card - (j : ℚ) - 3) * ∑ D ∈ U.powersetCard (j+2), (f D)^2 := by
      by_cases h : 0 < ∑ D ∈ U.powersetCard (j+1), (g D)^2
      · apply le_of_mul_le_mul_left _ h
        rw [← sq]
        exact hc.trans ((mul_le_mul_of_nonneg_right hn hs).trans_eq (by ring))
      · have : (j:ℚ) + 3 ≤ U.card := by exact_mod_cast (show j+3 ≤ U.card by omega)
        exact (not_lt.mp h).trans (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hs)
    rw [norm_identity U (j+1)]
    change (∑ D ∈ U.powersetCard (j+1), (g D)^2) + _ ≤ _
    push_cast
    linarith only [hl]

theorem residual_two_step (U : Finset α) (k : ℕ) (hk : 3 ≤ k) (hn : U.card = 2*k)
    (f : Finset α → ℚ) (hf : Residual U k f) :
    ∑ A ∈ U.powersetCard (k+2), (liftSum U (k+1) (liftSum U k f) A)^2 ≤
      (k:ℚ) * (k-3) * ((k-1) * (k-2)) * ∑ D ∈ U.powersetCard k, (f D)^2 := by
  have h₁ := Residual.bound U (k-1) (by omega) f
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h₁
  have h₂ := Residual.bound U k (by omega) _ (hf.lift (by omega))
  specialize h₁ hf
  rw [hn, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h₁
  rw [hn, Nat.cast_mul, Nat.cast_ofNat] at h₂
  have hp : (0:ℚ) ≤ (k:ℚ)*(k-3) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hk))
  rw [show (↑k:ℚ)*(2*k-k-3) = k*(k-3) by ring] at h₂
  rw [show k-1+2 = k+1 by omega] at h₁
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ hp).trans_eq (by ring))

end PetrTemperateIntersecting


namespace PetrTemperateIntersecting.Slice

open Finset
variable {α : Type*} [DecidableEq α]

def sign (x : α) (A : Finset α) : ℚ := if x ∈ A then 1 else -1
def ind (D : Finset (Finset α)) (A : Finset α) : ℚ := if A ∈ D then 1 else 0
def bit (D : Finset (Finset α)) (A : Finset α) : ℚ := 2 * ind D A - 1

@[simp] theorem sign_sq (x : α) (A : Finset α) : sign x A ^ 2 = 1 := by
  simp [sign, ite_pow]
@[simp] theorem bit_sq (D : Finset (Finset α)) (A : Finset α) : bit D A ^ 2 = 1 := by
  by_cases h : A ∈ D <;> norm_num [bit, ind, h]

variable [Fintype α] {k : ℕ}

abbrev layer (α : Type*) [Fintype α] (k : ℕ) := (univ : Finset α).powersetCard k
def lin (c : α → ℚ) (A : Finset α) := ∑ x, c x * sign x A
def corr (k : ℕ) (f : Finset α → ℚ) (x : α) :=
  ∑ A ∈ layer α k, sign x A * f A
def energy (k : ℕ) (f : Finset α → ℚ) := ∑ A ∈ layer α k, f A ^ 2

omit [DecidableEq α] in
theorem size (hn : Fintype.card α = 2*k) : ((layer α k).card : ℚ) = N k k := by
  rw [card_powersetCard, card_univ, hn, N]

theorem balance (hn : Fintype.card α = 2*k) {A : Finset α} (ha : A ∈ layer α k) :
    ∑ x, sign x A = 0 := by
  have hc := (mem_powersetCard.mp ha).2
  have he (x : α) : sign x A = 2*(if x ∈ A then 1 else 0) - 1 := by
    by_cases h : x ∈ A <;> norm_num [sign,h]
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, card_univ, hn]
  have e : univ.filter (· ∈ A) = A := by ext; simp
  rw [e,hc]
  push_cast
  ring

theorem corr_sum (hn : Fintype.card α = 2*k) (f : Finset α → ℚ) :
    ∑ x, corr k f x = 0 := by
  unfold corr
  rw [sum_comm]
  exact sum_eq_zero fun A h => by rw [← sum_mul, balance hn h, zero_mul]

theorem sign_total (hn : Fintype.card α = 2*k) (x : α) :
    ∑ A ∈ layer α k, sign x A = 0 := by
  have h (A : Finset α) (ha : A ∈ layer α k) : Aᶜ ∈ layer α k := by
    have := (mem_powersetCard.mp ha).2
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_compl,hn]; omega⟩
  have he : (∑ A ∈ layer α k, sign x A) = ∑ A ∈ layer α k, -sign x A := by
    refine sum_bij' (fun A _ => Aᶜ) (fun A _ => Aᶜ) h h (fun _ _ => compl_compl _)
      (fun _ _ => compl_compl _) ?_
    intro A _
    by_cases hx : x ∈ A <;> simp [sign,hx]
  rw [sum_neg_distrib] at he
  linarith

theorem lin_total (hn : Fintype.card α = 2*k) (c : α → ℚ) :
    ∑ A ∈ layer α k, lin c A = 0 := by
  unfold lin
  rw [sum_comm]
  exact sum_eq_zero fun x _ => by rw [← mul_sum, sign_total hn x, mul_zero]

theorem lin_dot (k : ℕ) (c : α → ℚ) (f : Finset α → ℚ) :
    (∑ A ∈ layer α k, lin c A * f A) = ∑ x, c x * corr k f x := by
  simp only [lin, sum_mul, corr, mul_sum, mul_assoc]
  rw [sum_comm]

/-! Swapping two points avoids counting higher joint moments. -/
def sw (x y : α) (A : Finset α) := A.map (Equiv.swap x y).toEmbedding

omit [Fintype α] in
theorem sw_sign (x y z : α) (A : Finset α) :
    sign z (sw x y A) = sign (Equiv.swap x y z) A := by
  simp [sign,sw,mem_map_equiv]

theorem sw_sum (k : ℕ) (x y : α) (f : Finset α → ℚ) :
    (∑ A ∈ layer α k, f (sw x y A)) = ∑ A ∈ layer α k, f A := by
  have h (A : Finset α) (ha : A ∈ layer α k) : sw x y A ∈ layer α k :=
    mem_powersetCard.mpr ⟨subset_univ _, by rw [sw,card_map,(mem_powersetCard.mp ha).2]⟩
  have inv (A : Finset α) (_ : A ∈ layer α k) : sw x y (sw x y A) = A := by
    ext; simp [sw,mem_map_equiv]
  exact sum_bij' (fun A _ => sw x y A) (fun A _ => sw x y A) h h inv inv fun _ _ => rfl

theorem sw_lin (c : α → ℚ) (x y : α) (A : Finset α) :
    lin c A - lin c (sw x y A) = (c x - c y)*(sign x A - sign y A) := by
  unfold lin
  rw [← sum_sub_distrib]
  calc
    _ = ∑ z, ((if z = x then c x*(sign x A-sign y A) else 0) -
        (if z = y then c y*(sign x A-sign y A) else 0)) := by
      apply sum_congr rfl
      intro z _
      rw [sw_sign]
      by_cases hx : z = x
      · subst z
        by_cases h : x = y
        · subst y; simp
        · simp [h]; ring
      by_cases hy : z = y
      · subst z; simp [hx]; ring
      simp [hx,hy,Equiv.swap_apply_of_ne_of_ne hx hy]
    _ = _ := by rw [sum_sub_distrib]; simp; ring

private theorem diff_corr (k : ℕ) (c : α → ℚ) (x y : α) :
    corr k (lin c) x - corr k (lin c) y =
      ∑ A ∈ layer α k, (c x-c y) * (1-sign x A * sign y A) := by
  let f := fun A => (sign x A-sign y A) * lin c A
  have h : (∑ A ∈ layer α k, f A) + (∑ A ∈ layer α k, f (sw x y A)) =
      2 * ∑ A ∈ layer α k, (c x-c y) * (1-sign x A * sign y A) := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro A _
    unfold f
    rw [sw_sign, sw_sign, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show lin c (sw x y A) = lin c A - (c x-c y)*(sign x A-sign y A) by linarith [sw_lin c x y A]]
    linear_combination (c x-c y) * sign_sq x A + (c x-c y) * sign_sq y A
  rw [sw_sum] at h
  simp only [f, sub_mul, sum_sub_distrib] at h ⊢
  unfold corr
  linarith

theorem lin_coord (hn : Fintype.card α = 2*k) (c : α → ℚ) (x : α) :
    (2*(k:ℚ)-1) * corr k (lin c) x = N k k * (2*k*c x - ∑ y, c y) := by
  have h := sum_congr (s₁ := univ) rfl (fun y _ => diff_corr k c x y)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, hn, corr_sum hn, sum_comm] at h
  have he (A : Finset α) (ha : A ∈ layer α k) :
      ∑ y, (c x-c y) * (1-sign x A * sign y A) =
        (2*k*c x - ∑ y, c y) + sign x A * lin c A := by
    calc
      _ = ∑ y, (c x - c y - c x * sign x A * sign y A +
          sign x A * (c y * sign y A)) := sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
          hn,← mul_sum, balance hn ha, ← mul_sum,lin]
        push_cast
        ring
  rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul, size hn] at h
  push_cast at h
  unfold corr at *
  linarith

theorem lin_norm (hn : Fintype.card α = 2*k) {c : α → ℚ} (hc : ∑ x, c x = 0) :
    (2*(k:ℚ)-1) * energy k (lin c) = N k k * (2*k) * ∑ x, (c x)^2 := by
  unfold energy
  simp only [sq]
  rw [lin_dot, mul_sum, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_left_comm, lin_coord hn, hc]
  ring


/-! Explicit projection of the sign representation onto the point functions. -/

def coeff (k : ℕ) (D : Finset (Finset α)) (x : α) : ℚ :=
  (2*k-1 : ℚ) * corr k (bit D) x / (N k k * (2*k))

def density (k : ℕ) (D : Finset (Finset α)) : ℚ := D.card / N k k

def proj (k : ℕ) (D : Finset (Finset α)) (A : Finset α) : ℚ :=
  density k D + lin (coeff k D) A / 2

def rem (k : ℕ) (D : Finset (Finset α)) (A : Finset α) : ℚ := ind D A - proj k D A

private theorem sum_div {β : Type*} (s : Finset β) (f : β → ℚ) (d : ℚ) :
    (∑ x ∈ s, f x) / d = ∑ x ∈ s, f x / d := by
  simp only [div_eq_mul_inv, sum_mul]

theorem coeff_sum (hn : Fintype.card α = 2*k) (D : Finset (Finset α)) :
    ∑ x, coeff k D x = 0 := by
  unfold coeff
  rw [← sum_div, ← mul_sum, corr_sum hn, mul_zero, zero_div]

theorem coeff_coord (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    (D : Finset (Finset α)) (x : α) :
    corr k (lin (coeff k D)) x = corr k (bit D) x := by
  have hp := N_pos (show k ≤ 2*k by omega)
  have he : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have h := lin_coord hn (coeff k D) x
  rw [coeff_sum hn, sub_zero, ← mul_assoc, show N k k * (2*k) * coeff k D x =
    (2*k-1:ℚ)*corr k (bit D) x by unfold coeff; field_simp] at h
  exact mul_left_cancel₀ (by linarith [show (1:ℚ) ≤ k by exact_mod_cast hk]) h

theorem ind_sum {D : Finset (Finset α)} (hd : D ⊆ layer α k) :
    ∑ A ∈ layer α k, ind D A = (D.card:ℚ) := by
  have h : (layer α k).filter (· ∈ D) = D := by
    ext A; exact mem_filter.trans (and_iff_right_of_imp fun h => hd h)
  unfold ind
  rw [sum_boole,h]

theorem ind_norm {D : Finset (Finset α)} (hd : D ⊆ layer α k) :
    energy k (ind D) = D.card := by
  unfold energy
  rw [← ind_sum hd]
  exact sum_congr rfl fun _ _ => by simp [ind,ite_pow]

theorem bit_norm (hn : Fintype.card α = 2*k) (D : Finset (Finset α)) :
    energy k (bit D) = N k k := by
  simp only [energy,bit_sq,sum_const,nsmul_eq_mul,size hn,mul_one]

theorem rem_residual (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) : Residual univ k (rem k D) := by
  have hs : ∑ A ∈ layer α k, rem k D A = 0 := by
    unfold rem proj
    rw [sum_sub_distrib, ind_sum hd, sum_add_distrib, sum_const, nsmul_eq_mul, size hn,
        ← sum_div,lin_total hn,density]
    have := N_pos (show k ≤ 2*k by omega)
    field_simp
    ring
  refine ⟨hs, ?_⟩
  intro x _
  have h := coeff_coord hk hn D x
  simp only [corr,bit,mul_sub,mul_one, sum_sub_distrib,sign_total hn] at h
  have he (A : Finset α) : (if x ∈ A then (1:ℚ) else 0) * rem k D A =
      rem k D A / 2 + sign x A * (2*ind D A) / 4 -
        sign x A * lin (coeff k D) A / 4 - sign x A * density k D / 2 := by
    by_cases hx : x ∈ A <;> simp only [sign,hx,ite_true,ite_false,rem,proj] <;> ring
  change (∑ A ∈ layer α k, _) = _
  rw [sum_congr rfl fun A _ => he A,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
      ← sum_div,← sum_div,← sum_div,← sum_div,← sum_mul,sign_total hn,hs]
  linarith

def Aff (k : ℕ) (f : Finset α → ℚ) : Prop :=
  ∃ (a : ℚ) (c : α → ℚ), ∀ A ∈ layer α k,
    f A = a + ∑ x, c x * (if x ∈ A then 1 else 0)

theorem proj_aff (hn : Fintype.card α = 2*k) (D : Finset (Finset α)) : Aff k (proj k D) := by
  refine ⟨density k D, coeff k D, fun A _ => ?_⟩
  have h (x : α) : coeff k D x * sign x A =
      2 * (coeff k D x * (if x ∈ A then 1 else 0)) - coeff k D x := by
    by_cases hx : x ∈ A <;> simp [sign,hx]
    ring
  unfold proj lin
  rw [sum_congr rfl (fun x _ => h x),sum_sub_distrib,← mul_sum,coeff_sum hn]
  ring

theorem Aff.lift {j : ℕ} {f : Finset α → ℚ} (hf : Aff (j+1) f) :
    Aff (j+2) (liftSum univ (j+1) f) := by
  obtain ⟨a,c,h⟩ := hf
  refine ⟨(j+2)*a, fun x => c x * (j+1), ?_⟩
  intro A hA
  have h' : liftSum univ (j+1) f A =
      ∑ B ∈ (layer α (j+1)).filter (· ⊆ A), (a + ∑ x, c x * (if x ∈ B then 1 else 0)) :=
    sum_congr rfl fun B hB => h B (mem_filter.mp hB).1
  obtain ⟨hu,ha⟩ := mem_powersetCard.mp hA
  have hs : ((layer α (j+1)).filter (· ⊆ A)).card = j+2 := by
    rw [below_eq hu, card_powersetCard,ha,Nat.choose_succ_self_right]
  rw [h',sum_add_distrib,sum_const,nsmul_eq_mul,hs,sum_comm]
  push_cast
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,mul_assoc, ← point_lift (mem_powersetCard.mpr ⟨hu,ha⟩) x]
  rfl

theorem Aff.dot {f r : Finset α → ℚ} (hf : Aff k f) (hr : Residual univ k r) :
    ∑ A ∈ layer α k, f A * r A = 0 := by
  obtain ⟨a,c,h⟩ := hf
  rw [sum_congr rfl fun A hA => congrArg (· * r A) (h A hA)]
  simp only [add_mul,sum_mul,sum_add_distrib]
  rw [← mul_sum,hr.1,mul_zero,zero_add,sum_comm]
  exact sum_eq_zero fun x _ => by
    simp only [mul_assoc, ← mul_sum,hr.2 x (mem_univ x),mul_zero]

theorem split_energy {f g r : Finset α → ℚ} (hg : Aff k g) (hr : Residual univ k r)
    (he : ∀ A, f A = g A + r A) :
    energy k f = energy k g + energy k r := by
  have h (A : Finset α) : f A ^ 2 = g A ^ 2 + r A ^ 2 + 2 * (g A * r A) := by
    rw [he]; ring
  unfold energy
  rw [sum_congr rfl fun A _ => h A, sum_add_distrib,sum_add_distrib,← mul_sum,hg.dot hr]
  ring

theorem proj_norm (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) :
    energy k (proj k D) + energy k (rem k D) = D.card :=
  (split_energy (proj_aff hn D) (rem_residual hk hn hd)
    (f := ind D) fun _ => by unfold rem; ring).symm.trans (ind_norm hd)

theorem signed_error (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) :
    energy k (fun A => bit D A - lin (coeff k D) A) =
      4 * energy k (rem k D) + N k k * (2 * density k D - 1)^2 := by
  let a := 2 * density k D - 1
  have h (A : Finset α) : (bit D A - lin (coeff k D) A)^2 =
      4 * rem k D A ^ 2 + a ^ 2 + (4*a) * rem k D A := by
    unfold rem bit proj a; ring
  unfold energy
  rw [sum_congr rfl fun A _ => h A,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    (rem_residual hk hn hd).1, sum_const,nsmul_eq_mul,size hn,mul_zero,add_zero]


/-! Sharp spectral gap for the two-step shadow, in counting normalization. -/

private theorem estimate (hk : 3 ≤ k) (hn : Fintype.card α = 2*k)
    (g : Finset α → ℚ) (m : ℕ) (hg : ∑ A ∈ layer α k, g A = (m:ℚ))
    (hc : 2*m ≤ (2*k).choose k) :
    energy (k+2) (liftSum univ (k+1) (liftSum univ k g)) ≤
      ((k:ℚ)+1)*k*(k-1)*(k-2)*energy k g + 2*k*(k+1)*(k-1)*m := by
  let U := (univ : Finset α)
  have hu : U.card = 2*k := card_univ.trans hn
  have hl := raw_bound U k (by omega) g (1/2) (by rw [hg]; positivity)
    (by rw [hg,card_powersetCard,hu]; linarith [show (2:ℚ)*m ≤ (↑((2*k).choose k) : ℚ)
        by exact_mod_cast hc])
  rw [hg,hu] at hl
  push_cast at hl
  have hp : ∑ A ∈ U.powersetCard (k+1), liftSum U k g A = (k:ℚ)*m := by
    rw [lift_total U (show k ≤ k+1 by omega), hu, hg, show 2*k-k = k by omega,
      Nat.add_sub_cancel_left,Nat.choose_one_right]
  have hx : ∑ A ∈ U.powersetCard (k+1), liftSum U k g A ≤
      (((k:ℚ)+1)/2) * (U.powersetCard (k+1)).card := by
    rw [hp,card_powersetCard,hu]
    have hb := Nat.choose_succ_right_eq (2*k) k
    rw [show 2*k-k = k by omega] at hb
    have he : (↑((2*k).choose (k+1)) : ℚ) * (k+1) = ((2*k).choose k : ℚ) * k := by
      exact_mod_cast hb
    have hh : (2:ℚ)*m*k ≤ ((2*k).choose k : ℚ)*k := by
      exact_mod_cast Nat.mul_le_mul_right k hc
    linarith
  have ht := raw_bound U (k+1) (by omega) (liftSum U k g) (((k:ℚ)+1)/2)
    (by rw [hp]; positivity) hx
  rw [hp,hu] at ht
  push_cast at ht
  have hpos : (0:ℚ) ≤ (k+1:ℚ)*(2*k-((k:ℚ)+1)-1) :=
    mul_nonneg (by positivity) (by linarith [show (3:ℚ) ≤ k by exact_mod_cast hk])
  unfold energy layer
  unfold U at ht hl
  linarith only [ht, mul_le_mul_of_nonneg_left hl hpos]

private theorem split_twice (hk : 3 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) :
    4 * (∑ A ∈ layer α (k+2), shadowCount D A ^ 2) =
      energy (k+2) (liftSum univ (k+1) (liftSum univ k (proj k D))) +
      energy (k+2) (liftSum univ (k+1) (liftSum univ k (rem k D))) := by
  have hg := proj_aff hn D
  have hg' : Aff (k+1) (liftSum univ k (proj k D)) := by
    generalize proj k D = g at hg ⊢
    cases k with
    | zero => omega
    | succ k => exact hg.lift
  have hr := rem_residual (by omega) hn hd
  have hu := card_univ (α := α)
  have hh (A : Finset α) : liftSum univ (k+1) (liftSum univ k (ind D)) A =
      liftSum univ (k+1) (liftSum univ k (proj k D)) A +
      liftSum univ (k+1) (liftSum univ k (rem k D)) A := by
    unfold liftSum rem
    simp only [sum_sub_distrib]
    ring
  rw [← split_energy hg'.lift ((hr.lift (by omega)).lift (by omega)) hh]
  unfold energy
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  unfold ind
  rw [double_lift univ k D hd hA]; ring

/-- Sharp remainder term complementing shadow_energy. -/
theorem shadow_stability (hk : 3 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) (hc : 2*D.card ≤ (2*k).choose k) :
    4 * (∑ A ∈ layer α (k+2), shadowCount D A ^ 2) +
      4*k*(k-1)*(k-2) * energy k (rem k D) ≤ (k : ℚ)^2*(k+1)*(k-1)*D.card := by
  have hu := (card_univ (α := α)).trans hn
  have hr := rem_residual (by omega) hn hd
  have hs : ∑ A ∈ layer α k, proj k D A = (D.card:ℚ) := by
    have h := hr.1
    unfold rem at h
    rw [sum_sub_distrib,ind_sum hd] at h
    exact (sub_eq_zero.mp h).symm
  have hl := estimate hk hn _ _ hs hc
  have ht := residual_two_step univ k hk hu _ hr
  have he := proj_norm (by omega) hn hd
  rw [split_twice hk hn hd]
  rw [eq_sub_of_add_eq he] at hl
  unfold energy layer at *
  linarith only [hl,ht]

def gap (k : ℕ) (D : Finset (Finset α)) : ℚ :=
  (((k : ℚ)^2*(k+1)*(k-1)*D.card) -
    4 * ∑ A ∈ layer α (k+2), shadowCount D A ^ 2) / ((k:ℚ)^2*(k+1)^2)

omit [DecidableEq α] in
theorem energy_nonneg (k : ℕ) (f : Finset α → ℚ) : 0 ≤ energy k f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem residual_bound (hk : 5 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) (hc : 2*D.card ≤ (2*k).choose k) :
    energy k (rem k D) ≤ (k:ℚ) * gap k D := by
  have hl := shadow_stability (by omega) hn hd hc
  have hp : (5:ℚ) ≤ k := by exact_mod_cast hk
  have he : ((k:ℚ)+1)^2 ≤ 4*(k-1)*(k-2) := by
    nlinarith [sq_nonneg ((k:ℚ)-5)]
  unfold gap
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℚ) k),
    mul_le_mul_of_nonneg_left he
      (mul_nonneg (sq_nonneg (k:ℚ)) (energy_nonneg k (rem k D)))]


theorem gap_eq (hk : 1 ≤ k) (D : Finset (Finset α)) :
    gap k D = ratio k * D.card - (rate k / 2)^2 *
      ∑ A ∈ layer α (k+2), shadowCount D A ^ 2 := by
  have hp : 0 < k := hk
  unfold gap ratio rate
  field_simp
  ring


/-! Gradient reserve. The coefficients in the projection of the 0/1
indicator are exactly the sign coefficients defined above. -/

theorem coeff_norm (hk : 1 ≤ k) (hn : Fintype.card α = 2*k) (D : Finset (Finset α)) :
    ∑ x, (coeff k D x)^2 ≤ 1 := by
  let c := coeff k D
  have he : energy k (lin c) = ∑ A ∈ layer α k, lin c A * bit D A := by
    unfold energy
    simp only [sq]
    rw [lin_dot,lin_dot]
    exact sum_congr rfl fun x _ => by rw [show corr k (lin c) x = _ from coeff_coord hk hn D x]
  have hl : energy k (lin c) ≤ N k k := by
    rw [← bit_norm hn D]
    have h := energy_nonneg k (fun A => bit D A - lin c A)
    have e (A : Finset α) : (bit D A - lin c A)^2 =
        bit D A ^ 2 + lin c A ^ 2 - 2 * (lin c A * bit D A) := by ring
    unfold energy at *
    rw [sum_congr rfl fun A _ => e A,sum_sub_distrib,sum_add_distrib,← mul_sum,← he] at h
    linarith
  have hp := N_pos (show k ≤ 2*k by omega)
  have hk' : (1:ℚ) ≤ k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < N k k * (2*k) by positivity)
  rw [← lin_norm hn (coeff_sum hn D)]
  unfold c at hl
  linarith only [mul_le_mul_of_nonneg_left hl
    (show (0:ℚ) ≤ 2*k-1 by linarith), hp]

theorem proj_eq (hn : Fintype.card α = 2*k) (D : Finset (Finset α)) (A : Finset α) :
    proj k D A = density k D + ∑ x ∈ A, coeff k D x := by
  have he (x : α) : coeff k D x * sign x A =
      2 * (if x ∈ A then coeff k D x else 0) - coeff k D x := by
    by_cases h : x ∈ A <;> simp [sign,h]
    ring
  unfold proj lin
  rw [sum_congr rfl (fun x _ => he x),sum_sub_distrib,← mul_sum,coeff_sum hn,
    sum_ite_mem,univ_inter]
  ring

theorem rem_change (hn : Fintype.card α = 2*k) {D : Finset (Finset α)}
    {Y : Finset α} {x y : α} (hx : x ∈ Y) (hy : y ∈ Y)
    (hxD : Y.erase x ∈ D) (hyD : Y.erase y ∉ D) :
    rem k D (Y.erase x) - rem k D (Y.erase y) = 1 + coeff k D x - coeff k D y := by
  rw [rem,rem,proj_eq hn,proj_eq hn,ind,ind,ite_eq_left hxD,ite_eq_right hyD]
  linarith only [sum_erase_add Y (coeff k D) hx, sum_erase_add Y (coeff k D) hy]

def faceGrad (k : ℕ) (D : Finset (Finset α)) (Y : Finset α) : ℚ :=
  (∑ A ∈ Y.powersetCard k, ∑ B ∈ Y.powersetCard k, (rem k D A - rem k D B)^2) / 2

def V (k : ℕ) (D : Finset (Finset α)) : ℚ :=
  ∑ Y ∈ layer α (k+1), faceGrad k D Y

theorem V_nonneg (k : ℕ) (D : Finset (Finset α)) : 0 ≤ V k D :=
  sum_nonneg fun _ _ => div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

omit [Fintype α] in
theorem erase_sum {Y : Finset α} (hy : Y.card = k+1) (f : Finset α → ℚ) :
    (∑ A ∈ Y.powersetCard k, f A) = ∑ x ∈ Y, f (Y.erase x) := by
  symm
  refine sum_bij (fun x _ => Y.erase x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hx,hy]; omega⟩
  · intro x hx y _ h
    exact (Y.erase_inj hx).mp h
  · intro A hA
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    obtain ⟨x,hx,rfl⟩ := exists_eq_insert_iff.mpr ⟨hs, by omega⟩
    exact ⟨x,mem_insert_self _ _,erase_insert hx⟩

theorem faceGrad_erase {Y : Finset α} (hy : Y.card = k+1) (D : Finset (Finset α)) :
    faceGrad k D Y =
      (∑ x ∈ Y, ∑ y ∈ Y, (rem k D (Y.erase x) - rem k D (Y.erase y))^2) / 2 := by
  simp only [faceGrad, erase_sum hy]

omit [DecidableEq α] [Fintype α] in
private theorem pair_energy (S : Finset α) (f : α → ℚ) :
    (∑ x ∈ S, ∑ y ∈ S, (f x - f y)^2) / 2 =
      S.card * (∑ x ∈ S, f x ^ 2) - (∑ x ∈ S, f x)^2 := by
  simp only [sub_sq, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

theorem V_eq (hn : Fintype.card α = 2*k) (D : Finset (Finset α)) :
    V k D = (k:ℚ)*(k+1)*energy k (rem k D) - energy (k+1) (liftSum univ k (rem k D)) := by
  have he (Y : Finset α) (hy : Y ∈ layer α (k+1)) :
      faceGrad k D Y = (k+1:ℚ)*liftSum univ k (fun A => rem k D A ^ 2) Y -
        (liftSum univ k (rem k D) Y)^2 := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hy
    rw [faceGrad,pair_energy,card_powersetCard,hc,Nat.choose_succ_self_right,
      liftSum,liftSum,below_eq hs,Nat.cast_add,Nat.cast_one]
  rw [V,sum_congr rfl he,sum_sub_distrib,← mul_sum, lift_total univ (show k ≤ k+1 by omega),
    card_univ,hn,show 2*k-k=k by omega,Nat.add_sub_cancel_left,Nat.choose_one_right]
  unfold energy
  ring

theorem shadow_gradient (hk : 3 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) (hc : 2*D.card ≤ (2*k).choose k) :
    4 * (∑ A ∈ layer α (k+2), shadowCount D A ^ 2) ≤
      (k : ℚ)^2*(k+1)*(k-1)*D.card - k*(k-3)*V k D := by
  have hu := (card_univ (α := α)).trans hn
  have hr := rem_residual (by omega) hn hd
  have hs : ∑ A ∈ layer α k, proj k D A = (D.card:ℚ) := by
    have h := hr.1
    unfold rem at h
    rw [sum_sub_distrib,ind_sum hd] at h
    exact (sub_eq_zero.mp h).symm
  have hl := estimate hk hn _ _ hs hc
  have ht := Residual.bound univ k (by omega) _ (hr.lift (by omega))
  rw [hu,Nat.cast_mul,Nat.cast_ofNat] at ht
  rw [split_twice hk hn hd, V_eq hn]
  rw [eq_sub_of_add_eq (proj_norm (by omega) hn hd)] at hl
  have hp := mul_nonneg (show (0:ℚ) ≤ 2*k*(k+1) by positivity) (energy_nonneg k (rem k D))
  unfold energy layer at *
  linarith only [hl,ht,hp]


theorem shadow_total (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) :
    2 * (∑ A ∈ layer α (k+2), shadowCount D A) = (k:ℚ)*(k-1)*D.card := by
  rw [mul_sum]
  have he (A : Finset α) (hA : A ∈ layer α (k+2)) : 2 * shadowCount D A =
      liftSum univ (k+1) (liftSum univ k (ind D)) A := (double_lift univ k D hd hA).symm
  rw [sum_congr rfl he, lift_total univ (show k+1 ≤ k+2 by omega),
    lift_total univ (show k ≤ k+1 by omega), ind_sum hd, card_univ,hn,
    show 2*k-(k+1)=k-1 by omega,show 2*k-k=k by omega,show k+2-(k+1)=1 by omega,
    Nat.add_sub_cancel_left, Nat.choose_one_right,Nat.choose_one_right,Nat.cast_sub hk,
    Nat.cast_one]
  ring

def potential (k : ℕ) (D : Finset (Finset α)) (A : Finset α) : ℚ :=
  (1 - rate k / 2 * shadowCount D A)^2

omit [Fintype α] in
theorem potential_eq (k : ℕ) (D : Finset (Finset α)) (A : Finset α) :
    potential k D A = (1 - shadowCount D A / ((k+1).choose 2 : ℚ))^2 := by
  have he : ((k+1).choose 2 : ℚ) * (1+1) = ((k+1).choose 1 : ℚ) * ↑(k+1-1) := by
    exact_mod_cast Nat.choose_succ_right_eq (k+1) 1
  rw [Nat.choose_one_right, Nat.add_sub_cancel] at he
  push_cast at he
  have hh : ((k+1).choose 2 : ℚ) = (k:ℚ)*(k+1)/2 := by linarith
  rw [potential,rate, hh]
  by_cases h : k = 0
  · simp [h]
  have : 0 < k := by omega
  field_simp
  ring

theorem potential_sum (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) :
    ∑ A ∈ layer α (k+2), potential k D A =
      N k (k+2) - ratio k * D.card - gap k D := by
  have h (A : Finset α) : potential k D A =
      1 - rate k * shadowCount D A + (rate k / 2)^2 * shadowCount D A ^ 2 := by
    unfold potential; ring
  have he : rate k * (∑ A ∈ layer α (k+2), shadowCount D A) = 2*ratio k*D.card := by
    unfold rate ratio
    have : 0 < k := hk
    field_simp
    linarith only [shadow_total hk hn hd]
  rw [sum_congr rfl fun A _ => h A, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, he,gap_eq hk, sum_const,nsmul_eq_mul,card_powersetCard,card_univ,hn]
  unfold N
  ring

theorem gradient_reserve (hk : 500 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) (hc : 2*D.card ≤ (2*k).choose k) :
    (99:ℚ)/100 * V k D / k^2 ≤ gap k D := by
  have he := shadow_gradient (by omega) hn hd hc
  have hp : (500:ℚ) ≤ k := by exact_mod_cast hk
  have h : (99:ℚ)/100 * (k+1)^2 ≤ k*(k-3) := by
    nlinarith only [sq_nonneg ((k:ℚ)-500),hp]
  unfold gap
  have hk' : 0 < k := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he' := mul_le_mul_of_nonneg_right h (V_nonneg k D)
  linarith only [mul_le_mul_of_nonneg_right he' (sq_nonneg (k:ℚ)),
    mul_le_mul_of_nonneg_right he (sq_nonneg (k:ℚ))]

/-- (A) in counting normalization. -/
theorem gradient_bound (hk : 500 ≤ k) (hn : Fintype.card α = 2*k)
    {D : Finset (Finset α)} (hd : D ⊆ layer α k) (hc : 2*D.card ≤ (2*k).choose k) :
    (D.card:ℚ) + (∑ A ∈ layer α (k+2), potential k D A) ≤
      (target k:ℚ) - N k (k+1) - 99/100 * V k D / k^2 := by
  rw [potential_sum (by omega) hn hd]
  linarith only [mid_cost (by omega) _ hc, gradient_reserve hk hn hd hc]


/-! The oriented present-to-absent part of each gradient, for subsequent charges. -/

def present (D : Finset (Finset α)) (Y : Finset α) := Y.filter (fun x => Y.erase x ∈ D)
def absent (D : Finset (Finset α)) (Y : Finset α) := Y.filter (fun x => Y.erase x ∉ D)

theorem faceGrad_discord (hn : Fintype.card α = 2*k) (D : Finset (Finset α))
    {Y : Finset α} (hy : Y.card = k+1) :
    (∑ x ∈ present D Y, ∑ y ∈ absent D Y, (1 + coeff k D x - coeff k D y)^2) ≤
      faceGrad k D Y := by
  let f (x y : α) := (rem k D (Y.erase x) - rem k D (Y.erase y))^2
  have he : (∑ x ∈ present D Y, ∑ y ∈ absent D Y, (1 + coeff k D x - coeff k D y)^2) =
      ∑ x ∈ present D Y, ∑ y ∈ absent D Y, f x y := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy' => ?_
    unfold f
    rw [rem_change hn (mem_filter.mp hx).1 (mem_filter.mp hy').1
      (mem_filter.mp hx).2 (mem_filter.mp hy').2]
  have hs : (∑ x ∈ absent D Y, ∑ y ∈ present D Y, f x y) =
      ∑ x ∈ present D Y, ∑ y ∈ absent D Y, f x y := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold f; ring
  have hl (S : Finset α) (hS : S ⊆ Y) (x : α) : ∑ y ∈ S, f x y ≤ ∑ y ∈ Y, f x y :=
    sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _
  rw [he, faceGrad_erase hy, le_div_iff₀ (by norm_num), mul_two]
  change _ ≤ ∑ x ∈ Y, ∑ y ∈ Y, f x y
  rw [← sum_filter_add_sum_filter_not Y (fun x => Y.erase x ∈ D)]
  exact add_le_add (sum_le_sum fun x _ => hl _ (filter_subset _ _) x)
    (hs.ge.trans (sum_le_sum fun x _ => hl _ (filter_subset _ _) x))

end PetrTemperateIntersecting.Slice
