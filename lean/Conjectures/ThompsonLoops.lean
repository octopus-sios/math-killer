import Conjectures.ThompsonSpectral

/-! Arrange coordinates around one or two cycles. Fourier tests are used
only at roots, not to assume diagonalizability. -/
namespace ThompsonCyclicMatrix
open Finset Equiv

variable {ι K : Type*} [Field K] [DecidableEq ι]

structure Layout (s : Finset ι) where
  atPos : ℕ → ι
  mem : ∀ i, i < #s → atPos i ∈ s
  inj : ∀ i, i < #s → ∀ j, j < #s → atPos i = atPos j → i = j

namespace Layout
variable {s : Finset ι} (a : Layout s)

noncomputable def any [Nonempty ι] (s : Finset ι) : Layout s where
  atPos i := if h : i < #s then s.equivFin.symm ⟨i,h⟩ else Classical.arbitrary ι
  mem i hi := by simp [hi]
  inj i hi j hj := by
    simp only [dite_eq_left hi, dite_eq_left hj]
    intro h
    exact congrArg Fin.val (s.equivFin.symm.injective (Subtype.ext h))

def append {t : Finset ι} (b : Layout t) (hd : Disjoint s t) : Layout (s ∪ t) where
  atPos i := if i < #s then a.atPos i else b.atPos (i - #s)
  mem i hi := by
    rw [card_union_of_disjoint hd] at hi
    split
    · exact mem_union_left _ (a.mem i ‹_›)
    · exact mem_union_right _ (b.mem _ (by omega))
  inj i hi j hj := by
    rw [card_union_of_disjoint hd] at hi hj
    split <;> split
    · exact a.inj i ‹_› j ‹_›
    · intro e
      exact False.elim (disjoint_left.mp hd (a.mem i ‹_›) (e.symm ▸ b.mem _ (by omega)))
    · intro e
      exact False.elim (disjoint_left.mp hd (a.mem j ‹_›) (e ▸ b.mem _ (by omega)))
    · intro e
      have := b.inj (i - #s) (by omega) (j - #s) (by omega) e
      omega

lemma image : (range #s).image a.atPos = s := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr (fun i hi => a.mem i (mem_range.mp hi))
  · rw [card_image_of_injOn, card_range]
    exact fun i hi j hj => a.inj i (mem_range.mp hi) j (mem_range.mp hj)

lemma covers {i : ι} (hi : i ∈ s) : ∃ t, t < #s ∧ a.atPos t = i := by
  have hh : i ∈ (range #s).image a.atPos := by rwa [a.image]
  simpa only [mem_image, mem_range] using hh

lemma sum {G : Type*} [AddCommMonoid G] (f : ι → G) :
    ∑ i ∈ s, f i = ∑ t ∈ range #s, f (a.atPos t) := by
  conv_lhs => rw [← a.image, sum_image (fun i hi j hj => a.inj i (mem_range.mp hi)
    j (mem_range.mp hj))]

noncomputable def equiv : Fin #s ≃ s :=
  Equiv.ofBijective (fun i => ⟨a.atPos i.val, a.mem _ i.isLt⟩) (by
    constructor
    · intro i j h
      exact Fin.ext (a.inj _ i.isLt _ j.isLt (congrArg Subtype.val h))
    · intro i
      obtain ⟨t, ht, he⟩ := a.covers i.property
      exact ⟨⟨t,ht⟩, Subtype.ext he⟩)

noncomputable def cycle : Perm ι := (finRotate #s).extendDomain a.equiv

lemma skip {i : ι} (hi : i ∉ s) : a.cycle i = i :=
  Perm.extendDomain_apply_not_subtype _ _ hi

def Runs (σ : Perm ι) : Prop :=
  ∀ t, t < #s → σ (a.atPos t) = a.atPos ((t+1) % #s)

lemma runs : a.Runs a.cycle := by
  intro t ht
  change (finRotate #s).extendDomain a.equiv (a.equiv ⟨t,ht⟩) = _
  rw [Perm.extendDomain_apply_image]
  change a.atPos (finRotate #s ⟨t,ht⟩).val = _
  congr 1
  generalize #s = n at *
  cases n with
  | zero => omega
  | succ n =>
    rw [finRotate_apply, Fin.val_add_one]
    split
    · rename_i h
      have : t = n := congrArg Fin.val h
      simp [this]
    · rename_i h
      have : t ≠ n := fun e => h (Fin.ext e)
      exact (Nat.mod_eq_of_lt (show t+1 < n+1 by omega)).symm

noncomputable def fourier (w : ι → K) (z : K) : K :=
  ∑ t ∈ range #s, w (a.atPos t) * z^t

@[simp] lemma at_one (w : ι → K) : a.fourier w 1 = ∑ i ∈ s, w i := by
  simp [fourier, a.sum w]

variable {σ : Perm ι} {u x : ι → K} {z c : K}

omit [DecidableEq ι] in
lemma at_step (ha : a.Runs σ) (hx : Recurs σ u x z c) {t : ℕ} (ht : t+1 < #s) :
    x (a.atPos (t+1)) + u (a.atPos t) * c = z * x (a.atPos t) := by
  have he := hx (a.atPos t)
  rw [ha t (by omega), Nat.mod_eq_of_lt (by omega)] at he
  exact he


omit [DecidableEq ι] in
lemma pure (ha : a.Runs σ) (hx : Recurs σ u x z c) (hc : c = 0)
    (t : ℕ) (ht : t ≤ #s) : x (a.atPos (t % #s)) = z^t * x (a.atPos 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← ha t ht]
    have h := hx (a.atPos t)
    have h' := ih (by omega)
    rw [Nat.mod_eq_of_lt ht] at h'
    rw [hc, mul_zero, add_zero, h', ← mul_assoc, ← pow_succ'] at h
    exact h

lemma vanish (ha : a.Runs σ) (hx : Recurs σ u x z c) (hc : c = 0)
    (h : x (a.atPos 0) = 0 ∨ z^#s ≠ 1) : ∀ i ∈ s, x i = 0 := by
  have he := a.pure ha hx hc #s le_rfl
  rw [Nat.mod_self] at he
  have hh : x (a.atPos 0) = 0 := by
    by_contra hn
    exact (h.resolve_left hn) (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))
  intro i hi
  obtain ⟨t, ht, rfl⟩ := a.covers hi
  simpa [Nat.mod_eq_of_lt ht, hh] using a.pure ha hx hc _ ht.le

lemma sees (ha : a.Runs σ) (hx : Recurs σ u x z c) (hc : c = 0)
    (v : ι → K) : ∑ i ∈ s, v i * x (σ i) = a.fourier v z * z * x (a.atPos 0) := by
  rw [a.sum, fourier, sum_mul, sum_mul]
  apply sum_congr rfl
  intro t ht
  rw [ha t (mem_range.mp ht), a.pure ha hx hc _ (mem_range.mp ht), pow_succ]
  ring

omit [DecidableEq ι] in
lemma force (ha : a.Runs σ) (hx : Recurs σ u x z c)
    (hz : z^#s = 1) (hf : a.fourier u z⁻¹ ≠ 0) : c = 0 := by
  have hs : 0 < #s := Nat.pos_of_ne_zero (fun he => hf (by simp [fourier, he]))
  have hn : z ≠ 0 := by
    rintro rfl
    simp [zero_pow hs.ne'] at hz
  let f (t : ℕ) := x (a.atPos (t % #s)) * z⁻¹^t
  have h : a.fourier u z⁻¹ * c = z * ∑ t ∈ range #s, (f t - f (t+1)) := by
    rw [fourier, sum_mul, mul_sum]
    apply sum_congr rfl
    intro t ht
    dsimp [f]
    rw [Nat.mod_eq_of_lt (mem_range.mp ht), ← ha t (mem_range.mp ht), pow_succ,
      mul_sub, ← mul_assoc (x _), mul_comm z (x _ * _ * z⁻¹), mul_assoc _ z⁻¹ z,
      inv_mul_cancel₀ hn, mul_one]
    linear_combination (z⁻¹^t) * hx (a.atPos t)
  rw [sum_range_sub'] at h
  simp [f, inv_pow, hz] at h
  exact h.resolve_left hf

end Layout


variable [Fintype ι]
noncomputable def chargeMap (v : ι → K) (σ : Perm ι) : (ι → K) →ₗ[K] K where
  toFun := charge v σ
  map_add' x y := by simp [charge, mul_add, sum_add_distrib]
  map_smul' c x := by simp [charge, mul_left_comm, mul_sum]

omit [DecidableEq ι] in
lemma charge_inj (v : ι → K) (σ : Perm ι) (x : ι → K) :
    chargeMap v σ x = charge v σ x := rfl

variable {s : Finset ι}

lemma by_parts {x : ι → K} (hs : ∀ i ∈ s, x i = 0) (ht : ∀ i ∈ sᶜ, x i = 0) : x = 0 := by
  ext i
  by_cases hi : i ∈ s
  · exact hs i hi
  · exact ht i (mem_compl.mpr hi)

/-- Long cycle detects the column; short cycle detects the row at nonidentity
roots. At the identity either cycle may detect the row. -/
theorem twoFlex (u v : ι → K) (a : Layout s) (b : Layout sᶜ)
    (hs : 0 < #s) (hb : 0 < #sᶜ)
    (hB : ∀ z : K, z^#sᶜ = 1 → b.fourier u z ≠ 0 ∨
      (z = 1 ∧ ∑ i ∈ s, u i ≠ 0))
    (hA : ∀ z : K, z^#s = 1 → z ≠ 1 → a.fourier v z ≠ 0)
    (hv : (∑ i ∈ s, v i) ≠ 0 ∨ (∑ i ∈ sᶜ, v i) ≠ 0) :
    Good u v := by
  let σ := b.cycle * a.cycle
  have ha : a.Runs σ := by
    intro t ht
    rw [show σ = b.cycle * a.cycle from rfl, Perm.mul_apply, a.runs t ht,
      b.skip (notMem_compl.mpr (a.mem _ (Nat.mod_lt _ hs)))]
  have he : b.Runs σ := by
    intro t ht
    change b.cycle (a.cycle _) = _
    rw [a.skip (mem_compl.mp (b.mem t ht)), b.runs t ht]
  apply good_of_test u v σ
  intro z
  have row {x : ι → K} (hx : Recurs σ u x z (charge v σ x)) (hc : charge v σ x = 0) :
      a.fourier v z * z * x (a.atPos 0) + b.fourier v z * z * x (b.atPos 0) = 0 := by
    rw [← a.sees ha hx hc, ← b.sees he hx hc, sum_add_sum_compl]
    exact hc
  by_cases hz : z^#sᶜ = 1
  · have nz : z ≠ 0 := by
      rintro rfl
      simp [zero_pow hb.ne'] at hz
    have force {x : ι → K} (hx : Recurs σ u x z (charge v σ x)) : charge v σ x = 0  := by
      rcases hB z⁻¹ (by rw [inv_pow, hz, inv_one]) with hh | ⟨hh,h0⟩
      · exact b.force he hx hz hh
      · have : z = 1 := inv_eq_one.mp hh
        exact a.force ha hx (by simp [this]) (by simpa [this] using h0)
    by_cases h : z^#s = 1 ∧ a.fourier v z = 0
    · have h1 : z = 1 := Classical.byContradiction (fun hn => hA z h.1 hn h.2)
      have hr : b.fourier v z ≠ 0 := by
        simpa [h1] using hv.resolve_left (by simpa [h1] using h.2)
      refine ⟨LinearMap.proj (a.atPos 0), fun x hx hx0 => ?_⟩
      have hh := row hx (force hx)
      rw [h.2, zero_mul, zero_mul, zero_add] at hh
      exact by_parts (a.vanish ha hx (force hx) (.inl hx0))
        (b.vanish he hx (force hx) (.inl ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hr nz))))
    · refine ⟨LinearMap.proj (b.atPos 0), fun x hx hx0 => ?_⟩
      have hh := row hx (force hx)
      change x (b.atPos 0) = 0 at hx0
      rw [hx0, mul_zero, add_zero] at hh
      refine by_parts (a.vanish ha hx (force hx) ?_) (b.vanish he hx (force hx) (.inl hx0))
      exact or_iff_not_imp_right.mpr (fun hn =>
        (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (fun e => h ⟨not_not.mp hn,e⟩) nz))
  · refine ⟨chargeMap v σ, fun x hx hc => ?_⟩
    change charge v σ x = 0 at hc
    have ht := b.vanish he hx hc (.inr hz)
    refine by_parts (a.vanish ha hx hc ?_) ht
    by_cases hh : z^#s = 1
    · have h1 : z ≠ 1 := fun e => hz (by rw [e, one_pow])
      have nz : z ≠ 0 := by
        rintro rfl
        simp [zero_pow hs.ne'] at hh
      have hr := row hx hc
      rw [ht _ (b.mem 0 hb), mul_zero, add_zero] at hr
      exact .inl ((mul_eq_zero.mp hr).resolve_left (mul_ne_zero (hA _ hh h1) nz))
    · exact .inr hh

theorem two (u v : ι → K) (a : Layout s) (b : Layout sᶜ)
    (hs : 0 < #s) (hb : 0 < #sᶜ)
    (hB : ∀ z : K, z^#sᶜ = 1 → b.fourier u z ≠ 0)
    (hA : ∀ z : K, z^#s = 1 → z ≠ 1 → a.fourier v z ≠ 0)
    (hv : (∑ i ∈ s, v i) ≠ 0 ∨ (∑ i ∈ sᶜ, v i) ≠ 0) :
    Good u v := by
  exact twoFlex u v a b hs hb (fun z hz => .inl (hB z hz)) hA hv

end ThompsonCyclicMatrix
