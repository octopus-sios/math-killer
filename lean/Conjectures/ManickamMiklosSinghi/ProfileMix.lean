import Conjectures.ManickamMiklosSinghi.SevenKMix

/-! Disjoint sampling on a product of two slices. -/

namespace ManickamMiklosSinghi.Profile
open Finset SevenK
noncomputable section

variable {ι κ : Type}

theorem av_prod (s : Finset ι) (t : Finset κ) (f : ι × κ → ℝ) :
    av (s ×ˢ t) f = av s (fun i => av t (fun j => f (i,j))) := by
  simp only [av,sum_product,card_product,Nat.cast_mul,← sum_div]
  ring

theorem av_swap (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ) :
    av s (fun i => av t (f i)) = av t (fun j => av s (fun i => f i j)) := by
  simp only [av,← sum_div]
  rw [sum_comm]
  ring

theorem av_add (s : Finset ι) (f g : ι → ℝ) :
    av s (fun i => f i + g i) = av s f + av s g := by
  simp [av,sum_add_distrib,add_div]

theorem var_nn {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) : 0 ≤ variance s f := by
  rw [← av_centered_sq hs]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem var_prod (s : Finset ι) (t : Finset κ) (f : ι × κ → ℝ) :
    variance (s ×ˢ t) f =
      av s (fun i => variance t (fun j => f (i,j))) +
      variance s (fun i => av t (fun j => f (i,j))) := by
  simp only [variance,av_prod,av_sub]
  ring

theorem var_avg {s : Finset ι} (hs : s.Nonempty) {t : Finset κ} (ht : t.Nonempty)
    (f : ι → κ → ℝ) :
    variance t (fun j => av s (fun i => f i j)) ≤ av s (fun i => variance t (f i)) := by
  rw [← av_centered_sq ht, ← av_swap s t f]
  simp_rw [← av_sub]
  have h : ∀ i, variance t (f i) = av t (fun j => (f i j - av t (f i))^2) :=
    fun i => (av_centered_sq ht _).symm
  simp_rw [h]
  rw [av_swap s t (fun i j => (f i j - av t (f i))^2)]
  exact av_mono fun j _ => sub_nonneg.mp (var_nn hs (fun i => f i j - av t (f i)))

variable {α : Type} [DecidableEq α]

def pick (A B : Finset α) (a b : ℕ) := A.powersetCard a ×ˢ B.powersetCard b

omit [DecidableEq α] in
theorem pick_ne {A B : Finset α} {a b : ℕ} (ha : a ≤ A.card) (hb : b ≤ B.card) :
    (pick A B a b).Nonempty := (slice_ne A ha).product (slice_ne B hb)

theorem rem_card {A S : Finset α} {a : ℕ} (h : S ∈ A.powersetCard a) :
    (A \ S).card = A.card-a := by
  rw [card_sdiff_of_subset (mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2]

abbrev Pair (α : Type) := Finset α × Finset α

theorem pick_disjoint (A B : Finset α) (a b c d : ℕ) (ha : a+c ≤ A.card) (hb : b+d ≤ B.card)
    (f : Pair α → ℝ) :
    av (pick A B a b) (fun u => av (pick (A \ u.1) (B \ u.2) c d) f) =
    av (pick A B c d) f := by
  simp only [pick,av_prod]
  rw [← av_disjoint A a c ha]
  apply av_congr
  intro i _
  rw [av_swap _ _ (fun j l => av ((B \ j).powersetCard d) (fun m => f (l,m)))]
  exact av_congr fun l _ => av_disjoint B b d hb _

theorem slice_contract (A : Finset α) (a : ℕ) (ha : 0 < a) (ha' : a+a ≤ A.card)
    (ρ : ℝ) (hr : (a:ℝ)/((A.card:ℝ)-a) ≤ ρ) (f : Finset α → ℝ) :
    variance (A.powersetCard a) (fun i => av ((A \ i).powersetCard a) f) ≤
      ρ^2 * variance (A.powersetCard a) f := by
  have hn : (0:ℝ) ≤ A.card-(a:ℝ) := sub_nonneg.mpr (by exact_mod_cast (show a ≤ A.card by omega))
  refine (disjoint_variance A a a ha (by omega) ha' f).trans
    (mul_le_mul_of_nonneg_right ?_ (var_nn (slice_ne A (by omega)) f))
  simpa only [pow_two,div_mul_div_comm] using pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hn) hr 2

/-- Total variance splits into a within-row and a between-row part.
Contract the former on B and the latter on A. -/
theorem pick_variance (A B : Finset α) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ha' : a+a ≤ A.card) (hb' : b+b ≤ B.card)
    (ρ : ℝ) (hr : (a:ℝ)/((A.card:ℝ)-a) ≤ ρ) (hs : (b:ℝ)/((B.card:ℝ)-b) ≤ ρ)
    (f : Pair α → ℝ) :
    variance (pick A B a b) (fun u => av (pick (A \ u.1) (B \ u.2) a b) f) ≤
      ρ^2 * variance (pick A B a b) f := by
  let X := A.powersetCard a
  let Y := B.powersetCard b
  let g := fun i j => av ((A \ i).powersetCard a) (fun l => f (l,j))
  let h := fun u : Pair α => av ((B \ u.2).powersetCard b) (g u.1)
  have he : (fun u : Pair α => av (pick (A \ u.1) (B \ u.2) a b) f) = h := by
    funext u
    rw [pick,av_prod]
    exact av_swap _ _ _
  rw [he,pick,var_prod,var_prod,mul_add]
  apply add_le_add
  · have hh : av X (fun i => variance Y (g i)) ≤ av X (fun i => variance Y (fun j => f (i,j))) := by
      rw [← av_disjoint A a a ha' (fun i => variance Y (fun j => f (i,j)))]
      exact av_mono fun i hi => var_avg (slice_ne _ (by rw [rem_card hi]; omega))
        (slice_ne _ (by omega)) (fun l j => f (l,j))
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    rw [← av_scale]
    exact av_mono fun i _ => slice_contract B b hb hb' ρ hs (g i)
  · have hh (i : Finset α) :
        av Y (fun j => h (i,j)) = av ((A \ i).powersetCard a)
          (fun l => av Y (fun m => f (l,m))) := by
      exact (av_disjoint B b b hb' (g i)).trans (av_swap _ _ (fun m l => f (l,m)))
    simp_rw [show ∀ i, av (B.powersetCard b) (fun j => h (i,j)) =
      av ((A \ i).powersetCard a) (fun l => av (B.powersetCard b) (fun m => f (l,m))) from hh]
    exact slice_contract A a ha ha' ρ hr _

theorem pick_joint (A B : Finset α) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ha' : a+a ≤ A.card) (hb' : b+b ≤ B.card)
    (ρ : ℝ) (hr : (a:ℝ)/((A.card:ℝ)-a) ≤ ρ) (hs : (b:ℝ)/((B.card:ℝ)-b) ≤ ρ)
    (f : Pair α → ℝ) (hf : BitOn (pick A B a b) f) :
    let p := av (pick A B a b) f
    p^2 - ρ*(p*(1-p)) ≤
      av (pick A B a b) (fun u => f u * av (pick (A \ u.1) (B \ u.2) a b) f) := by
  let X := pick A B a b
  let g := fun u : Pair α => av (pick (A \ u.1) (B \ u.2) a b) f
  have hn : X.Nonempty := pick_ne (by omega) (by omega)
  have hc := covariance_cs X hn f g
  have he : av X g = av X f := pick_disjoint A B a b a b ha' hb' f
  rw [he] at hc
  have hv := pick_variance A B a b ha hb ha' hb' ρ hr hs f
  have hn' := var_nn hn f
  have hρ : 0 ≤ ρ := le_trans (div_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (by exact_mod_cast (show a ≤ A.card by omega)))) hr
  have hl : av X f * av X f - av X (fun u => f u * g u) ≤ ρ * variance X f := by
    apply le_of_sq_le_sq _ (mul_nonneg hρ hn')
    rw [sub_sq_comm,mul_pow]
    nlinarith only [hc.trans (mul_le_mul_of_nonneg_left hv hn')]
  rw [(bit_mean hn hf).2.2] at hl
  change (av X f)^2 - ρ*(av X f*(1-av X f)) ≤ av X (fun u => f u * g u)
  linarith only [hl]

end
end ManickamMiklosSinghi.Profile
