import Conjectures.ManickamMiklosSinghi.SurplusGap

/-! Compactness transfer to the restricted MMS conjecture.
Nonnegative, rather than zero, total is enough. -/

namespace ManickamMiklosSinghi.Sampling
open Finset Bernoulli SevenK
noncomputable section

/-- Subtract the common negative value, then normalize by the actual
total. This can only make the collecting condition more stringent. -/
theorem rescale {m n k : ℕ} (hm : m < n) (x : Fin n → ℝ)
    (hx : 0 ≤ ∑ i,x i) (hcnt : (univ.filter fun i => 0 ≤ x i).card = m)
    (hneg : ∀ i j, x i < 0 → x j < 0 → x i = x j) :
    ∃ (e : Fin m ↪ Fin n) (w : Fin m → ℝ),
      (∀ i,0 ≤ w i) ∧ (∑ i,w i = 1) ∧
        ∀ S : Finset (Fin n), S.card = k →
          (k:ℝ)/n ≤ (∑ i ∈ support (pattern e S),w i) → 0 ≤ ∑ i ∈ S,x i := by
  let A := univ.filter fun i => 0 ≤ x i
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨j,hj⟩ : ∃ j,x j < 0 := by
    by_contra! h
    simp [h] at hcnt
    omega
  let y := fun i => x i-x j
  have hz (i) (hi : i ∉ A) : y i = 0 := by
    have hu : x i < 0 := lt_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact sub_eq_zero.mpr (hneg _ _ hu hj)
  let M := ∑ i,y i
  have hb : (n:ℝ)*(-x j) ≤ M := by
    simp only [M,y,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    linarith
  have hM : 0 < M := (mul_pos hn (neg_pos.mpr hj)).trans_le hb
  let e := (A.orderEmbOfFin hcnt).toEmbedding
  have he : univ.map e = A := A.map_orderEmbOfFin_univ hcnt
  let w := fun i => y (e i)/M
  have hs (S : Finset (Fin n)) :
      ∑ i ∈ support (pattern e S),w i = (∑ i ∈ S,y i)/M := by
    have he' : (support (pattern e S)).map e = S ∩ A := by
      rw [← he]
      ext i
      simp only [mem_map,mem_inter,mem_univ,true_and,support,pattern,mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨hq,q,rfl⟩
      · rintro ⟨h,⟨q,rfl⟩⟩
        exact ⟨q,h,rfl⟩
    have hs' : ∑ i ∈ S ∩ A,y i = ∑ i ∈ S,y i :=
      sum_subset inter_subset_left fun i hi ho => hz i (fun h => ho (mem_inter.mpr ⟨hi,h⟩))
    rw [← hs',← he',sum_map,sum_div]
  refine ⟨e,w,?_,?_,?_⟩
  · intro i
    have hi : e i ∈ A := he ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
    exact div_nonneg (sub_nonneg.mpr (hj.le.trans (mem_filter.mp hi).2)) hM.le
  · have hh : support (pattern e univ) = univ := by ext; simp [support,pattern]
    have hh' := hs univ
    rw [hh] at hh'
    rw [hh']
    exact div_self hM.ne'
  · intro S hc hw
    rw [hs,div_le_div_iff₀ hn hM] at hw
    have hh := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)).trans hw
    simp only [y,sum_sub_distrib,sum_const,nsmul_eq_mul,hc] at hh
    exact nonneg_of_mul_nonneg_right (by nlinarith only [hh] : 0 ≤ (n:ℝ)*(∑ i ∈ S,x i)) hn

/-- For a fixed number of exceptional sites only a strict Bernoulli
surplus on [1/7, q] is needed. The cutoff is on n alone. -/
theorem transfer_fixed {m : ℕ} (q : ℝ) (hq : q ≤ 1/3) (sur : Surplus m q) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 0 < k → (k:ℝ)/n ≤ q →
      ∀ x : Fin n → ℝ, 0 ≤ ∑ i,x i →
      (univ.filter fun i => 0 ≤ x i).card = m →
      (∀ i j, x i < 0 → x j < 0 → x i = x j) →
      (n-1).choose (k-1) ≤ (nonnegKSubsets n k x).card := by
  obtain ⟨δ,hδ,hgap⟩ := uniform_gap (by linarith : q ≤ 1) sur
  let η := δ/((m:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((m:ℝ)/η)
  refine ⟨N + 7*(m+1),?_⟩
  intro n k hn hk hq' x hx hc hneg
  by_cases hb : 7*k ≤ n
  · exact mms_seven_k n k hk hb x hx
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let p := (k:ℝ)/n
  have hp : 1/7 ≤ p := (le_div_iff₀ hn').mpr (by
    have hh : (n:ℝ) ≤ 7*k := by exact_mod_cast (show n ≤ 7*k by omega)
    linarith)
  have hm : m ≤ k := by omega
  have hkn : 3*k ≤ n := by
    have h := (div_le_iff₀ hn').mp (hq'.trans hq)
    exact_mod_cast (show 3*(k:ℝ) ≤ n by linarith)
  obtain ⟨e,w,hw,hs,hwin⟩ := rescale (m:=m) (k:=k) (by omega) x hx hc hneg
  by_cases h : ∀ i,w i ≤ p
  · have hb' : |p*n-k| + m ≤ η*((n:ℝ)-m) := by
      have hh := (div_lt_iff₀ hη).mp hN
      have hN' : (N:ℝ)+m ≤ n := by exact_mod_cast (show N+m ≤ n by omega)
      rw [show p*n=k from div_mul_cancel₀ _ hn'.ne',sub_self,abs_zero,zero_add]
      nlinarith only [hh,mul_le_mul_of_nonneg_right hN' hη.le]
    let F := winSet p w
    have hE := compare univ k e (fun _ => mem_univ _) hm
      (by rw [card_univ,Fintype.card_fin]; omega) p η (by linarith only [hp])
      (by linarith only [hq,hq']) hη.le (by simpa using hb')
      (fun v => ind (v ∈ F)) (fun v => ind_bounds _)
    have hδ' : (m:ℝ)*η ≤ δ := by
      unfold η
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)]
      linarith
    have hl := hgap p w hp hq' hw hs h
    have hscore : p ≤ av (univ.powersetCard k) (score x) := by
      apply le_trans (b := av (univ.powersetCard k) (fun S => ind (pattern e S ∈ F)))
      · change p + δ ≤ E p (fun v => ind (v ∈ F)) at hl
        linarith only [hl,hE,hδ']
      · apply av_mono
        intro S hS
        by_cases hv : pattern e S ∈ F
        · have hh := hwin S (mem_powersetCard.mp hS).2 (mem_filter.mp hv).2.le
          simp [ind,hv,score,nonnegInd,hh]
        · simp only [ind,hv,ite_false,score,nonnegInd]
          split <;> norm_num
    rw [score_count,card_univ,Fintype.card_fin] at hscore
    have ht := (le_div_iff₀ (by exact_mod_cast Nat.choose_pos (show k ≤ n by omega) :
      (0:ℝ) < n.choose k)).mp hscore
    have hh : ((n-1).choose (k-1):ℝ) = p*(n.choose k:ℝ) := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      unfold p
      rw [Nat.succ_sub_one,Nat.succ_sub_one,div_mul_eq_mul_div,eq_div_iff hn'.ne',mul_comm,
        mul_comm (↑(b+1):ℝ)]
      exact_mod_cast Nat.add_one_mul_choose_eq a b
    rw [← hh] at ht
    exact_mod_cast ht
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [← star_card hk (e i)]
    apply card_le_card
    intro S hS
    obtain ⟨hK,hSi⟩ := mem_filter.mp hS
    refine mem_filter.mpr ⟨hK,hwin S (mem_powersetCard.mp hK).2 (hi.le.trans ?_)⟩
    exact single_le_sum (fun j _ => hw j) (show i ∈ support (pattern e S) by
      simp [support,pattern,hSi])

end
end ManickamMiklosSinghi.Sampling
