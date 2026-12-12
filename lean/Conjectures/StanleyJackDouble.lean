import Conjectures.StanleyJackBulk

/-! An extra cell in a previously touched row. Its column is the only one
whose denominator still needs a lower hook after both Pieri steps. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Three (natPoly natural)

variable {p k q : Rows N} {s : Finset (Fin N)} {i t : Fin N}

private theorem leg_same (k : Rows N) (t i : Fin N) {c : ℕ} (h : c ≠ k t) :
    leg (addBoxes k {t}) i c = leg k i c := by
  unfold leg
  congr 1
  ext j
  by_cases hj : j=t
  · subst j
    simp [addBoxes,show c < k t + 1 ↔ c < k t by omega]
  · simp [addBoxes,hj]

private theorem same_column (p : Rows N) (s : Finset (Fin N)) (t : Fin N)
    (ht : t ∈ s) (hp : Monotone p) (hq : Monotone (addBoxes (addBoxes p s) {t}))
    (i : Fin N) (hi : i ∈ s) (he : (addBoxes p s) t < (addBoxes p s) i) :
    p t < p i ∧ lowHook (addBoxes p s) i (addBoxes p s t) = lowHook p i (p t) := by
  have hh (j : Fin N) : addBoxes p s t < addBoxes p s j ↔ p t < p j := by
    have hc : addBoxes p s t = p t+1 := by simp [addBoxes,ht]
    rw [hc]
    rcases lt_or_ge t j with hj|hj
    · have h := hq hj.le
      simp only [addBoxes,mem_singleton,hj.ne.symm,ht,↓reduceIte] at h
      by_cases hw : j ∈ s <;> simp [addBoxes,hw] at h ⊢; omega
    · have := hp hj
      by_cases hw : j ∈ s <;> simp [addBoxes,hw]; omega
  have hw : leg (addBoxes p s) i (addBoxes p s t) = leg p i (p t) := by
    unfold leg
    simp_rw [hh]
  refine ⟨(hh i).mp he,?_⟩
  rw [lowHook,hw,lowHook]
  simp only [addBoxes,ht,hi,↓reduceIte]
  congr 1
  omega

private theorem double_moved (p : Rows N) (s : Finset (Fin N)) (t : Fin N)
    (ht : t ∈ s) (hp : Monotone p) (hq : Monotone (addBoxes (addBoxes p s) {t}))
    (i : Fin N) (hi : i ∈ s) (hne : i ≠ t) :
    let k := addBoxes p s
    let q := addBoxes k {t}
    lows p i * highs q i * (rowHooks k i / rowHooks q i) ∈ natPoly := by
  let k := addBoxes p s
  let q := addBoxes k {t}
  have hw : q i = k i := by simp [q,addBoxes,hne,k]
  have h₁ := lows_ne k i
  have h₂ := lows_ne q i
  have h₃ := highs_ne q i
  have he : lows p i * highs q i * (rowHooks k i / rowHooks q i) =
      highs k i * (lows p i * lows q i / lows k i) := by
    rw [row_ratio,row_ratio]
    field_simp
  change lows p i * highs q i * _ ∈ natPoly
  rw [he]
  refine natPoly.mul_mem (highs_mem k i) ?_
  have hsame (c : ℕ) (hc : c ≠ k t) : lowHook q i c = lowHook k i c := by
    rw [lowHook,hw,leg_same k t i hc]; rfl
  by_cases hc : k t < k i
  · obtain ⟨hlt,hm⟩ := same_column p s t ht hp hq i hi hc
    obtain ⟨a,ha,ha'⟩ := Leaves.pick (s := range (p i)) (v := lowHook p i)
      (fun _ _ => lin_mem _ _) (mem_range.mpr hlt)
    change lows p i = a * lowHook p i (p t) at ha'
    have hprod : lows p i * lows q i = a * lowHook q i (k t) * lows k i := by
      rw [ha',← hm]
      change (a * lowHook k i (k t)) * _ = _
      unfold lows
      have hprod' : (∏ c ∈ (range (k i)).erase (k t), lowHook q i c) =
          ∏ c ∈ (range (k i)).erase (k t), lowHook k i c :=
        prod_congr rfl fun c h => hsame c (mem_erase.mp h).1
      rw [hw,← mul_prod_erase _ (lowHook q i) (mem_range.mpr hc),
        ← mul_prod_erase _ (lowHook k i) (mem_range.mpr hc),
        hprod']
      ring
    rw [hprod,mul_div_cancel_right₀ _ h₁]
    exact natPoly.mul_mem ha (lin_mem ..)
  · have eq : lows q i = lows k i := by
      rw [lows,lows,hw]
      exact prod_congr rfl fun c h => hsame c (fun he => hc (he ▸ mem_range.mp h))
    rw [eq,mul_div_cancel_right₀ _ h₁]
    exact lows_mem p i

theorem double_bulk (p : Rows N) (s : Finset (Fin N)) (t : Fin N)
    (ht : t ∈ s) (hp : Monotone p) (hk : Monotone (addBoxes p s))
    (hq : Monotone (addBoxes (addBoxes p s) {t})) :
    let k := addBoxes p s
    let q := addBoxes k {t}
    H p * H' q * U p s * U k {t} ∈ natPoly := by
  let k := addBoxes p s
  let q := addBoxes k {t}
  change H p * H' q * U p s * U k {t} ∈ natPoly
  rw [H_lows,show H' q = ∏ i, highs q i from rfl,up_hooks p s hp hk,up_hooks k {t} hk hq,
    hookPieri,hookPieri,← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  refine natPoly.prod_mem fun i _ => ?_
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi,mul_one]
    by_cases he : i=t
    · rw [ite_eq_left (mem_singleton.mpr he),mul_one]
      exact natPoly.mul_mem (lows_mem ..) (highs_mem ..)
    · rw [ite_eq_right (mt mem_singleton.mp he)]
      exact double_moved p s t ht hp hq i hi he
  · have he : i ≠ t := fun h => hi (h.symm ▸ ht)
    rw [ite_eq_right hi,ite_eq_right (mt mem_singleton.mp he),
      row_ratio,row_ratio,row_ratio]
    have h₁ := lows_ne p i
    have h₂ := lows_ne k i
    have h₃ := highs_ne k i
    have h₄ := lows_ne q i
    have h₅ := highs_ne q i
    change lows p i * highs q i * (highs p i / lows p i / (highs k i / lows k i)) *
      (highs k i / lows k i / (highs q i / lows q i)) ∈ natPoly
    convert natPoly.mul_mem (highs_mem p i) (lows_mem q i) using 1
    field_simp

theorem nonvertical (r n : ℕ) (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N)
    (hv : ∀ s, addBoxes p s ≠ q) :
    Power.scalar α (Power.mul (Power.near α r) (scaled n p))
      (scaled (r+2+n) q) ∈ natPoly := by
  have h₀ : strip p q (r+2) = 0 := by
    unfold strip
    simp [hv]
  rw [near_pieri _ _ hp hq hn,h₀,mul_zero,sub_zero,two_sum,mul_sum,mul_sum]
  refine natPoly.sum_mem fun t _ => ?_
  split
  · rename_i h
    obtain ⟨he,hk⟩ := h
    unfold strip
    rw [sum_mul,mul_sum,mul_sum]
    refine natPoly.sum_mem fun s _ => ?_
    split
    · rename_i h
      have hh := h.2
      have ho : addBoxes (addBoxes p s) {t} = q := by rw [hh,he]
      have ht : t ∈ s := by
        by_contra ht
        apply hv (insert t s)
        rw [← ho]
        funext i
        by_cases hi : i = t <;> simp [addBoxes,hi,ht]
      have hc := double_bulk p s t ht (mem_shapes.mp hp).1 (by rw [hh]; exact hk)
        (by rw [ho]; exact (mem_shapes.mp hq).1)
      dsimp only at hc
      rw [ho,hh] at hc
      convert natPoly.mul_mem (natural (Nat.factorial r))
        (natPoly.mul_mem (natPoly.add_mem
          (natPoly.add_mem Three.alpha_mem (natural r)) natPoly.one_mem) hc) using 1
      unfold Three.alpha α
      ring
    · simp [natPoly.zero_mem]
  · simp [natPoly.zero_mem]

end
end StanleyJackNearPieri.Exchange
