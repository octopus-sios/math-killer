import Conjectures.StanleyJackNearShape
import Conjectures.StanleyJackClassical
import Conjectures.StanleyJackReflection
import Conjectures.StanleyJackQuartet

/-! Both near-Pieri families for ordinary LR multiplicity at most three. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Three (natPoly)
open Power

theorem small_lr (r n : ℕ) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N) {m : ℚ}
    (hlr : LR r p q (coefficient r n p q) m) (hm : m ≤ 3) :
    coefficient r n p q ∈ natPoly := by
  refine quartet_product r n hp hq hn ?_
  rintro s rfl
  rw [lr_unique hlr (lr_vertical _ _ _ hp hq hn)] at hm
  have ht := sub_le_iff_le_add.mp hm
  norm_num at ht
  exact_mod_cast ht

theorem row_positive (r n : ℕ) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N)
    (hc : coefficient r n p q ∈ natPoly) :
    rowCoefficient r n (flipRows p) (flipRows q) ∈ natPoly := by
  rw [rowCoefficient,near_dual r n hn hp hq]
  exact positive_dual r n hp hq hn hc

theorem small_row_lr (r n : ℕ) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N) {m : ℚ}
    (hlr : LR r p q (rowCoefficient r n p q) m) (hm : m ≤ 3) :
    rowCoefficient r n p q ∈ natPoly := by
  have ht := flip_shape hp (by omega)
  have hu := flip_shape hq (by omega)
  have he := flip_twice_shape hp (by omega)
  have hf := flip_twice_shape hq (by omega)
  suffices rowCoefficient r n (flipRows (flipRows p)) (flipRows (flipRows q)) ∈ natPoly by
    rwa [he,hf] at this
  apply row_positive _ _ ht hu hn
  refine quartet_product _ _ ht hu hn ?_
  intro s hs
  have hw : LR r (flipRows p) (flipRows q) (coefficient r n (flipRows p) (flipRows q))
      (((s.image (flipRows p)).card:ℚ)-1) := by
    rw [← hs]
    exact lr_vertical r n s ht (by rw [hs]; exact hu) hn
  have hx := transfer_lr _ _ ht hu hn hw
  rw [he,hf] at hx
  rw [lr_unique hlr hx] at hm
  have hd := sub_le_iff_le_add.mp hm
  norm_num at hd
  exact_mod_cast hd

/-- All three arguments are integral Jack vectors from the general
construction, with the input hook specified by the actual diagram. -/
theorem near_products (r n : ℕ) {p q v : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hv : v ∈ shapes N (r+2)) (hn : r+2+n+(r+2+n) ≤ N)
    (hook : NearShape r v ∨ NearShape r (flipRows v)) {m : ℚ}
    (hlr : LR r p q (scalar α (Power.mul (scaled (r+2) v) (scaled n p))
      (scaled (r+2+n) q)) m) (hm : m ≤ 3) :
    scalar α (Power.mul (scaled (r+2) v) (scaled n p)) (scaled (r+2+n) q) ∈ natPoly := by
  rcases hook with h|h
  · rw [← jack_near _ (by omega) hv h] at hlr ⊢
    exact small_lr r n hp hq hn hlr hm
  · have he := jack_near_row r (by omega) (flip_shape hv (by omega)) h
    rw [flip_twice_shape hv (by omega)] at he
    rw [← he] at hlr ⊢
    exact small_row_lr r n hp hq hn hlr hm

end
end StanleyJackNearPieri.Exchange
