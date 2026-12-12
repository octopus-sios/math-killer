import Conjectures.StanleyJackVacuum

/-!
# The scalar exchange kernel for vertical Pieri steps

On a set of unchanged rows, sum over all ways to move a subset in both
steps. Reversing the orientation exchanges up/down with down/up, at
the cost of convolution with the vacuum (a)_j/j!. A tail of k zero
rows suffices for coefficients through degree k.

The key is the common recurrence. A deleted interior tail coordinate
has zero residue, while deleting the highest tail coordinate also
lowers the required degree by one. No generic-simplicity assumption
on a Laplace–Beltrami spectrum is involved.
-/

namespace StanleyJackNearPieri.Exchange

open Finset
variable {K : Type*} [Field K]

def contract (a : K) (m : ℕ) (φ : ℕ → K) (i : ℕ) :=
  ∑ j ∈ range (m+1), vac a j * φ (i+j)

theorem contract_cut (a : K) (m n : ℕ) (φ : ℕ → K) (hc : Cut n φ) :
    Cut n (contract a m φ) := by
  intro i hi
  exact sum_eq_zero fun j _ => by rw [hc _ (show n < i+j by omega), mul_zero]

theorem contract_bump (a : K) (m : ℕ) (φ : ℕ → K) :
    bump (contract a m φ) = contract a m (bump φ) := by
  funext i
  simp only [bump, contract, show ∀ j, i+1+j = i+j+1 by intro j; omega]

private theorem contract_zero (a : K) (m n : ℕ) (hm : n ≤ m)
    (φ : ℕ → K) (hc : Cut n φ) :
    contract a m φ 0 = ∑ j ∈ range (n+1), vac a j * φ j := by
  simp only [contract, zero_add]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hm))
  intro j _ hj
  rw [hc j (by simp at hj; omega), mul_zero]

variable [DecidableEq K] [CharZero K]

omit [CharZero K] in
private theorem delete_tail (q : ℕ) (s : Finset K) (ht : tail K (q+1) ⊆ s)
    (y : K) (hy : y ∉ tail K q) : tail K q ⊆ s.erase y := by
  intro z hz
  exact mem_erase.mpr ⟨fun h => hy (h ▸ hz), ht (tail_mono (Nat.le_succ q) hz)⟩

private theorem residue_step (a : K) (ha : Generic a) (m n : ℕ) (hm : n ≤ m)
    (s : Finset K) (ht : tail K n ⊆ s) (φ : ℕ → K) (hc : Cut n φ)
    (x y : K)
    (ih : ∀ q, q ≤ m → tail K q ⊆ s.erase y → Cut q (bump φ) →
      Z a (a-1) (-1) (s.erase y) (bump φ) =
        Z (-a) (a-1) (a-1) (s.erase y) (contract a m (bump φ))) :
    residue a (a-1) (-1) (s.erase y) x y * Z a (a-1) (-1) (s.erase y) (bump φ) =
      residue (-a) (a-1) (a-1) (s.erase y) x y *
        Z (-a) (a-1) (a-1) (s.erase y) (bump (contract a m φ)) := by
  have he := residue_flip a (a-1) (-1) (s.erase y) x y
  rw [show -1+a = a-1 by ring] at he
  rw [he, contract_bump]
  cases n with
  | zero =>
    rw [ih 0 (Nat.zero_le m) (by simp [tail]) (fun i _ => hc (i+1) (Nat.succ_pos i))]
  | succ q =>
    by_cases h : y ∈ tail K q
    · rw [internal a ha q s ht x y h, zero_mul, zero_mul]
    rw [ih q (by omega) (delete_tail q s ht y h) (fun i hi => hc (i+1) (by omega))]

theorem exchange (a : K) (ha : Generic a) (m n : ℕ) (hm : n ≤ m)
    (s : Finset K) (hs : Clean a (-1) s) (ht : tail K n ⊆ s)
    (φ : ℕ → K) (hc : Cut n φ) :
    Z a (a-1) (-1) s φ = Z (-a) (a-1) (a-1) s (contract a m φ) := by
  induction s using Finset.strongInductionOn generalizing n φ with
  | _ s ih =>
    by_cases h : s ⊆ tail K n
    · rw [Subset.antisymm h ht, vacuum_up a ha, vacuum_down a ha,
        contract_zero a m n hm φ hc]
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h
    let r := s.erase x
    have hr : r ⊂ s := erase_ssubset hx
    have he : insert x r = s := insert_erase hx
    have ht' : tail K n ⊆ r :=
      fun z hz => mem_erase.mpr ⟨fun hh => hx' (hh ▸ hz),ht hz⟩
    have hv : Clean a (-1) (insert x r) := he.symm ▸ hs
    have hw := hv.flip
    rw [show -1+a = a-1 by ring] at hw
    have hn : x ∉ r := notMem_erase x s
    have hc' : Cut n (bump φ) := fun i hi => hc _ (show n < i+1 by omega)
    have h₁ := ih r hr n hm (hs.sub hr.1) ht' φ hc
    have h₂ := ih r hr n hm (hs.sub hr.1) ht' (bump φ) hc'
    rw [← contract_bump] at h₂
    rw [← he, recurrence _ _ _ _ _ _ ha.nonzero hn hv,
      recurrence _ _ _ _ _ _ (neg_ne_zero.mpr ha.nonzero) hn hw,
      boundary_up a ha n r ht' φ hc, boundary_down a ha n r ht' _ (contract_cut a m n φ hc),
      mul_zero, mul_zero, h₁, h₂]
    congr 1
    refine sum_congr rfl fun y _ => residue_step a ha m n hm r ht' φ hc x y ?_
    have hsub : r.erase y ⊂ s := lt_of_le_of_lt (erase_subset y r) hr
    exact fun q hq hqt => ih _ hsub q hq (hs.sub hsub.1) hqt (bump φ)

end StanleyJackNearPieri.Exchange
