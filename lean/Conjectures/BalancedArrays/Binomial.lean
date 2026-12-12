import Conjectures.BalancedArrays.Pair

/-! No row restriction: the exact binomial power and degree. -/
namespace BalancedArrays
noncomputable section
open Finset
open scoped Classical

def supp {n d : ℕ} (A : Matrix01 n d) (i : Fin d) : Finset (Fin n) :=
  univ.filter (fun j => A j i)

theorem column_card {n d : ℕ} (A : Matrix01 n d) (i : Fin d) :
    column A i = (supp A i).card := by simp [column,bits,bit,supp]

theorem weight_le {d : ℕ} (s : Row d) : weight s ≤ d := by
  simpa [weight] using sum_le_card_nsmul univ (bits s) 1 (fun _ _ => (bit_bounds _).2)

theorem full_count (n d k : ℕ) : a n d d k = n.choose k ^ d := by
  let S := (univ : Finset (Fin n)).powersetCard k
  let T := {A : Matrix01 n d // valid d (fun _ => k) A}
  let toS : T → (Fin d → ↥S) := fun A i => ⟨supp A.val i,by
    have hh := A.property.1 i
    rw [column_card] at hh
    change (↑(supp A.val i).card : ℤ) = ↑k at hh
    exact mem_powersetCard.mpr ⟨subset_univ _, by exact_mod_cast hh⟩⟩
  have hi : Function.Injective toS := by
    intro A B he
    apply Subtype.ext
    ext j i
    have he' : supp A.val i = supp B.val i := congrArg Subtype.val (congrFun he i)
    have hh := Finset.ext_iff.mp he' j
    simpa [supp] using hh
  have hs : Function.Surjective toS := by
    intro f
    let A : Matrix01 n d := fun j i => decide (j ∈ (f i).val)
    have he (i) : supp A i = (f i).val := by ext j; simp [supp,A]
    have hv : valid d (fun _ => k) A := by
      refine ⟨?_,fun _ => weight_le _⟩
      intro i
      rw [column_card,he,(mem_powersetCard.mp (f i).property).2]
    exact ⟨⟨A,hv⟩,funext fun i => Subtype.ext (he i)⟩
  rw [a_card,Nat.card_eq_fintype_card,Fintype.card_congr (Equiv.ofBijective toS ⟨hi,hs⟩),
    Fintype.card_pi_const]
  simp [S]

namespace Complete
variable {d n : ℕ}

theorem params (hd : 0 < d) : Params d d := ⟨hd,le_rfl⟩

theorem deg (hd : 0 < d) (n : ℕ) : (P n d d).natDegree = n := by
  rw [(params hd).deg,D,Nat.mul_div_cancel _ hd]

theorem coeff (hd : 0 < d) (n k : ℕ) :
    (P n d d).coeff k = (n.choose k:ℝ)^d := by
  rw [(params hd).coeff,full_count,Nat.cast_pow]

end Complete
end
end BalancedArrays
