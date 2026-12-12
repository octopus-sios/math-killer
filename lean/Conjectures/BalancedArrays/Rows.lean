import Conjectures.BalancedArrays.Margins

/-! Row removal, exact support, exchangeability and the empty-row bound. -/
namespace BalancedArrays
noncomputable section
open Finset
open scoped Classical
variable {d n r : ℕ}

theorem bit_bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> simp [bit]

theorem valid_cons (v : Fin d → ℤ) (s : Row d) (A : Matrix01 n d) :
    valid r v (Fin.cons s A) ↔ weight s ≤ r ∧ valid r (v - bits s) A := by
  simp only [valid, column, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.forall_fin_succ, Pi.sub_apply]
  have h (i : Fin d) : bits s i + ∑ j, bits (A j) i = v i ↔
      (∑ j, bits (A j) i) = v i - bits s i := by omega
  simp only [h]
  tauto

def Feasible (n r : ℕ) (v : Fin d → ℤ) : Prop :=
  (∀ i, 0 ≤ v i ∧ v i ≤ n) ∧ ∑ i, v i ≤ (n:ℤ)*r

theorem valid.feasible {v : Fin d → ℤ} {A : Matrix01 n d} (h : valid r v A) :
    Feasible n r v := by
  constructor
  · intro i
    rw [← h.1 i]
    exact ⟨sum_nonneg fun j _ => (bit_bounds _).1,
      by simpa [column] using sum_le_card_nsmul univ (fun j => bits (A j) i) 1 (fun j _ => (bit_bounds _).2)⟩
  have he : ∑ i, v i = ∑ j, weight (A j) := by
    simp_rw [← h.1, column, weight]
    rw [sum_comm]
  rw [he]
  simpa using sum_le_card_nsmul univ (fun j => weight (A j)) (r:ℤ) (fun j _ => h.2 j)

/-- Greedy row: include all saturated columns, then fill up to the cap
with other columns of positive residual demand. -/
theorem Feasible.fill {v : Fin d → ℤ} (h : Feasible n r v) :
    ∃ A : Matrix01 n d, valid r v A := by
  induction n generalizing v with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun j => Fin.elim0 j⟩
    intro i
    have := h.1 i
    simp [column]; omega
  | succ n ih =>
    let S := univ.filter (fun i => v i = n + 1)
    let P := univ.filter (fun i => 0 < v i)
    have hS (i) : i ∈ S ↔ v i = n + 1 := by simp [S]
    have hP (i) : i ∈ P ↔ 0 < v i := by simp [P]
    have hsp : S ⊆ P := by
      intro i hi
      rw [hP, (hS i).mp hi]
      omega
    have hs : S.card ≤ r := by
      have hh : (↑(n+1) : ℤ) * S.card ≤ ↑(n+1) * (r:ℤ) := by
        refine le_trans ?_ h.2
        have eq : (↑(n+1) : ℤ) * S.card = ∑ i ∈ S, v i := by
          calc
            _ = ∑ _ ∈ S, ((n:ℤ)+1) := by simp [mul_comm]
            _ = _ := sum_congr rfl fun i hi => ((hS i).mp hi).symm
        rw [eq]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => (h.1 i).1
      exact_mod_cast le_of_mul_le_mul_left hh (by positivity)
    obtain ⟨B,hSB,hBP,hB⟩ := exists_subsuperset_card_eq hsp
      (le_min hs (card_le_card hsp)) (min_le_right r P.card)
    let s : Row d := fun i => decide (i ∈ B)
    have hb (i) : bits s i = if i ∈ B then 1 else 0 := by simp [bits,bit,s]
    have hw : weight s = B.card := by simp [weight, hb]
    have hw' : weight s ≤ r := by rw [hw,hB]; exact_mod_cast min_le_left _ _
    have hf : Feasible n r (v - bits s) := by
      constructor
      · intro i
        rw [Pi.sub_apply,hb]
        have := h.1 i
        split
        · rename_i hi
          have := (hP i).mp (hBP hi)
          omega
        · rename_i hi
          have hn : v i ≠ n + 1 := fun e => hi (hSB ((hS i).mpr e))
          omega
      simp only [Pi.sub_apply, sum_sub_distrib]
      change ∑ i, v i - weight s ≤ _
      rw [hw, hB]
      rcases le_total r P.card with hr|hr
      · rw [min_eq_left hr]
        have ht := h.2
        push_cast at ht
        linarith
      rw [min_eq_right hr]
      have he : ∑ i, v i = ∑ i ∈ P, v i :=
        (sum_subset (subset_univ P) fun i _ hi => by
          rw [hP] at hi
          have := h.1 i
          omega).symm
      rw [he]
      have hu := sum_le_card_nsmul P v ((n:ℤ)+1) (fun i _ => by have := h.1 i; omega)
      rw [nsmul_eq_mul] at hu
      nlinarith [mul_le_mul_of_nonneg_left (show (P.card:ℤ) ≤ r by exact_mod_cast hr)
        (Int.natCast_nonneg n)]
    obtain ⟨A,hA⟩ := ih hf
    exact ⟨Fin.cons s A, (valid_cons v s A).mpr ⟨hw',hA⟩⟩

theorem C_pos {v : Fin d → ℤ} : 0 < C n r v ↔ Feasible n r v := by
  constructor
  · contrapose!
    intro h
    have hn (A : Matrix01 n d) : ¬valid r v A := fun hv => h hv.feasible
    simp [C, hn]
  intro h
  obtain ⟨A,hA⟩ := h.fill
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨A, mem_univ _, by simp [hA]⟩

theorem a_pos (hd : 0 < d) (hr : r ≤ d) (n k : ℕ) :
    0 < a n d r k ↔ k ≤ n*r/d := by
  rw [a, C_pos, Nat.le_div_iff_mul_le hd]
  simp [Feasible, mul_comm (d:ℤ)]
  constructor
  · intro h; exact_mod_cast h.2
  exact fun h => ⟨fun _ => le_of_mul_le_mul_right (le_trans h (Nat.mul_le_mul_left n hr)) hd,
    by exact_mod_cast h⟩

theorem a_zero (n d r : ℕ) : a n d r 0 = 1 := by
  let Z : Matrix01 n d := fun _ _ => false
  have hz : valid r (fun _ : Fin d => (0:ℕ)) Z := by
    simp [valid,column,weight,Z,bits,bit]
  rw [a,C,sum_eq_single Z]
  · exact ite_eq_left hz
  · intro A _ hA
    rw [ite_eq_right]
    intro h
    apply hA
    ext j i
    change A j i = false
    cases he : A j i with
    | false => rfl
    | true =>
      have hp : 0 < column A i :=
        sum_pos' (fun _ _ => (bit_bounds _).1) ⟨j,mem_univ _,by simp [bits,bit,he]⟩
      rw [h.1 i] at hp
      simp at hp
  simp

/-- Count with a weight depending on one distinguished row. -/
def markRow (r : ℕ) (v : Fin d → ℤ) (j : Fin n) (F : Row d → ℤ) : ℤ :=
  ∑ A : Matrix01 n d, if valid r v A then F (A j) else 0

theorem mark_remove (n r : ℕ) (v : Fin d → ℤ) (F : Row d → ℤ) :
    markRow r v (0 : Fin (n+1)) F =
    ∑ s : Row d, if weight s ≤ r then F s * C n r (v - bits s) else 0 := by
  unfold markRow
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Row d)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  change (∑ A : Matrix01 n d, if valid r v (Fin.cons s A) then F ((Fin.cons s A : Matrix01 (n+1) d) 0) else 0) = _
  by_cases hs : weight s ≤ r <;> simp [valid_cons, hs, C]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem mark_exchange (r : ℕ) (v : Fin d → ℤ) (i j : Fin n) (F : Row d → ℤ) :
    markRow r v i F = markRow r v j F := by
  let e := Equiv.swap i j
  unfold markRow
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Row d)))
  intro A
  have hv : valid r v A ↔ valid r v (A ∘ e.symm) := by
    have hcol (k) : column (A ∘ e.symm) k = column A k :=
      e.symm.sum_comp (fun j => bits (A j) k)
    simp only [valid, hcol]
    exact and_congr_right fun _ => (e.symm.forall_congr_right).symm
  rw [hv]
  congr 1
  simp [e]

theorem mark_hit (n r : ℕ) (v : Fin d → ℤ) (i : Fin d) :
    (↑n+1:ℤ) * markRow r v (0 : Fin (n+1)) (fun s => bits s i) = v i * C (n+1) r v := by
  let F := fun s : Row d => bits s i
  calc
    _ = ∑ j : Fin (n+1), markRow r v j F := by
      simp_rw [fun j => mark_exchange r v j 0 F]
      simp [F, add_mul]
    _ = _ := by
      simp only [markRow, F, C, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      split
      · rename_i hv
        simpa [hv,column] using hv.1 i
      · simp

end
end BalancedArrays
