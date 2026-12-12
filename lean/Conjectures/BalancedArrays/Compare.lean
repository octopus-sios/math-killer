import Conjectures.BalancedArrays.Rows

/-! Sharp height comparisons and the cost of imposing an empty row. -/
namespace BalancedArrays
noncomputable section
open Finset Orient
open scoped Classical
variable {d n r : ℕ}

theorem mark_miss (n r : ℕ) (v : Fin d → ℤ) (i : Fin d) :
    (↑n+1:ℤ) * markRow r v (0 : Fin (n+1)) (fun s => 1 - bits s i) =
      (n+1-v i) * C (n+1) r v := by
  have he : markRow r v (0 : Fin (n+1)) (fun s => 1 - bits s i) =
      C (n+1) r v - markRow r v (0 : Fin (n+1)) (fun s => bits s i) := by
    simp only [markRow, C, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, ← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    split <;> simp
  rw [he, mul_sub, mark_hit, sub_mul]

theorem miss_step (n r : ℕ) (v : Fin d → ℤ) (i : Fin d) :
    (n+1-v i) * C (n+1) r v * C n r (v+e i) ≤
      (n-v i) * C (n+1) r (v+e i) * C n r v := by
  rw [show (n:ℤ)-v i = n+1-(v+e i) i by simp [e], ← mark_miss, ← mark_miss,
    mul_assoc, mul_assoc ((n:ℤ)+1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mark_remove, mark_remove, sum_mul, sum_mul]
  apply sum_le_sum
  intro s _
  by_cases hs : weight s ≤ r
  · rw [ite_eq_left hs, ite_eq_left hs, mul_assoc, mul_assoc, add_sub_right_comm]
    cases he : s i with
    | true => simp [bits,bit,he]
    | false =>
      apply mul_le_mul_of_nonneg_left _ (by simp [bits,bit,he])
      exact_mod_cast margins n r (v:=v-bits s) (w:=v) i
        (fun j => sub_le_self _ (bit_bounds _).1) (by simp [bits,bit,he])
  simp [hs]

theorem hit_step (n r : ℕ) (v : Fin d → ℤ) (i : Fin d) :
    (v i+2) * C (n+1) r (v+e i+1) * C n r v ≤
      (v i+1) * C (n+1) r (v+1) * C n r (v+e i) := by
  rw [show v i+2 = (v+e i+1) i by simp [e]; ring, show v i+1 = (v+1) i by simp,
    ← mark_hit, ← mark_hit, mul_assoc, mul_assoc ((n:ℤ)+1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mark_remove, mark_remove, sum_mul, sum_mul]
  apply sum_le_sum
  intro s _
  by_cases hs : weight s ≤ r
  · rw [ite_eq_left hs, ite_eq_left hs, mul_assoc, mul_assoc,
      show v+e i+1-bits s = v+1-bits s+e i by abel]
    cases he : s i with
    | false => simp [bits,bit,he]
    | true =>
      apply mul_le_mul_of_nonneg_left _ (bit_bounds _).1
      rw [mul_comm, mul_comm (C n r (v+1-bits s) : ℤ)]
      exact_mod_cast margins n r (v:=v) (w:=v+1-bits s) i
        (fun j => by simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply];
                     have : bits s j ≤ 1 := (bit_bounds _).2
                     omega) (by simp [bits,bit,he])
  simp [hs]

private def path (k : ℕ) (S : Finset (Fin d)) (i : Fin d) : ℤ :=
  k + if i ∈ S then 1 else 0

private theorem path_pos {k : ℕ} (h : 0 < a n d r (k+1)) (S : Finset (Fin d)) :
    0 < C n r (path k S) := by
  have hh := C_pos.mp h
  have he (i : Fin d) : path k S i ≤ ((k+1:ℕ):ℤ) := by unfold path; split <;> omega
  exact C_pos.mpr ⟨fun i => ⟨by unfold path; split <;> omega, (he i).trans (hh.1 i).2⟩,
    (sum_le_sum (fun i _ => he i)).trans hh.2⟩

private theorem telescope (k : ℕ) (X Y : (Fin d → ℤ) → ℕ) (b c : ℤ)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : ∀ S, 0 < X (path k S)) (hy : ∀ S, 0 < Y (path k S))
    (hstep : ∀ (v : Fin d → ℤ) i, v i = (k:ℤ) →
      b * X v * Y (v+e i) ≤ c * X (v+e i) * Y v) :
    b^d * X (fun _ => k) * Y (fun _ => (k:ℤ)+1) ≤
      c^d * X (fun _ => (k:ℤ)+1) * Y (fun _ => k) := by
  have H (S : Finset (Fin d)) :
      b^S.card * X (path k ∅) * Y (path k S) ≤
      c^S.card * X (path k S) * Y (path k ∅) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have he : path k (insert i S) = path k S + e i := by
        ext j
        by_cases hj : j = i <;> simp [path,e,hj,hi]
      rw [card_insert_of_notMem hi, he, pow_succ, pow_succ]
      have hp := hx S
      have hq := hy S
      have hs := hstep (path k S) i (by simp [path,hi])
      apply le_of_mul_le_mul_right _ (show (0:ℤ) < (X (path k S):ℤ) * Y (path k S) by positivity)
      convert mul_le_mul ih hs (by positivity) (by positivity) using 1 <;> ring
  have e₁ : path k (∅ : Finset (Fin d)) = fun _ => (k:ℤ) := by ext; simp [path]
  have e₂ : path k (univ : Finset (Fin d)) = fun _ => (k:ℤ)+1 := by ext; simp [path]
  simpa [e₁,e₂] using H univ

/-- Zero-bit and one-bit inequalities (1), cross-multiplied. -/
theorem sharp_miss (hd : 0 < d) (hr : r ≤ d) (n k : ℕ) (hk : k+1 ≤ n*r/d) :
    (n+1-k)^d * a (n+1) d r k * a n d r (k+1) ≤
      (n-k)^d * a (n+1) d r (k+1) * a n d r k := by
  have ha := (a_pos hd hr n _).mpr hk
  have hb := (a_pos hd hr (n+1) (k+1)).mpr
    (hk.trans (Nat.div_le_div_right (Nat.mul_le_mul_right r (Nat.le_succ n))))
  have hl := le_of_mul_le_mul_right
    (((Nat.le_div_iff_mul_le hd).mp hk).trans (Nat.mul_le_mul_left n hr)) hd
  have he := telescope k (C (n+1) r) (C n r) ((n:ℤ)+1-k) ((n:ℤ)-k)
    (by omega) (by omega) (path_pos hb) (path_pos ha)
    (fun v i h => by rw [← h]; exact miss_step n r v i)
  apply Int.ofNat_le.mp
  simp only [a, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show k ≤ n+1 by omega),
    Nat.cast_sub (show k ≤ n by omega), Nat.cast_add, Nat.cast_one]
  exact he

theorem sharp_hit (hd : 0 < d) (hr : r ≤ d) (n k : ℕ) (hk : k+2 ≤ (n+1)*r/d) :
    (k+2)^d * a (n+1) d r (k+2) * a n d r k ≤
      (k+1)^d * a (n+1) d r (k+1) * a n d r (k+1) := by
  have hk' : k+1 ≤ n*r/d := by
    rw [Nat.le_div_iff_mul_le hd] at hk ⊢
    nlinarith
  have ha := (a_pos hd hr n _).mpr hk'
  have hb := (a_pos hd hr (n+1) _).mpr hk
  have he := telescope k (C n r) (fun v => C (n+1) r (v+1)) ((k:ℤ)+2) ((k:ℤ)+1)
    (by omega) (by omega) (path_pos ha)
    (fun S => by
      rw [show path k S+1 = path (k+1) S by ext i; simp [path]; ring]
      exact path_pos hb S)
    (fun v i h => by
      rw [← h, mul_right_comm, mul_right_comm (v i+1)]
      exact hit_step n r v i)
  apply Int.ofNat_le.mp
  rw [mul_right_comm, mul_right_comm ((k+1)^d)]
  simp only [a, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  simpa only [show ((fun _ : Fin d => (k:ℤ)+1) + 1) = fun _ => (k:ℤ)+2 by ext; simp; ring,
    show ((fun _ : Fin d => (k:ℤ)) + 1) = fun _ => (k:ℤ)+1 by rfl] using he

theorem mark_empty (n r : ℕ) (v : Fin d → ℤ) :
    markRow r v (0 : Fin (n+1)) (fun s => if s = (fun _ => false) then 1 else 0) =
      C n r v := by
  rw [mark_remove, sum_eq_single (fun _ => false)]
  · have hz : bits (fun _ : Fin d => false) = 0 := by ext; simp [bits,bit]
    simp [weight, hz]
  · intro s _ hs; simp [hs]
  simp

/-- The probability that a given row is used at quota k is between
k/(n+1) and dk/(n+1). Both bounds also hold off support. -/
theorem used_bounds (n d r k : ℕ) (hd : 0 < d) :
    (k:ℤ) * a (n+1) d r k ≤ ((n:ℤ)+1) * (a (n+1) d r k - (a n d r k:ℤ)) ∧
    ((n:ℤ)+1) * (a (n+1) d r k - (a n d r k:ℤ)) ≤ d * (k:ℤ) * a (n+1) d r k := by
  let v : Fin d → ℤ := fun _ => k
  let j : Fin (n+1) := 0
  let used : Row d → ℤ := fun s => 1 - if s = (fun _ => false) then 1 else 0
  have he : (a (n+1) d r k : ℤ) - a n d r k = markRow r v j used := by
    change (C (n+1) r v : ℤ) - C n r v = _
    rw [← mark_empty n r v]
    simp only [C, markRow, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, ← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases h : valid r v A <;> simp [j,used,h]
  have hl (s : Row d) (i : Fin d) : bits s i ≤ used s := by
    unfold used
    split
    · subst s; simp [bits,bit]
    simpa [bits] using (bit_bounds (s i)).2
  have hu (s : Row d) : used s ≤ ∑ i, bits s i := by
    unfold used
    split
    · simpa using (sum_nonneg (s:=univ) (f:=bits s) fun i _ => (bit_bounds _).1)
    rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have h := single_le_sum (f:=bits s) (fun _ _ => (bit_bounds _).1) (mem_univ i)
    cases hb : s i
    · exact (hi hb).elim
    simpa [bits,bit,hb] using h
  have H (i : Fin d) : ((n:ℤ)+1) * markRow r v j (fun s => bits s i) =
      (k:ℤ) * a (n+1) d r k := mark_hit n r v i
  rw [he]
  constructor
  · rw [← H ⟨0,hd⟩]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro A _
    split
    · exact hl _ _
    exact le_rfl
  calc
    _ ≤ ((n:ℤ)+1) * ∑ i, markRow r v j (fun s => bits s i) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold markRow
      rw [sum_comm (s:=univ) (t:=univ)]
      apply sum_le_sum
      intro A _
      split
      · rename_i h
        simpa [h] using hu (A j)
      · simp
    _ = _ := by rw [mul_sum]; simp_rw [H]; simp [mul_assoc]

end
end BalancedArrays
