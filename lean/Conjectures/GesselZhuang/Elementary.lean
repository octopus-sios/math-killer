import Conjectures.GesselZhuang.Valley
import Conjectures.GesselZhuang.Binomial

/-! # Unconditional real-rootedness of the elementary rows -/

namespace GesselZhuang
open Polynomial Finset
noncomputable section

variable {m : ℕ}

theorem rises_cons (b c : Bool) (a : Word m) :
    rises b (Fin.cons (α := fun _ => Bool) c a) =
      (if b < c then 1 else 0) + rises c a := by
  simp only [rises, Finset.card_filter, Fin.sum_univ_succ, Fin.castSucc_zero,
    Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]

def transfer (m : ℕ) (b : Bool) : ℝ[X] :=
  ∑ a : Word m, X ^ rises b a

private theorem transfer_step (m : ℕ) (b : Bool) :
    transfer (m+1) b = transfer m false + (if b then 1 else X) * transfer m true := by
  let e : (Bool × Word m) ≃ Word (m+1) := Fin.consEquiv (fun _ => Bool)
  unfold transfer
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ a : Word m, (X : ℝ[X]) ^ rises b (Fin.cons (α := fun _ => Bool) true a)) +
    (∑ a : Word m, (X : ℝ[X]) ^ rises b (Fin.cons (α := fun _ => Bool) false a)) = _
  cases b <;> simp [rises_cons, pow_add, Finset.mul_sum, add_comm, mul_comm]

private theorem transfer_eval (m : ℕ) :
    transfer m false = B (m+1) ∧ transfer m true = O (m+1) := by
  induction m with
  | zero => simp [transfer, rises, B_succ, O_succ]
  | succ m ih => simp [transfer_step, ih, B_succ (m+1), O_succ (m+1)]

def total (m : ℕ) (L : Bool) := if L then B (m+1) else X * O (m+1)

theorem descent_enumerator (m : ℕ) (L : Bool) :
    ∑ a : Word m, wt L a = total m L := by
  cases L
  · simp only [wt, Bool.false_eq_true, ite_false, total, pow_succ', ← Finset.mul_sum]
    rw [← (transfer_eval m).2]
    rfl
  · exact (transfer_eval m).1

private theorem enum_sum {A : Perm m → Prop} [DecidablePred A]
    (e : {p // A p} ≃ Word m) (he : ∀ p, e p = desc p.val.symm) (L : Bool) :
    (∑ p : Perm m, if A p then wt L (desc p.symm) else 0) = total m L := by
  rw [← descent_enumerator, ← Equiv.sum_comp e]
  simp only [he]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) _)

theorem row_a (m : ℕ) : row m .a 0 = X * O (m+1) := by
  classical
  simpa only [row, stat, left, pk_zero, total, Bool.false_eq_true, ite_false, ite_true] using
    (enum_sum (valleyEquiv m) (fun _ => rfl) false)

theorem row_d (m : ℕ) : row m .d 0 = B (m+1) := by
  classical
  simpa only [row, stat, left, pk_zero, total, Bool.false_eq_true, ite_false, ite_true] using
    (enum_sum (valleyEquiv m) (fun _ => rfl) true)

theorem lpk_zero_iff_id (p : Perm m) : lpk p = 0 ↔ p = Equiv.refl _ := by
  rw [lpk_zero]
  constructor
  · intro h
    have hs : StrictMono p := Fin.strictMono_iff_lt_succ.mpr (fun i => (desc_false _ _).mp (h i))
    exact (Equiv.Perm.monotone_iff _).mp hs.monotone
  · rintro rfl i
    rw [desc_false]
    exact Fin.castSucc_lt_succ

theorem udr_one (p : Perm m) : udr p = 1 ↔ p = Equiv.refl _ := by
  have h := lpk_zero_iff_id p
  constructor
  · unfold udr
    intro he
    exact h.mp (by omega)
  · intro he
    have hd := (lpk_zero _).mp (h.mpr he)
    have hm : Monotone (desc p) := fun i j _ => by simp [hd]
    unfold udr
    rw [h.mpr he, (internal_zero _).mpr ((anti_flip _).mpr hm)]

@[simp] theorem desc_id (m : ℕ) : desc (Equiv.refl (Fin (m+1))) = fun _ => false := by
  ext i
  exact (desc_false _ _).mpr (Fin.castSucc_lt_succ)

@[simp] theorem wt_false (m : ℕ) (L : Bool) :
    wt L (fun _ : Fin m => false) = if L then 1 else X := by
  have h : ∀ b, rises b (fun _ : Fin m => false) = 0 := fun b => (rises_zero _ _).mpr (by simp)
  simp [wt, h]

theorem row_b (m : ℕ) : row m .b 0 = 1 := by
  simp [row, stat, lpk_zero_iff_id, left]

theorem row_c (m : ℕ) : row m .c 0 = X := by
  simp [row, stat, lpk_zero_iff_id, left]

theorem row_e_one (m : ℕ) : row m .e 1 = X := by
  simp [row, stat, udr_one, left]

theorem row_f_one (m : ℕ) : row m .f 1 = 1 := by
  simp [row, stat, udr_one, left]

private theorem udr_sum (m : ℕ) (L : Bool) :
    (∑ p : Perm m, if udr p = 1 then wt L (desc p.symm) else 0) +
    (∑ p : Perm m, if udr p = 2 then wt L (desc p.symm) else 0) = total m L := by
  classical
  rw [← enum_sum (mountainEquiv m) (fun _ => rfl), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have := udr_le_two p
  have hl : 1 ≤ udr p := by unfold udr; omega
  rw [← udr_le_two]
  split_ifs <;> first | omega | simp

theorem row_e_two (m : ℕ) : row m .e 2 = X * (O (m+1) - 1) := by
  have h : row m .e 1 + row m .e 2 = X * O (m+1) := udr_sum m false
  rw [row_e_one] at h
  rw [mul_sub, mul_one, ← h, add_sub_cancel_left]

theorem row_f_two (m : ℕ) : row m .f 2 = B (m+1) - 1 := by
  have h : row m .f 1 + row m .f 2 = B (m+1) := udr_sum m true
  rw [row_f_one] at h
  rw [← h, add_sub_cancel_left]

private theorem inter (p : Perm m) :
    Valley p ∧ Mountain p ↔ p = Equiv.refl _ ∨ p = Fin.revPerm := by
  constructor
  · intro ⟨h, h'⟩
    by_cases hz : ∀ i, desc p i = false
    · exact Or.inl ((lpk_zero_iff_id _).mp ((lpk_zero _).mpr hz))
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      have hh : ∀ j, desc (complement p) j = false := by
        intro j
        have he : desc p j = desc p i := by
          rcases le_total i j with le | le
          · exact le_antisymm (h le) (h' le)
          · exact le_antisymm (h' le) (h le)
        simp [flip, he, hi]
      have hp := (lpk_zero_iff_id _).mp ((lpk_zero _).mpr hh)
      right
      rw [← complement_twice p, hp]
      rfl
  · rintro (rfl | rfl)
    · simp [Valley, Mountain, Antitone, Monotone]
    · change Valley (complement (Equiv.refl _)) ∧ Mountain (complement (Equiv.refl _))
      simp [Valley, Mountain, Antitone, Monotone, flip]

theorem row_g_one (m : ℕ) :
    row m .g 1 = if m = 0 then X else 2 * X := by
  have hw : wt false (desc (Fin.revPerm (n := m+1))) = X := by
    change wt false (desc (complement (Equiv.refl _))) = X
    have hh : rises true (flip (desc (Equiv.refl (Fin (m+1))))) = 0 := by
      rw [internal_zero, anti_flip]
      simp [Monotone]
    simp only [desc_complement, wt, hh]
    simp
  by_cases e : m = 0
  · subst m
    have hr : (Fin.revPerm (n := 1)) = Equiv.refl _ := by
      exact Equiv.ext (fun i => Subsingleton.elim _ _)
    simp [row, stat, br_one, inter, left, hr]
  have ne : Equiv.refl (Fin (m+1)) ≠ Fin.revPerm := by
    intro he
    have hh : (0 : Fin (m+1)) = (0 : Fin (m+1)).rev := DFunLike.congr_fun he 0
    have ht := congrArg Fin.val hh
    simp at ht
    omega
  have iden (p : Perm m) :
      (if stat .g p = 1 then wt (left .g) (desc p.symm) else 0) =
      (if p = Equiv.refl _ then (X : ℝ[X]) else 0) +
      (if p = Fin.revPerm then X else 0) := by
    by_cases h : p = Equiv.refl _
    · simp [h, stat, br_one, inter, ne, left]
    by_cases h' : p = Fin.revPerm
    · simp [h', stat, br_one, inter, ne.symm, left, hw]
    simp [stat, br_one, inter, h, h']
  simp [row, iden, Finset.sum_add_distrib, e, two_mul]

private theorem C_two : C (2:ℝ) = (2:ℝ[X]) := by
  rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]

theorem row_g_two (m : ℕ) (hm : 0 < m) :
    row m .g 2 = C 2 * X * (O (m+1) - C 2) := by
  classical
  have h : row m .g 1 + row m .g 1 + row m .g 2 = total m false + total m false := by
    nth_rw 1 [← enum_sum (valleyEquiv m) (fun _ => rfl)]
    rw [← enum_sum (mountainEquiv m) (fun _ => rfl)]
    unfold row
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    have h1 := br_one p
    have h2 := br_le_two p
    have hl : 1 ≤ br p := by unfold br; omega
    change (if br p = 1 then wt false _ else _) + (if br p = 1 then wt false _ else _) +
      (if br p = 2 then wt false _ else _) = _
    by_cases hV : Valley p <;> by_cases hM : Mountain p
    · simp [hV, hM, h1.mpr ⟨hV,hM⟩]
    · have upper := h2.mpr (Or.inl hV)
      have ne : br p ≠ 1 := fun e => hM (h1.mp e).2
      have h : br p = 2 := by omega
      simp [hV, hM, h]
    · have upper := h2.mpr (Or.inr hM)
      have ne : br p ≠ 1 := fun e => hV (h1.mp e).1
      have h : br p = 2 := by omega
      simp [hV, hM, h]
    · have h : 2 < br p := lt_of_not_ge (fun e => (h2.mp e).elim hV hM)
      simp [hV, hM, show br p ≠ 2 by omega, show br p ≠ 1 by omega]
  rw [row_g_one, ite_eq_right hm.ne'] at h
  simp only [total, Bool.false_eq_true, ite_false] at h
  rw [C_two]
  linear_combination h

/-- All elementary rows at every size, with the zero polynomial separated
(as happens for an empty slice). Here `m = n - 1`. -/
theorem elementary (m : ℕ) (fam : Family) (k : ℕ) (hk : index fam k ≤ 2) :
    row m fam k = 0 ∨ Good (row m fam k) := by
  have one : Good 1 := by simpa using (good_C (c := 1) one_ne_zero)
  have he : Good (B (m+1)) := by simpa using good_even (m+1) 0 (by omega) (by decide) (by simp)
  have ho : Good (O (m+1)) := by simpa using good_odd (m+1) 0 (by omega) (by decide)
  have hu : ∀ fam : Family, (fam = .e ∨ fam = .f ∨ fam = .g) → row m fam 0 = 0 := by
    rintro fam (rfl | rfl | rfl) <;> simp [row, stat, udr, br]
  cases fam <;> simp [index] at hk
  · have : k = 0 := by omega
    exact Or.inr (by rw [this, row_a]; exact good_X.mul ho)
  · have : k = 0 := by omega
    exact Or.inr (by rw [this, row_b]; exact one)
  · have : k = 0 := by omega
    exact Or.inr (by rw [this, row_c]; exact good_X)
  · have : k = 0 := by omega
    exact Or.inr (by rw [this, row_d]; exact he)
  · interval_cases k
    · exact Or.inl (hu _ (by simp))
    · exact Or.inr (by rw [row_e_one]; exact good_X)
    · rw [row_e_two]
      by_cases h : m = 0
      · simp [h, O_succ]
      right
      apply good_X.mul
      simpa using (good_odd (m+1) 1 (by omega) (by decide))
  · interval_cases k
    · exact Or.inl (hu _ (by simp))
    · exact Or.inr (by rw [row_f_one]; exact one)
    · rw [row_f_two]
      by_cases h : m = 0
      · simp [h, B_succ]
      right
      simpa using (good_even (m+1) 1 (by omega) le_rfl (by omega))
  · interval_cases k
    · exact Or.inl (hu _ (by simp))
    · rw [row_g_one]
      right
      split
      · exact good_X
      · simpa [C_two] using (good_C (c := 2) (by norm_num)).mul good_X
    · by_cases h : m = 0
      · left
        subst m
        simp [row, stat, br, pk, rises]
      rw [row_g_two m (by omega)]
      by_cases h' : m = 1
      · left
        subst m
        norm_num [show (1:ℕ)+1 = 2 by rfl, O_succ, B_succ, one_add_one_eq_two, C_two]
      right
      simpa only [Nat.cast_ofNat] using ((good_C (c := 2) (by norm_num)).mul good_X).mul
        (good_odd (m+1) 2 (by omega) le_rfl)

end
end GesselZhuang
