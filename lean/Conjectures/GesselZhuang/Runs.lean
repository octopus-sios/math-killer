import Conjectures.GesselZhuang.Elementary

/-!
# Run slices via changes in the descent word

In particular, no extra kernel extraction is needed to get (e), (f), (g)
at count three from (b), (c) at one and the elementary rows.
-/

namespace GesselZhuang
open Finset Polynomial
variable {m : ℕ}

private theorem balance (b : Bool) (a : Word m) :
    rises b a + b.toNat = rises (!b) (flip a) ∨
    rises b a + b.toNat = rises (!b) (flip a) + 1 := by
  induction m generalizing b with
  | zero => cases b <;> simp [rises]
  | succ m ih =>
    let c := a 0
    let d : Word m := fun i => a i.succ
    have e : a = Fin.cons (α := fun _ => Bool) c d := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [c, d]
    have ef : flip a = Fin.cons (α := fun _ => Bool) (!c) (flip d) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [c, d, flip]
    rw [ef, e, rises_cons, rises_cons]
    have h := ih c d
    clear e ef
    generalize c = x at h ⊢
    cases b <;> cases x <;> simp [Bool.lt_iff] at h ⊢ <;> omega

theorem lpk_iff_udr (p : Perm m) (k : ℕ) :
    lpk p = k ↔ udr p = 2*k ∨ udr p = 2*k+1 := by
  have h := balance false (desc p)
  simp at h
  unfold udr lpk
  omega

theorem valley_count_iff_udr (p : Perm m) (k : ℕ) :
    pk (complement p) = k ↔ udr p = 2*k+1 ∨ udr p = 2*k+2 := by
  have h := balance false (desc p)
  simp at h
  unfold udr lpk pk
  rw [desc_complement]
  omega

private theorem left_initial (a : Word (m+1)) :
    rises false a = rises true a + (a 0).toNat := by
  let c := a 0
  let d : Word m := fun i => a i.succ
  have e : a = Fin.cons (α := fun _ => Bool) c d := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [c, d]
  rw [e, rises_cons, rises_cons, Fin.cons_zero]
  cases c <;> simp [Bool.lt_iff, add_comm]

theorem udr_pair (p : Perm (m+1)) :
    (udr p = br p ∧ udr (complement p) = br p + 1) ∨
    (udr p = br p + 1 ∧ udr (complement p) = br p) := by
  unfold udr lpk br pk
  rw [desc_complement, flip_flip, left_initial, left_initial]
  have e : flip (desc p) 0 = !(desc p 0) := rfl
  rw [e]
  cases desc p 0 <;> simp <;> omega

private theorem internal_sum (a : Word (m+1)) :
    rises true a = ∑ i : Fin m, if a i.castSucc < a i.succ then 1 else 0 := by
  rw [rises, Finset.card_filter, Fin.sum_univ_succ]
  simp [Fin.castSucc_succ, Bool.lt_iff]

theorem peaks_reversal (a : Word m) : rises true (reflWord a) = rises true a := by
  cases m with
  | zero => simp [rises]
  | succ m =>
    rw [internal_sum, internal_sum, ← Equiv.sum_comp Fin.revPerm]
    apply Finset.sum_congr rfl
    intro i _
    change (if reflWord a i.rev.castSucc < reflWord a i.rev.succ then _ else _) = _
    have e : ∀ b c : Bool, ((!b) < (!c)) ↔ c < b := by decide
    simp [reflWord, Fin.rev_succ, Fin.rev_castSucc, e]

theorem ipk_complement (p : Perm m) :
    wt false (desc (complement p).symm) = wt false (desc p.symm) := by
  simp [wt, desc_symm_complement, peaks_reversal]

private theorem left_sum (m k : ℕ) (L : Bool) :
    (∑ p : Perm m, if lpk p = k then wt L (desc p.symm) else 0) =
    (∑ p : Perm m, if udr p = 2*k then wt L (desc p.symm) else 0) +
    (∑ p : Perm m, if udr p = 2*k+1 then wt L (desc p.symm) else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [lpk_iff_udr]
  split_ifs <;> first | omega | simp

theorem row_c_via_runs (m k : ℕ) : row m .c k = row m .e (2*k) + row m .e (2*k+1) :=
  left_sum m k false

theorem row_b_via_runs (m k : ℕ) : row m .b k = row m .f (2*k) + row m .f (2*k+1) :=
  left_sum m k true

private def compEquiv (m : ℕ) : Perm m ≃ Perm m :=
  ⟨complement, complement, complement_twice, complement_twice⟩

theorem row_a_via_runs (m k : ℕ) :
    row m .a k = row m .e (2*k+1) + row m .e (2*k+2) := by
  simp only [row, stat, left]
  rw [← Equiv.sum_comp (compEquiv m), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change (if pk (complement p) = k then wt false (desc (complement p).symm) else 0) =
    (if udr p = 2*k+1 then wt false (desc p.symm) else 0) +
    (if udr p = 2*k+2 then wt false (desc p.symm) else 0)
  rw [ipk_complement]
  simp only [valley_count_iff_udr]
  split_ifs <;> first | omega | simp

theorem row_g_via_runs (m k : ℕ) :
    row (m+1) .g k + row (m+1) .g (k+1) =
      row (m+1) .e (k+1) + row (m+1) .e (k+1) := by
  simp only [row, stat, left]
  conv_rhs => rhs; rw [← Equiv.sum_comp (compEquiv (m+1))]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have he : compEquiv (m+1) p = complement p := rfl
  rw [he, ipk_complement]
  change (if br p = k then wt false (desc p.symm) else 0) +
      (if br p = k+1 then wt false (desc p.symm) else 0) =
    (if udr p = k+1 then wt false (desc p.symm) else 0) +
      (if udr (complement p) = k+1 then wt false (desc p.symm) else 0)
  rcases udr_pair p with ⟨e, e'⟩ | ⟨e,e'⟩ <;> rw [e,e'] <;>
    simp only [show br p + 1 = k + 1 ↔ br p = k by omega] <;> first | rfl | exact add_comm _ _

theorem first_run_rows (m : ℕ) :
    row (m+1) .e 3 = row (m+1) .c 1 - X * (O (m+2) - 1) ∧
    row (m+1) .f 3 = row (m+1) .b 1 - (B (m+2) - 1) ∧
    row (m+1) .g 3 = 2 * row (m+1) .e 3 - C 2 * X * (O (m+2) - C 2) := by
  have he : row (m+1) .c 1 = row (m+1) .e 2 + row (m+1) .e 3 := row_c_via_runs _ _
  have hf : row (m+1) .b 1 = row (m+1) .f 2 + row (m+1) .f 3 := row_b_via_runs _ _
  have hg : row (m+1) .g 2 + row (m+1) .g 3 = row (m+1) .e 3 + row (m+1) .e 3 :=
    row_g_via_runs _ _
  rw [he, hf, row_e_two, row_f_two, two_mul, ← hg, row_g_two _ (by omega)]
  simp


private theorem words (m t : ℕ) (ht : t ≤ m) (b : Bool) :
    ∃ a : Word m, rises b a + rises (!b) (flip a) = t := by
  induction m generalizing t b with
  | zero => exact ⟨fun _ => false, by simp [rises]; omega⟩
  | succ m ih =>
    let c := if t = 0 then b else !b
    obtain ⟨a, ha⟩ := ih (t-1) (by omega) c
    let a' : Word (m+1) := Fin.cons (α := fun _ => Bool) c a
    have e : flip a' = Fin.cons (α := fun _ => Bool) (!c) (flip a) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [flip, a']
    refine ⟨a', ?_⟩
    rw [e]
    unfold a'
    rw [rises_cons, rises_cons]
    by_cases h : t = 0 <;> cases b <;> simp [c, h, Bool.lt_iff] at ha ⊢ <;> omega

private theorem turns (m t : ℕ) (ht : t ≤ m) :
    ∃ p : Perm (m+1), udr p = t+1 ∧ br p = t+1 ∧ pk p = lpk p := by
  obtain ⟨a, ha⟩ := words m t ht false
  let d : Word (m+1) := Fin.cons (α := fun _ => Bool) false a
  let p := (Tuple.sort (key d)).symm
  have hd : desc p = d := (codes_sort d).desc_eq
  have he : flip d = Fin.cons (α := fun _ => Bool) true (flip a) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [d, flip]
  refine ⟨p, ?_⟩
  unfold udr br pk lpk
  rw [hd, he]
  unfold d
  simp [rises_cons, Bool.lt_iff] at ha ⊢
  omega

/-- For every fixed admissible count these slices really are nonempty
once the number of edges reaches the row index. This sufficient condition
is not meant to be optimal. -/
theorem exists_stat {m : ℕ} (fam : Family) (k : ℕ)
    (hk : 0 < index fam k) (hm : index fam k ≤ m) :
    ∃ p : Perm m, stat fam p = k := by
  cases m with
  | zero => omega
  | succ m =>
    have peak (h : 2*k ≤ m) : ∃ p : Perm (m+1), pk p = k ∧ lpk p = k := by
      obtain ⟨p, hu, _, he⟩ := turns m (2*k) h
      have hl := (lpk_iff_udr p k).mpr (Or.inr hu)
      exact ⟨p, he.trans hl, hl⟩
    have run (h : 0 < k) (he : k ≤ m+1) :
        ∃ p : Perm (m+1), udr p = k ∧ br p = k := by
      obtain ⟨p, hu, hb, _⟩ := turns m (k-1) (by omega)
      exact ⟨p, by omega, by omega⟩
    cases fam <;> simp only [index] at hm hk
    · obtain ⟨p, h, _⟩ := peak (by omega)
      exact ⟨p, h⟩
    · obtain ⟨p, _, h⟩ := peak (by omega)
      exact ⟨p, h⟩
    · obtain ⟨p, _, h⟩ := peak (by omega)
      exact ⟨p, h⟩
    · obtain ⟨p, h, _⟩ := peak (by omega)
      exact ⟨p, h⟩
    · obtain ⟨p, h, _⟩ := run hk hm
      exact ⟨p, h⟩
    · obtain ⟨p, h, _⟩ := run hk hm
      exact ⟨p, h⟩
    · obtain ⟨p, _, h⟩ := run hk hm
      exact ⟨p, h⟩

end GesselZhuang
