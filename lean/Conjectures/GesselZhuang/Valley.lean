import Conjectures.GesselZhuang.Rows

/-!
Sorting values with signed integer keys realizes every binary inverse
descent word exactly once among valleys, and (by complement) mountains.
-/

namespace GesselZhuang
open Finset
variable {m : ℕ}

private theorem traverse (f : Fin (m + 1) → ℤ) (i j : Fin (m + 1))
    (hij : i < j)
    (h : ∀ a : Fin m, i ≤ a.castSucc → a.succ ≤ j → f a.castSucc < f a.succ) :
    f i < f j := by
  induction j using Fin.induction with
  | zero => exact (not_lt_of_ge (Fin.zero_le i) hij).elim
  | succ a ih =>
    have le : i ≤ a.castSucc := Nat.le_of_lt_succ (show i.val < a.val + 1 from hij)
    have ha := h a le le_rfl
    by_cases h' : i = a.castSucc
    · rwa [h']
    · exact lt_trans (ih (lt_of_le_of_ne le h') (fun b hb hb' => h b hb (hb'.trans ((show a.castSucc < a.succ from Fin.castSucc_lt_succ)).le))) ha

/-- No internal peak iff no peak even at a nonconsecutive triple. -/
theorem valley_iff (p : Perm m) :
    Valley p ↔ ∀ i j k, i < j → j < k → p i < p j → p k < p j → False := by
  constructor
  · intro h i j k hij hjk hu hd
    have hj : j.val < m := lt_of_lt_of_le (show j.val < k.val from hjk) (Nat.le_of_lt_succ k.isLt)
    obtain ⟨a, rfl⟩ : ∃ a : Fin m, a.castSucc = j := ⟨⟨j.val, hj⟩, rfl⟩
    cases e : desc p a
    · have h' := traverse (fun x => (p x).val) a.castSucc k hjk (by
        intro b hb _
        have hh := h (show a ≤ b from hb)
        have ed : desc p b = false := (show ∀ x y : Bool, y ≤ x → x = false → y = false by decide) _ _ hh e
        have := (desc_false p b).mp ed
        change (↑(p b.castSucc).val : ℤ) < (p b.succ).val
        exact Int.ofNat_lt.mpr this)
      exact (not_lt_of_ge hd.le) (Int.ofNat_lt.mp h')
    · have h' := traverse (fun x => -((p x).val : ℤ) : Fin (m+1) → ℤ) i a.castSucc hij (by
        intro b _ hb
        have hh := h (show b ≤ a from Nat.le_of_succ_le (show b.val+1 ≤ a.val from hb))
        have ed : desc p b = true := (show ∀ x y : Bool, x ≤ y → x = true → y = true by decide) _ _ hh e
        have := (desc_true p b).mp ed
        exact neg_lt_neg (Int.ofNat_lt.mpr this))
      exact (not_lt_of_ge hu.le) (Int.ofNat_lt.mp (neg_lt_neg_iff.mp h'))
  · intro h a b hab
    by_contra! hlt
    have e : desc p b = true ∧ desc p a = false :=
      (show ∀ x y : Bool, x < y → y = true ∧ x = false by decide) _ _ hlt
    have hu := (desc_false _ _).mp e.2
    have hd := (desc_true _ _).mp e.1
    have hab' : a < b := lt_of_le_of_ne hab (by rintro rfl; exact lt_irrefl _ hlt)
    rcases lt_or_ge (p b.castSucc) (p a.succ) with h' | h'
    · have : a.succ < b.castSucc := by
        have : b.castSucc ≠ a.succ := fun he => (ne_of_lt h') (congrArg p he)
        exact lt_of_le_of_ne (show a.succ ≤ b.castSucc from hab') this.symm
      exact h _ _ _ ((show a.castSucc < a.succ from Fin.castSucc_lt_succ)) this hu h'
    · exact h _ _ _ (show a.castSucc < b.castSucc from hab') ((show b.castSucc < b.succ from Fin.castSucc_lt_succ))
        (lt_of_lt_of_le hu h') hd

/-- `a i` chooses the side on which value `i+1` lies relative to *all* smaller values. -/
def Codes (p : Perm m) (a : Word m) :=
  ∀ i : Fin m, ∀ j < i.succ, p.symm i.succ < p.symm j ↔ a i = true

theorem Codes.desc_eq {p : Perm m} {a : Word m} (h : Codes p a) :
    desc p.symm = a := by
  funext i
  exact Bool.eq_iff_iff.mpr ((desc_true _ _).trans (h i _ ((show i.castSucc < i.succ from Fin.castSucc_lt_succ))))

theorem valley_codes (p : Perm m) (h : Valley p) : Codes p (desc p.symm) := by
  intro i j hj
  rw [desc_true]
  have no : ∀ x y, x < i.succ → y < i.succ → p.symm x < p.symm i.succ →
      p.symm i.succ < p.symm y → False := by
    intro x y hx hy hx' hy'
    exact (valley_iff p).mp h _ _ _ hx' hy' (by simpa using hx) (by simpa using hy)
  have hc : i.castSucc < i.succ := (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  constructor
  · intro h'
    exact lt_of_not_ge (fun he => no _ _ hc hj (lt_of_le_of_ne he
      (p.symm.injective.ne hc.ne)) h')
  · intro h'
    exact lt_of_not_ge (fun he => no _ _ hj hc (lt_of_le_of_ne he
      (p.symm.injective.ne hj.ne)) h')

theorem Codes.valley {p : Perm m} {a : Word m} (h : Codes p a) : Valley p := by
  apply (valley_iff p).mpr
  intro x y z hxy hyz hx hz
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero (show p y ≠ 0 from (lt_of_le_of_lt (Fin.zero_le _) hx).ne')
  rw [← hi] at hx hz
  have hh := (h i _ hx).mpr ((h i _ hz).mp (by simpa [hi] using hyz))
  simp [hi, not_lt.mpr hxy.le] at hh

def key (a : Word m) (x : Fin (m+1)) : ℤ :=
  if (Fin.cons (α := fun _ => Bool) false a x) then -(x.val : ℤ) else x.val

theorem key_sign (a : Word m) (i : Fin m) (j : Fin (m+1)) (h : j < i.succ) :
    (a i = true → key a i.succ < key a j) ∧ (a i = false → key a j < key a i.succ) := by
  change j.val < i.val + 1 at h
  simp only [key, Fin.cons_succ, Fin.val_succ]
  split_ifs <;> simp_all
  all_goals omega

private theorem less_key (a : Word m) (x y : Fin (m+1)) (h : x < y) :
    key a x ≠ key a y := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show y ≠ 0 from (lt_of_le_of_lt (Fin.zero_le _) h).ne')
  cases e : a i
  · exact ((key_sign a i x h).2 e).ne
  · exact ((key_sign a i x h).1 e).ne'

theorem key_injective (a : Word m) : Function.Injective (key a) := by
  intro x y he
  rcases lt_trichotomy x y with h | h | h
  · exact (less_key a x y h he).elim
  · exact h
  · exact (less_key a y x h he.symm).elim

theorem codes_sort (a : Word m) : Codes (Tuple.sort (key a)) a := by
  let p := Tuple.sort (key a)
  have hs : StrictMono (key a ∘ p) := (Tuple.monotone_sort _).strictMono_of_injective ((key_injective _).comp p.injective)
  intro i j hj
  change p.symm _ < p.symm _ ↔ _
  rw [← hs.lt_iff_lt, Function.comp_apply, Function.comp_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  cases e : a i
  · simp only [Bool.false_eq_true, iff_false]
    exact not_lt.mpr ((key_sign a i j hj).2 e).le
  · simp [(key_sign a i j hj).1 e]

theorem Codes.sorted {p : Perm m} {a : Word m} (h : Codes p a) :
    StrictMono (key a ∘ p) := by
  intro x y hxy
  change key a (p x) < key a (p y)
  rcases (p.injective.ne hxy.ne).lt_or_gt with he | he
  · obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero (show p y ≠ 0 from (lt_of_le_of_lt (Fin.zero_le _) he).ne')
    rw [← hi] at he ⊢
    apply (key_sign a _ _ he).2
    have hh := h _ _ he
    cases e : a i
    · rfl
    · exact (not_lt_of_ge hxy.le (by simpa [hi] using hh.mpr e)).elim
  · obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero (show p x ≠ 0 from (lt_of_le_of_lt (Fin.zero_le _) he).ne')
    rw [← hi] at he ⊢
    exact (key_sign a _ _ he).1 ((h _ _ he).mp (by simpa [hi] using hxy))

theorem Codes.unique {p q : Perm m} {a : Word m} (hp : Codes p a) (hq : Codes q a) :
    p = q := by
  have hs := Tuple.unique_monotone hp.sorted.monotone hq.sorted.monotone
  exact Equiv.ext (fun i => (key_injective _) (congrFun hs i))

noncomputable def valleyEquiv (m : ℕ) : {p : Perm m // Valley p} ≃ Word m where
  toFun p := desc p.1.symm
  invFun a := ⟨_, (codes_sort a).valley⟩
  left_inv p := Subtype.ext ((codes_sort _).unique (valley_codes _ p.2))
  right_inv a := (codes_sort a).desc_eq

def complement (p : Perm m) : Perm m := p.trans Fin.revPerm

@[simp] theorem complement_apply (p : Perm m) (i) : complement p i = (p i).rev := rfl
@[simp] theorem complement_twice (p : Perm m) : complement (complement p) = p := by
  ext i
  simp

@[simp] theorem desc_complement (p : Perm m) : desc (complement p) = flip (desc p) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [flip]

theorem complement_valley (p : Perm m) : Valley (complement p) ↔ Mountain p := by
  rw [Valley, desc_complement, anti_flip, Mountain]

def reflWord (a : Word m) : Word m := fun i => !(a i.rev)
@[simp] theorem reflWord_reflWord (a : Word m) : reflWord (reflWord a) = a := by
  ext i
  simp [reflWord]

theorem desc_symm_complement (p : Perm m) :
    desc (complement p).symm = reflWord (desc p.symm) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [desc_true]
  change p.symm i.succ.rev < p.symm i.castSucc.rev ↔ _
  simp [reflWord, Fin.rev_succ, Fin.rev_castSucc]

noncomputable def mountainEquiv (m : ℕ) : {p : Perm m // Mountain p} ≃ Word m where
  toFun p := desc p.1.symm
  invFun a := ⟨complement (Tuple.sort (key (reflWord a))), by
    rw [← complement_valley, complement_twice]
    exact (codes_sort _).valley⟩
  left_inv p := by
    apply Subtype.ext
    have hc := valley_codes _ ((complement_valley _).mpr p.2)
    rw [desc_symm_complement] at hc
    dsimp only
    rw [(codes_sort _).unique hc, complement_twice]
  right_inv a := by
    dsimp only
    rw [desc_symm_complement, (codes_sort _).desc_eq, reflWord_reflWord]

end GesselZhuang
