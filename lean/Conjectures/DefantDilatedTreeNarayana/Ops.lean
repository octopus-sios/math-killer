import Conjectures.DefantDilatedTreeNarayana.Pair

/-! # Elementary operations on DL arrays -/
noncomputable section
namespace TreeNarayana
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

set_option linter.unusedSectionVars false
variable {f : Arr I} {x y : I} {k : ℕ}

theorem DL.face (hf : DL f) (t : J → I) (A : (J → ℕ) → I → ℕ)
    (inc : ∀ p i, A (p + e i) = A p + e (t i))
    (mon : ∀ p q i, p i < q i → A p (t i) < A q (t i))
    (lift : ∀ p q j, A p j < A q j → ∃ i, t i = j ∧ p i < q i) :
    DL (fun p => f (A p)) where
  nn _ := hf.nn _
  ex := by
    intro p q hp hq i hi
    obtain ⟨j,r,hj,he,hr⟩ := hf.ex hp hq _ (mon q p i hi)
    obtain ⟨b,rfl,hb⟩ := lift p q j hj
    obtain ⟨s,rfl⟩ := peel (p := p) (i := i) (by omega)
    rw [inc, add_right_comm (A s)] at he
    have hr' := add_right_cancel he
    subst r
    exact ⟨b, s + e b, hb, add_right_comm _ _ _, by rw [inc]; exact hr⟩
  sig p := by
    have h := (hf.sig (A p)).pull t (fun _ => 1)
    unfold Hess
    simpa only [Hess,inc,one_mul] using h

theorem DL.shift (hf : DL f) (a : I → ℕ) : DL (fun p => f (a + p)) :=
  hf.face id (a + ·) (fun _ _ => (add_assoc _ _ _).symm)
    (fun p q i h => by simpa using h)
    (fun p q j h => ⟨j,rfl,by simpa using h⟩)

theorem Sig.star (x : I) {H : I → I → ℝ}
    (h : ∀ i j, i ≠ x → j ≠ x → H i j = 0) : Sig H := by
  refine ⟨Pi.single x 1, fun v hv => ?_⟩
  simp at hv
  unfold bil dotProduct
  apply le_of_eq
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i = x
  · simp [hi,hv]
  rw [sum_eq_zero (s := univ) (f := fun j => H i j * v j), mul_zero]
  intro j _
  by_cases hj : j = x
  · simp [hj,hv]
  · simp [h i j hi hj]

def trunc (f : Arr I) (x : I) (k : ℕ) (p : I → ℕ) := if p x ≤ k then f p else 0

theorem trunc_cap (f : Arr I) (x : I) (k : ℕ) : Cap (trunc f x k) x k := by
  intro p h
  by_contra hn
  simp [trunc, hn] at h

theorem DL.trunc_dl (hf : DL f) (x : I) (k : ℕ) : DL (trunc f x k) where
  nn p := by unfold trunc; split; exact hf.nn _; exact le_rfl
  ex := by
    intro p q hp hq i hi
    have px := trunc_cap f x k _ hp
    have qx := trunc_cap f x k _ hq
    simp [trunc,px,qx] at hp hq
    obtain ⟨j,r,hj,he,hr⟩ := hf.ex hp hq i hi
    have hb : r x ≤ k := by
      have h := congrFun he x
      by_cases hjx : x = j
      · subst j; simp at h; omega
      simp [hjx] at h; omega
    exact ⟨j,r,hj,he,by simp [trunc,hb,hr]⟩
  sig p := by
    by_cases h : k < p x
    · exact Sig.star x (fun i j hi hj => ite_eq_right (by simp [Ne.symm hi, Ne.symm hj]; omega))
    by_cases h0 : k = p x
    · let w (i : I) : ℝ := if x = i then 0 else 1
      convert (hf.sig p).pull id w using 1
      funext i j
      by_cases hi : x = i
      · subst i; simp [Hess,trunc,h0,w]; omega
      by_cases hj : x = j
      · subst j; simp [Hess,trunc,h0,w,hi]
      simp [Hess,trunc,h0,w,hi,hj]
    by_cases h1 : k = p x + 1
    · let u : I → ℝ := Pi.single x 1
      convert (hf.sig p).minus u (hf.nn (p + e x + e x)) using 1
      funext i j
      by_cases hi : x = i <;> by_cases hj : x = j
      · subst i; subst j; simp [Hess,trunc,h1,u]
      · subst i; simp [Hess,trunc,h1,u,hj,Ne.symm hj]
      · subst j; simp [Hess,trunc,h1,u,hi,Ne.symm hi]
      · simp [Hess,trunc,h1,u,hi,hj,Ne.symm hi]
    convert hf.sig p using 1
    funext i j
    have b (a : I) : e a x ≤ 1 := by simp [e, Pi.single_apply]; split <;> omega
    exact ite_eq_left (by simp only [Pi.add_apply]; have := b i; have := b j; omega)


def pad (f : Arr I) (a p : I → ℕ) := if a ≤ p then f (p-a) else 0

@[simp] theorem pad_add (f : Arr I) (a p : I → ℕ) : pad f a (a+p) = f p := by
  have hl : a ≤ a+p := fun i => Nat.le_add_right _ _
  have E : a + p - a = p := by funext i; simp
  rw [pad,ite_eq_left hl,E]

theorem summand {a p : I → ℕ} (h : a ≤ p) : ∃ q, p = a+q := by
  refine ⟨p-a, ?_⟩
  funext i
  exact (Nat.add_sub_of_le (h i)).symm

theorem DL.pad_dl (hf : DL f) (a : I → ℕ) : DL (pad f a) where
  nn p := by unfold pad; split; exact hf.nn _; exact le_rfl
  ex := by
    intro p q hp hq i hi
    have ap : a ≤ p := by by_contra hn; simp [pad,hn] at hp
    have aq : a ≤ q := by by_contra hn; simp [pad,hn] at hq
    obtain ⟨p,rfl⟩ := summand ap
    obtain ⟨q,rfl⟩ := summand aq
    simp at hp hq hi
    obtain ⟨j,r,hj,he,hr⟩ := hf.ex hp hq i hi
    exact ⟨j, a + r, by simpa using hj, by rw [add_assoc,he,add_assoc], by simpa using hr⟩
  sig p := by
    by_cases h : a ≤ p
    · obtain ⟨q,rfl⟩ := summand h
      unfold Hess
      have hh := hf.sig q
      unfold Hess at hh
      simpa only [add_assoc, pad_add] using hh
    · obtain ⟨x,hx⟩ := not_forall.mp (show ¬ ∀ i, a i ≤ p i from h)
      apply Sig.star x
      intro i j hi hj
      have hn : ¬ a ≤ p + e i + e j := fun hh => hx (by
        simpa [Ne.symm hi,Ne.symm hj] using hh x)
      exact ite_eq_right hn

/-- Precomposition by aggregation. One coordinate in I may have
several copies in J. -/
theorem DL.clone (hf : DL f) (t : J → I) (A : (J → ℕ) → I → ℕ)
    (inc : ∀ p i, A (p + e i) = A p + e (t i))
    (lift : ∀ p q j, A p j < A q j → ∃ i, t i = j ∧ p i < q i)
    (swap : ∀ p q i, q i < p i → A p (t i) ≤ A q (t i) →
      ∃ j, t j = t i ∧ p j < q j) :
    DL (fun p => f (A p)) where
  nn _ := hf.nn _
  ex := by
    intro p q hp hq i hi
    obtain ⟨s,rfl⟩ := peel (p := p) (i := i) (by omega)
    by_cases h : A q (t i) < A (s + e i) (t i)
    · obtain ⟨j,r,hj,he,hr⟩ := hf.ex hp hq _ h
      obtain ⟨b,rfl,hb⟩ := lift _ _ j hj
      rw [inc, add_right_comm (A s)] at he
      have hr' := add_right_cancel he
      subst r
      exact ⟨b, s + e b, hb, add_right_comm _ _ _, by rw [inc]; exact hr⟩
    obtain ⟨j,hj,hlt⟩ := swap _ _ i hi (le_of_not_gt h)
    exact ⟨j,s+e j,hlt,add_right_comm _ _ _,by rw [inc,hj,← inc]; exact hp⟩
  sig p := by
    have h := (hf.sig (A p)).pull t (fun _ => 1)
    unfold Hess
    simpa only [Hess,inc,one_mul] using h

def dup (x : I) (p : Option I → ℕ) (j : I) : ℕ :=
  p (some j) + if j = x then p none else 0

@[simp] theorem dup_inc (p : Option I → ℕ) (x : I) (i : Option I) :
    dup x (p + e i) = dup x p + e (i.getD x) := by
  funext j
  cases i with
  | none => by_cases h : j = x <;> simp [dup,e,h,add_assoc]
  | some i =>
    by_cases h : j = x <;> by_cases hj : j = i <;>
      simp [dup,e,Pi.single_apply,h,hj] <;> omega

theorem DL.dup_dl (hf : DL f) (x : I) : DL (fun p => f (dup x p)) := by
  apply hf.clone (fun i => i.getD x) _ (fun p i => dup_inc p x i)
  · intro p q j h
    by_cases hj : j = x
    · subst j
      simp [dup] at h
      by_cases hp : p none < q none
      · exact ⟨none,rfl,hp⟩
      exact ⟨some x,rfl,by omega⟩
    exact ⟨some j,rfl,by simpa [dup,hj] using h⟩
  intro p q i hi h
  cases i with
  | none =>
    simp [dup] at h
    exact ⟨some x,rfl,by omega⟩
  | some i =>
    by_cases hx : i = x
    · subst i; simp [dup] at h; exact ⟨none,rfl,by omega⟩
    simp [dup,hx] at h; omega

def extend (p : I → ℕ) : Option I → ℕ
  | none => 0
  | some i => p i

theorem DL.drop {g : Arr (Option I)} (hg : DL g) : DL (fun p => g (extend p)) := by
  apply hg.face some
  · intro p i
    funext j; cases j <;> simp [extend,e,Pi.single_apply]
  · exact fun _ _ _ h => h
  · rintro p q (_|j) h
    · simp [extend] at h
    exact ⟨j,rfl,h⟩

end TreeNarayana
