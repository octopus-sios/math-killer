import Conjectures.BinderVecchiRefinedHodgeRoots.Koszul
/-! Projecting boundaries. -/
namespace BinderVecchiRefinedHodgeRoots.Example
noncomputable section
open Classical Function Set
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {A B C I J : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype J]

/-- On a coordinate block of cycles it suffices to write the incoming
rows as linear combinations of a small number of rows. -/
theorem compress (P : Matrix B A ℚ) (Q : Matrix C B ℚ) (zero : Q * P = 0)
    (g : I → B) (hg : Injective g) (kill : ∀ a i, Q a (g i) = 0)
    (L : Matrix I J ℚ) (T : Matrix J A ℚ) (e : ∀ i u, P (g i) u = (L*T) i u) :
    Fintype.card I ≤ (Fintype.card B - (P.rank + Q.rank)) + Fintype.card J := by
  let R := {w : B // w ∉ Set.range g}
  let E : I ⊕ R ≃ B :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl R)).trans
      (Equiv.sumCompl (· ∈ Set.range g))
  have inl (x : I) : E (.inl x) = g x := rfl
  have inr (x : R) : E (.inr x) = x.val := rfl
  have card : Fintype.card I + Fintype.card R = Fintype.card B := by
    simpa using Fintype.card_congr E
  let S : Matrix (J ⊕ R) A ℚ :=
    Matrix.of (fun a b => Sum.elim (fun j => T j b) (fun w : R => P w.val b) a)
  let D : Matrix C (J ⊕ R) ℚ :=
    Matrix.of (fun c => Sum.elim (fun _ => 0) (fun w : R => Q c w.val))
  have z : D * S = 0 := by
    ext a b
    have h := congrArg (fun U : Matrix C A ℚ => U a b) zero
    change (Q*P) a b = 0 at h
    rw [Matrix.mul_apply,← E.sum_comp,Fintype.sum_sum_type] at h
    simpa [inl,inr,kill,D,S,Matrix.mul_apply,Fintype.sum_sum_type] using h
  have hp : P.rank ≤ S.rank := by
    let V : Matrix B (J ⊕ R) ℚ := Matrix.of (fun b =>
      Sum.elim (fun i => Sum.elim (L i) (fun _ => 0))
        (fun w : R => Sum.elim (fun _ => 0) (fun v => if w = v then 1 else 0)) (E.symm b))
    have p : P = V * S := by
      ext b a
      obtain ⟨i | w,rfl⟩ := E.surjective b
      · rw [show P (E (.inl i)) a = (L*T) i a from e i a]
        simp [V,S,Matrix.mul_apply,Fintype.sum_sum_type]
      · rw [Matrix.mul_apply,Fintype.sum_sum_type,Finset.sum_eq_zero (by
          intro j _
          simp [V]),zero_add,Finset.sum_eq_single w]
        · simp [V,S] <;> rfl
        · intro v _ h
          simp [V,Ne.symm h]
        simp
    rw [p]; exact Matrix.rank_mul_le_right V S
  have hq : Q.rank ≤ D.rank := by
    let V : Matrix (J ⊕ R) B ℚ := Matrix.of
      (Sum.elim (fun _ _ => 0) (fun w : R => fun b => if w.val = b then 1 else 0))
    have p : Q = D * V := by
      ext c b
      obtain ⟨i | w,rfl⟩ := E.surjective b
      · have n (v : R) : v.val ≠ g i := fun h => v.property ⟨i,h.symm⟩
        simp [V,D,Matrix.mul_apply,Fintype.sum_sum_type,inl,kill,n]
      · rw [Matrix.mul_apply,Fintype.sum_sum_type,Finset.sum_eq_zero (by
          intro j _
          simp [D]),zero_add,Finset.sum_eq_single w]
        · simp [V,D,inr]
        · intro v _ h
          have n : v.val ≠ w.val := fun e => h (Subtype.ext e)
          simp [V,inr,n]
        simp
    rw [p]; exact Matrix.rank_mul_le_left D V
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero z
  rw [Fintype.card_sum] at h
  omega

variable {E : Type} [Fintype E] {d : ℕ} (M : Flats E 4)
abbrev D (E : Type) := E ⊕ E
abbrev RingMon (M : Flats E 4) (d : ℕ) := Mon (double M) d
abbrev Column (M : Flats E 4) (d : ℕ) := RingMon M (d-1) × D E × D E

def term (F : Set (Option (D E))) (u : Column M d) (x : D E) : ℚ :=
  (if x = u.2.2 then ray F u.2.1 else 0) -
  (if x = u.2.1 then ray F u.2.2 else 0)

def half (A : Set E) (i : Bool) : Set (Option (D E)) :=
  if i then rect A ∅ 0 else rect ∅ A 0

theorem term_add (A B : Set E) (u : Column M d) (x : D E) :
    term M (d := d) (rect A B 0) u x =
      term M (d := d) (half A true) u x + term M (d := d) (half B false) u x := by
  have e (y : D E) : ray (rect A B 0) y = ray (half A true) y + ray (half B false) y := by
    cases y <;> simp [half,ray]
  simp only [term,e]
  split <;> split <;> ring

def side (A : Set E) (m : MS (D E)) (i : Bool) (x : D E) (u : Column M d) : ℚ :=
  if u.1.val = m then term M (d := d) (half A i) u x else 0

theorem terms (A B : Set E) (m : MS (D E)) (x : D E) (u : Column M d) :
    (if u.1.val = m then term M (d := d) (rect A B 0) u x else 0) =
    side M (d := d) A m true x u + side M (d := d) B m false x u := by
  unfold side
  split <;> simp [term_add M (d := d)]

theorem entry_one (F : Set (Option E)) (m : MS E) (a : E) :
    entry {F} m a = if m = 0 then ray F a else 0 := by
  by_cases e : m = 0
  · subst m; exact (entry_cons 0 F a).trans (if_pos rfl).symm
  rw [if_neg e]
  by_contra h
  obtain ⟨G,g,_⟩ := entry_ne a h
  have c := congrArg Multiset.card g
  simp at c
  contradiction

theorem entry_three {A B C : Set (Option E)} (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (m : MS E) (x : E) : entry {A,B,C} m x =
    (if m = {B,C} then ray A x else 0) +
    (if m = {A,C} then ray B x else 0) +
    (if m = {A,B} then ray C x else 0) := by
  have sub : ({A,B,C} : Finset (Set (Option E))) ⊆ Finset.univ := Finset.subset_univ _
  unfold entry
  rw [← Finset.sum_subset sub (by
    intro F _ h
    apply if_neg
    intro e
    apply h
    have g : F ∈ ({A,B,C} : MS E) := by rw [e]; simp
    simpa using g)]
  have l : ({A,B,C} : MS E) = A ::ₘ m ↔ m = {B,C} := by simp [eq_comm]
  have r : ({A,B,C} : MS E) = B ::ₘ m ↔ m = {A,C} := by
    change A ::ₘ B ::ₘ _ = _ ↔ _
    rw [Multiset.cons_swap]
    simp [eq_comm]
  have t : ({A,B,C} : MS E) = C ::ₘ m ↔ m = {A,B} := by
    change A ::ₘ B ::ₘ C ::ₘ 0 = _ ↔ _
    rw [Multiset.cons_swap B C, Multiset.cons_swap A C]
    simp [eq_comm]
  rw [Finset.sum_insert (by simp [ab,ac]),Finset.sum_insert (by simp [bc]),
    Finset.sum_singleton]
  simp only [l,r,t,add_assoc]

theorem killed {m : RingMon M d} {G : Set (Option (D E))} (h : G ∈ m.val)
    (k : (double M).has G 6) (j : none ∉ G) (x : D E) (s : some x ∉ G)
    (a : RingMon M (d+1)) : Q (double M) d a (m,x) = 0 := by
  change entry a.val m.val x = 0
  by_contra n
  obtain ⟨F,e,r⟩ := entry_ne x n
  have ok := a.property.2
  rw [e] at ok
  have t : F ∈ F ::ₘ m.val := Multiset.mem_cons_self _ _
  obtain ⟨⟨b,p⟩,_,u⟩ := ok.1 _ t
  have hb : b < 7 := ((double M).grade p (double M).top (subset_univ _)).resolve_right
    (fun z => u z.2)
  have l : F ⊆ G := by
    rcases ok.2 _ t _ (Multiset.mem_cons_of_mem h) with l | l
    · exact l
    exact (((double M).grade k p l).resolve_left (by omega)).2.symm.subset
  exact r (by simp [ray,show some x ∉ F from fun y => s (l y),show none ∉ F from fun y => j (l y)])

end
end BinderVecchiRefinedHodgeRoots.Example
