import Conjectures.YiboGaoWeylConvexBalance.HeapWords

/-!
# Local obstructions from full commutativity

In a simply laced diagram every two consecutive occurrences of a
letter enclose at least two dependent letters. This uses the defining
braid relation and invariance of letter counts under commutations;
it does not import a classification of fully commutative heaps.
-/

namespace YiboGaoWeylConvexBalance.Cuts

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

private lemma perm_of_moves {a b : List B} (h : Commutations M a b) : a.Perm b := by
  induction h with
  | refl => exact .refl _
  | swap => exact .swap ..
  | cons _ _ ih => exact .cons _ ih
  | trans _ _ h g => exact h.trans g

private lemma commute_block {i : B} (b : List B) (h : ∀ j ∈ b, M i j = 2) :
    s i * π b = π b * s i := by
  induction b with
  | nil => simp
  | cons j b ih =>
    rw [wordProd_cons,← mul_assoc,commute_simple cs (h j (by simp)),mul_assoc,
      ih (fun k hk => h k (by simp [hk])),mul_assoc]

private lemma no_repeat {a : List B} (ra : cs.IsReduced a) (l b r : List B) (i : B)
    (e : a = l ++ i :: (b ++ i :: r)) (comm : ∀ j ∈ b, M i j = 2) : False := by
  rw [e,CoxeterSystem.IsReduced] at ra
  have le := cs.length_wordProd_le (l ++ b ++ r)
  simp only [wordProd_append,wordProd_cons,List.length_append,List.length_cons] at ra le
  rw [← mul_assoc (s i),commute_block cs b comm,mul_assoc (π b),cs.simple_mul_simple_cancel_left,
    ← mul_assoc] at ra
  omega

private lemma no_triple {a : List B} (ra : cs.IsReduced a)
    (fc : FullyCommutative cs (π a)) (l b c r : List B) (i j : B) (h : M i j = 3)
    (e : a = l ++ i :: (b ++ j :: (c ++ i :: r)))
    (hb : ∀ k ∈ b, M i k = 2) (hc : ∀ k ∈ c, M i k = 2) : False := by
  classical
  have braid : s i * (s j * s i) = s j * (s i * s j) := by
    have eq := cs.wordProd_braidWord_eq j i
    unfold braidWord at eq
    rw [M.symmetric j i,h] at eq
    change π [i,j,i] = π [j,i,j] at eq
    simpa [wordProd_cons] using eq
  let d := l ++ b ++ j :: i :: j :: (c ++ r)
  have pd : π d = π a := by
    rw [e]
    simp only [d,wordProd_cons,wordProd_append]
    rw [← mul_assoc (s i) (π b),commute_block cs b hb,
      ← mul_assoc (π c),← commute_block cs c hc]
    simp only [mul_assoc]
    rw [← mul_assoc (s j) (s i) (π c * π r), ← mul_assoc (s i) (s j * s i),braid]
    simp only [mul_assoc]
  have rd : cs.IsReduced d := by
    rw [CoxeterSystem.IsReduced,pd,ra.eq,e]
    simp [d]; omega
  have ne : j ≠ i := by intro eq; subst j; simp at h
  have diff := (perm_of_moves (fc a d ra rd rfl pd)).count_eq i
  rw [e] at diff
  simp [d,ne] at diff
  omega

private def gapWord (a : List B) (x y : Fin a.length) :=
  (a.drop (x.val+1)).take (y.val-(x.val+1))

private lemma cut_word {a : List B} {x y : Fin a.length} (lt : x < y) :
    a = a.take x.val ++ a.get x :: (gapWord a x y ++ a.get y :: a.drop (y.val+1)) := by
  have hd : (a.drop (x.val+1)).drop (y.val-(x.val+1)) = a.drop y.val := by
    rw [List.drop_drop,Nat.add_sub_of_le lt]
  rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_cons_drop,← hd,gapWord,
    List.take_append_drop,List.getElem_cons_drop,List.take_append_drop]

private lemma cut_three {a : List B} {x z y : Fin a.length} (xz : x < z) (zy : z < y) :
    a = a.take x.val ++ a.get x :: (gapWord a x z ++ a.get z ::
      (gapWord a z y ++ a.get y :: a.drop (y.val+1))) := by
  have hd : (a.drop (z.val+1)).drop (y.val-(z.val+1)) = a.drop y.val := by
    rw [List.drop_drop,Nat.add_sub_of_le zy]
  rw [List.get_eq_getElem (l := a) (i := y),List.getElem_cons_drop,← hd]
  unfold gapWord
  rw [
    List.take_append_drop]
  exact cut_word xz

private lemma gap_mem {a : List B} {x y : Fin a.length} {j : B}
    (h : j ∈ gapWord a x y) : ∃ z, x < z ∧ z < y ∧ a.get z = j := by
  obtain ⟨i,hi,ej⟩ := List.mem_iff_getElem.mp h
  simp only [gapWord,List.length_take,List.length_drop] at hi
  simp only [gapWord,List.getElem_take,List.getElem_drop] at ej
  exact ⟨⟨x.val+1+i,by omega⟩,by change x.val < x.val+1+i; omega,by change x.val+1+i < y.val; omega,ej⟩

/-- Two distinct blockers strictly between equal letters, if the only
possible noncommuting bond there has exponent three and the letter
does not recur in the open interval. -/
theorem blockers {a : List B} (ra : cs.IsReduced a) (fc : FullyCommutative cs (π a))
    {x y : Fin a.length} (lt : x < y) (same : a.get x = a.get y)
    (bond : ∀ z, x < z → z < y → M (a.get x) (a.get z) ≠ 2 → M (a.get x) (a.get z) = 3) :
    ∃ z w, x < z ∧ z < w ∧ w < y ∧ M (a.get x) (a.get z) ≠ 2 ∧ M (a.get x) (a.get w) ≠ 2 := by
  by_cases ex : ∃ z, x < z ∧ z < y ∧ M (a.get x) (a.get z) ≠ 2
  · obtain ⟨z,xz,zy,hz⟩ := ex
    by_contra no
    apply no_triple cs ra fc (a.take x.val) (gapWord a x z) (gapWord a z y)
      (a.drop (y.val+1)) _ _ (bond z xz zy hz)
    · simpa only [← same] using cut_three xz zy
    · intro k hk
      obtain ⟨w,xw,wz,rfl⟩ := gap_mem hk
      exact Classical.byContradiction fun hw => no ⟨w,z,xw,wz,zy,hw,hz⟩
    · intro k hk
      obtain ⟨w,zw,wy,rfl⟩ := gap_mem hk
      exact Classical.byContradiction fun hw => no ⟨z,w,xz,zw,wy,hz,hw⟩
  · exfalso
    apply no_repeat cs ra (a.take x.val) (gapWord a x y) (a.drop (y.val+1)) (a.get x)
    · simpa only [← same] using cut_word lt
    · intro k hk
      obtain ⟨w,xw,wy,rfl⟩ := gap_mem hk
      exact Classical.byContradiction fun hw => ex ⟨w,xw,wy,hw⟩

/-- Every gap between equal letters on a simply-laced path contains
*both* neighbours. If the two blockers pointed in the same direction,
apply the result recursively between them. -/
theorem typeA_alternates {n : ℕ} (sys : CoxeterSystem (CoxeterMatrix.A n) W)
    {a : List (Fin n)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a))
    {x y : Fin a.length} (lt : x < y) (same : a.get x = a.get y) :
    (∃ z, x < z ∧ z < y ∧ (a.get z).val + 1 = (a.get x).val) ∧
    (∃ z, x < z ∧ z < y ∧ (a.get z).val = (a.get x).val + 1) := by
  induction d : y.val - x.val using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    by_cases ex : ∃ z, x < z ∧ z < y ∧ a.get z = a.get x
    · obtain ⟨z,xz,zy,hz⟩ := ex
      obtain ⟨⟨u,xu,uz,eu⟩,⟨v,xv,vz,ev⟩⟩ := ih (z.val-x.val) (by omega) xz hz.symm rfl
      exact ⟨⟨u,xu,uz.trans zy,eu⟩,⟨v,xv,vz.trans zy,ev⟩⟩
    have neq (z) (xz : x < z) (zy : z < y) : a.get x ≠ a.get z :=
      fun h => ex ⟨z,xz,zy,h.symm⟩
    have edge (z) (xz : x < z) (zy : z < y)
        (e : CoxeterMatrix.A n (a.get x) (a.get z) ≠ 2) :
        CoxeterMatrix.A n (a.get x) (a.get z) = 3 ∧
        ((a.get z).val + 1 = (a.get x).val ∨ (a.get z).val = (a.get x).val + 1) := by
      simp only [CoxeterMatrix.A, Matrix.of_apply,neq z xz zy,↓reduceIte] at e ⊢
      split at e
      · next h => rw [ite_eq_left h]; exact ⟨rfl,by omega⟩
      · contradiction
    obtain ⟨z,w,xz,zw,wy,ez,ew⟩ := blockers sys ra fc lt same
      (fun z hz hy dep => (edge z hz hy dep).1)
    have diff : a.get z ≠ a.get w := by
      intro eq
      obtain ⟨⟨u,zu,uw,eu⟩,⟨v,zv,vw,ev⟩⟩ := ih (w.val-z.val) (by omega) zw eq rfl
      have u_ne := neq u (xz.trans zu) (uw.trans wy)
      have v_ne := neq v (xz.trans zv) (vw.trans wy)
      have := (edge z xz (zw.trans wy) ez).2
      omega
    rcases (edge z xz (zw.trans wy) ez).2 with low|high
    · have := (edge w (xz.trans zw) wy ew).2
      exact ⟨⟨z,xz,zw.trans wy,low⟩,⟨w,xz.trans zw,wy,by omega⟩⟩
    · have := (edge w (xz.trans zw) wy ew).2
      exact ⟨⟨w,xz.trans zw,wy,by omega⟩,⟨z,xz,zw.trans wy,high⟩⟩

end YiboGaoWeylConvexBalance.Cuts
