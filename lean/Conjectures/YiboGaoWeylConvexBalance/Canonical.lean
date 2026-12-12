import Conjectures.YiboGaoWeylConvexBalance.Blockers

/-!
# Canonical reduced words and local pruning

At each stage one may choose the greatest possible leading letter.
A visible letter can be commuted to the front. A singly blocked
letter can be commuted to a braid if the same letter is prepended.
The pruning lemmas allow an arbitrary prefix; in particular they
do not assume that suffixes inherit full commutativity.
-/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

def Visible (M : CoxeterMatrix (Fin n)) (a : List (Fin n)) (i : Fin n) :=
  ∃ l r, a = l ++ i :: r ∧ ∀ j ∈ l, M i j = 2

def Single (M : CoxeterMatrix (Fin n)) (a : List (Fin n)) (i : Fin n) :=
  ∃ l b r j, a = l ++ j :: (b ++ i :: r) ∧ M i j = 3 ∧
    (∀ k ∈ l, M i k = 2) ∧ ∀ k ∈ b, M i k = 2

def Canonical (M : CoxeterMatrix (Fin n)) : List (Fin n) → Prop
  | [] => True
  | i::a => Canonical M a ∧ ∀ j, Visible M a j → M i j = 2 → j ≤ i

private lemma commute_list {i : Fin n} {l : List (Fin n)} (h : ∀ j ∈ l, M i j = 2) :
    cs.simple i * cs.wordProd l = cs.wordProd l * cs.simple i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [wordProd_cons,← mul_assoc,commute_simple cs (h j (by simp)),mul_assoc,
      ih (fun k hk => h k (by simp [hk])),mul_assoc]

theorem canonical_word (w : W) :
    ∃ a, cs.IsReduced a ∧ cs.wordProd a = w ∧ Canonical M a := by
  classical
  induction lenEq : cs.length w generalizing w with
  | zero =>
    rw [cs.length_eq_zero_iff] at lenEq
    exact ⟨[],by simp [CoxeterSystem.IsReduced],by simp [lenEq],trivial⟩
  | succ k ih =>
    let S := Finset.univ.filter (cs.IsLeftDescent w)
    have ne : w ≠ 1 := by intro e; simp [e] at lenEq
    obtain ⟨j,hj⟩ := cs.exists_leftDescent_of_ne_one ne
    have sn : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    let i := S.max' sn
    have d : cs.IsLeftDescent w i := (Finset.mem_filter.mp (S.max'_mem sn)).2
    have l := cs.isLeftDescent_iff.mp d
    obtain ⟨a,ra,ea,ca⟩ := ih (cs.simple i*w) (by omega)
    have p : cs.wordProd (i::a) = w := by rw [wordProd_cons,ea,simple_mul_simple_cancel_left]
    have len : a.length = k := by rw [← ra.eq,ea]; omega
    refine ⟨i::a,by rw [CoxeterSystem.IsReduced,p,lenEq,List.length_cons,len],p,ca,?_⟩
    rintro u ⟨b,r,h,comm⟩ dep
    apply S.le_max'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have eu : cs.simple u * w = cs.wordProd (i::(b++r)) := by
      rw [← p,h,wordProd_cons,wordProd_cons,wordProd_append,wordProd_cons,wordProd_append,
        ← mul_assoc,commute_simple cs ((M.symmetric u i).trans dep),mul_assoc,
        ← mul_assoc (cs.simple u),commute_list cs comm,mul_assoc,
        simple_mul_simple_cancel_left]
    rw [IsLeftDescent,eu,lenEq]
    apply lt_of_le_of_lt (cs.length_wordProd_le _)
    rw [h] at len
    simp only [List.length_cons,List.length_append] at *
    omega

/-- State invariant sufficient to prove pruning: the masks may never
declare a blocker without an actual decomposition of the word. -/
def Safe (M : CoxeterMatrix (Fin n)) : List (Fin n) → Prop
  | [] => True
  | i::a => Safe M a ∧ ¬ Visible M a i ∧ ¬ Single M a i

theorem safe_of_fc {a : List (Fin n)} (l : List (Fin n))
    (r : cs.IsReduced (l++a)) (fc : FullyCommutative cs (cs.wordProd (l++a))) :
    Safe M a := by
  induction a generalizing l with
  | nil => trivial
  | cons i a ih =>
    refine ⟨ih (l++[i]) (by simpa using r) (by simpa using fc),?_,?_⟩
    · rintro ⟨b,c,h,comm⟩
      exact no_repeat cs r l b c i (by rw [h]) comm
    · rintro ⟨b,c,d,j,h,bond,hb,hc⟩
      exact no_triple cs r fc l b c d i j bond (by rw [h]) hb hc

end YiboGaoWeylConvexBalance.Automaton
