import Conjectures.YiboGaoWeylConvexBalance.Rank

/-! # Counting in one diagram component of a convex set

At a fixed base x, restrict the sector cover to a union S of components.
An uncovered chamber y has displacement with no right descent in S.
It commutes with the corresponding generators. The active neighbours
at x can therefore be copied at y by geodesic convexity, without any
assumption on a decomposition of C or on parabolic subgroups.
-/

namespace YiboGaoWeylConvexBalance.Cuts

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

noncomputable section
open Classical Finset


def Detached (M : CoxeterMatrix B) (S : Finset B) :=
  ∀ i ∈ S, ∀ j ∉ S, M i j = 2

lemma orthogonal {S : Finset B} (sep : Detached M S) {v : W}
    (no : ∀ i ∈ S, ¬ cs.IsRightDescent v i) :
    ∀ i ∈ S, s i * v = v * s i := by
  obtain ⟨a,ra,rfl⟩ := cs.exists_isReduced v
  induction a with
  | nil => simp
  | cons j a ih =>
    have r : cs.IsReduced a := ra.drop 1
    have tail (i) (hi : i ∈ S) : ¬ cs.IsRightDescent (π a) i := by
      intro hd
      apply no i hi
      rw [← isRightInversion_simple_iff_isRightDescent, ← rightInvSeq_iff cs ra]
      rw [← isRightInversion_simple_iff_isRightDescent, ← rightInvSeq_iff cs r] at hd
      exact List.mem_cons_of_mem _ hd
    have comm := ih r tail
    have out : j ∉ S := by
      intro hj
      apply no j hj
      unfold IsRightDescent
      rw [ra.eq,wordProd_cons,comm j hj,simple_mul_simple_cancel_right,r.eq,List.length_cons]
      omega
    intro i hi
    rw [wordProd_cons,← mul_assoc,commute_simple cs (sep i hi j out),mul_assoc,comm i hi,mul_assoc]

lemma copy_neighbour {C : Finset W} (cv : Convex cs C) {x y : W} (hy : y ∈ C)
    {i : B} (hi : s i * x ∈ C) (miss : ¬away cs x i y)
    (comm : s i * (y*x⁻¹) = y*x⁻¹ * s i) :
    s i * y ∈ sector cs C x i := by
  have up : ℓ (y*x⁻¹ * s i) = ℓ (y*x⁻¹) + 1 := by
    unfold away IsRightDescent at miss
    rcases cs.length_mul_simple (y*x⁻¹) i with h|h <;> omega
  apply mem_filter.mpr
  constructor
  · apply cv _ hi _ hy
    rw [shift,shift,shift,up,mul_assoc (s i) y x⁻¹,comm,simple_mul_simple_cancel_right]
    simp
  · unfold away IsRightDescent
    rw [mul_assoc (s i) y,comm,simple_mul_simple_cancel_right,up]
    omega

lemma copy_other {x y : W} {i j : B} (ne : s i ≠ s j)
    (comm : s j * (y*x⁻¹) = y*x⁻¹ * s j) (miss : ¬away cs x j y) :
    ¬away cs x j (s i*y) := by
  have no : ¬cs.IsRightInversion (s i) (s j) := by
    rw [isRightInversion_simple_iff_isRightDescent,isRightDescent_iff,length_simple]
    intro eq
    have eq1 := cs.length_eq_zero_iff.mp (show ℓ (s i * s j) = 0 by omega)
    exact ne (by simpa using congrArg (· * s j) eq1)
  have f := translate_iff cs (s i*(y*x⁻¹)) (y*x⁻¹) (s j)
  rw [← comm, mul_inv_cancel_right,mul_inv_cancel_right] at f
  intro hit
  apply miss
  rw [away,← isRightInversion_simple_iff_isRightDescent]
  exact (not_not.mp (f.not.mp no)).mp (by
    rw [isRightInversion_simple_iff_isRightDescent,← mul_assoc]; exact hit)

lemma commute_square {C : Finset W} (cv : Convex cs C) {y : W} {i j : B}
    (hij : M i j = 2) (ne : s i ≠ s j)
    (hi : s i*y ∈ C) (hj : s j*y ∈ C) : s i * s j * y ∈ C := by
  have two : ℓ (s j * s i) = 2 := by
    rcases cs.length_mul_simple (s j) i with e|e
    · simpa using e
    · rw [cs.length_simple] at e
      have eq := cs.length_eq_zero_iff.mp (show ℓ (s j * s i) = 0 by omega)
      exact False.elim (ne.symm (by simpa using congrArg (· * s i) eq))
  have eq : dist cs (s i*y) (s i*s j*y) = 1 := by
    rw [shift,mul_inv_cancel_right,commute_simple cs hij,
      cs.simple_mul_simple_cancel_right,cs.length_simple]
  apply cv _ hi _ hj
  rw [eq,shift,mul_inv_cancel_right,two,mul_assoc,shift,mul_inv_cancel,one_mul,cs.length_simple]

lemma copy_pair {C : Finset W} (cv : Convex cs C) {x : W} {i j : B}
    (hij : M i j = 2) (hi : s i*x ∈ C) (hj : s j*x ∈ C) :
    ∃ g : W, ∀ y ∈ C, ¬away cs x i y → ¬away cs x j y →
      s i*(y*x⁻¹) = y*x⁻¹*s i → s j*(y*x⁻¹) = y*x⁻¹*s j →
      g*y ∈ sector cs C x i ∩ sector cs C x j := by
  by_cases ne : s i = s j
  · refine ⟨s i,fun y hy mi mj ci cj => mem_inter.mpr ⟨?_,?_⟩⟩
    · exact copy_neighbour cs cv hy hi mi ci
    · rw [ne]; exact copy_neighbour cs cv hy hj mj cj
  refine ⟨s i * s j,fun y hy mi mj ci cj => ?_⟩
  have yi := (mem_filter.mp (copy_neighbour cs cv hy hi mi ci)).1
  have yj := (mem_filter.mp (copy_neighbour cs cv hy hj mj cj)).1
  have z := commute_square cs cv hij ne yi yj
  have both (a b : B) (ab : M a b = 2) (neq : s a ≠ s b)
      (miss : ¬away cs x a y) (comm : s a*(y*x⁻¹) = y*x⁻¹*s a) :
      away cs x a (s a*s b*y) := by
    have no := copy_other cs neq.symm comm miss
    have u : s a*(s b*y*x⁻¹) = s b*y*x⁻¹*s a := by
      rw [mul_assoc (s b) y,← mul_assoc,commute_simple cs ab,mul_assoc,comm,← mul_assoc (s b) (y*x⁻¹)]
    unfold away IsRightDescent at no ⊢
    rw [mul_assoc (s a) (s b), mul_assoc (s a) (s b * y),u,simple_mul_simple_cancel_right]
    rcases cs.length_mul_simple (s b*y*x⁻¹) a with he|he <;> omega
  apply mem_inter.mpr
  refine ⟨mem_filter.mpr ⟨z,both i j hij ne mi ci⟩,mem_filter.mpr ⟨z,?_⟩⟩
  rw [commute_simple cs hij]
  exact both j i ((M.symmetric j i).trans hij) (Ne.symm ne) mj cj

end

end YiboGaoWeylConvexBalance.Cuts
