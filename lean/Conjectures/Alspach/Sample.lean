import Conjectures.Alspach.Scalar

/-! Simultaneous singleton and pair counts in a fixed-size sample. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach


variable {X Y J : Type*} {A : Finset X} {F : Finset Y}
    {req : Y → Finset X} {k : ℕ}

def kept (A : Finset X) (F : Finset Y) (req : Y → Finset X) :=
  F.filter fun y => req y ⊆ A

lemma kept_step (A D : Finset X) (F : Finset Y) (req : Y → Finset X) :
    kept (A \ D) F req = (kept A F req).filter fun y => Disjoint (req y) D := by
  ext y
  simp only [kept,mem_filter,subset_iff,mem_sdiff,disjoint_left]
  grind

lemma Test.kept_test (test : Test F req A k) (B : Finset X) :
    Test (kept B F req) req B k where
  reqSub _ hy := (mem_filter.mp hy).2
  size _ hy := test.size _ (mem_filter.mp hy).1
  small := test.small
  load x := (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (test.load x)

def curve (m j c : ℝ) (k : ℕ) := c * ((m-j)/m)^k

lemma curve_step {m j c : ℝ} (pos : 0 ≤ j) (mj : j < m) (hm : 1 ≤ m)
    (hc : 0 ≤ c) (cm : c ≤ 2*m) (hk : k ≤ 2) :
    |curve m (j+1) c k - curve m j c k| ≤ 10 ∧
    |curve m (j+1) c k - curve m j c k + k*(1/(m-j))*curve m j c k| ≤ 2/m := by
  have pm : 0 < m := by linarith
  have pj : 0 < m-j := by linarith
  unfold curve
  interval_cases k
  · simp [div_nonneg (by norm_num : (0:ℝ) ≤ 2) pm.le]
  · norm_num
    constructor <;> rw [abs_le] <;> constructor <;> field_simp <;>
      nlinarith [mul_le_mul_of_nonneg_right cm pj.le]
  · have eq : c*((m-(j+1))/m)^2 - c*((m-j)/m)^2 = c*(1-2*(m-j))/m^2 := by ring
    rw [eq]
    constructor
    · rw [abs_le]
      constructor <;> field_simp <;>
        nlinarith [mul_le_mul_of_nonneg_right cm pm.le,mul_nonneg hc pos,mul_nonneg hc pj.le]
    · rw [show (c*(1-2*(m-j))/m^2) + (↑(2:ℕ):ℝ)*(1/(m-j))*(c*((m-j)/m)^2) =
          c/m^2 by push_cast; field_simp; ring,abs_of_nonneg (by positivity)]
      field_simp
      linarith

def sign (x : Bool) : ℝ := if x then 1 else -1

lemma sign_abs (x : Bool) : |sign x| = 1 := by cases x <;> norm_num [sign]

lemma control_pair {x target b η j : ℝ}
    (h : ∀ s, err (sign s) x target b η j ≤ 0) :
    |x - target| ≤ b + 32 + j*η := by
  have u := h true
  have l := h false
  norm_num [err,sign] at u l
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma sample_law (A : Finset X) (ha : 0 < (#A : ℝ)) :
    ∃ P : Law X, P.dom = A ∧ Hazards P (fun x => {x}) A (1/#A) 0 := by
  have sw : ∑ _x ∈ A, (1:ℝ)/#A = 1 := by
    rw [sum_const,nsmul_eq_mul]
    field_simp
  let P : Law X := ⟨A, fun _ => 1/#A,fun _ _ => by positivity,sw⟩
  refine ⟨P,rfl,?_,?_,?_,le_rfl⟩
  · intro; simp
  · intro x hx
    unfold Law.avg
    rw [sum_eq_single_of_mem x (show x ∈ P.dom from hx)]
    · simp [P,yes]
    · intro y _ h
      simp [yes,Ne.symm h]
  · intro x hx y hy ne
    apply P.below
    intro z _
    have n : ¬(x = z ∧ y = z) := fun h => ne (h.1.trans h.2.symm)
    simp [yes,n]

set_option maxHeartbeats 800000 in
theorem sample (T : Finset J) (A : Finset X)
    (F : J → Finset Y) (R : J → Y → Finset X) (k : J → ℕ)
    (ok : ∀ i ∈ T, Test (F i) (R i) A (k i)) (bound : ∀ i ∈ T, #(F i) ≤ 2 * #A)
    {s : ℕ} (size : s ≤ #A) (pos : 0 < #A)
    {r b η : ℝ} (hr : 0 < r) (he : 4096*r ≤ η) (he' : η ≤ 1) (hm : 2/(#A:ℝ) ≤ η/4)
    (budget : (s+1:ℝ)*(#T*2*fee r b) < 1) :
    ∃ B ⊆ A, #B = #A-s ∧ ∀ i ∈ T,
      |(#(kept B (F i) (R i)) : ℝ) - curve #A s #(F i) (k i)| ≤ b+32+s*η := by
  let Xj (j : ℕ) (B : Finset X) (i : J × Bool) :=
    err (sign i.2) #(kept B (F i.1) (R i.1)) (curve #A j #(F i.1) (k i.1)) b η j
  let status (j : ℕ) (B : Finset X) := B ⊆ A ∧ #B = #A - j
  let tests := T ×ˢ (univ : Finset Bool)
  have both (i : J) (hi : i ∈ T) (s : Bool) : (i,s) ∈ tests := mem_product.mpr ⟨hi,mem_univ _⟩
  suffices ∃ B, status s B ∧ ∀ i ∈ tests, Xj s B i ≤ 0 by
    obtain ⟨B,hB,g⟩ := this
    exact ⟨B,hB.1,hB.2,fun i hi => control_pair (fun u => g (i,u) (both i hi u))⟩
  refine follow (Ω := X) tests s A status Xj (fun _ => r) (fun _ => b)
    (fun _ _ => ⟨hr,by linarith⟩) ?_ ⟨Subset.rfl,by simp⟩ ?_ ?_
  · simpa [tests] using budget
  · intro i hi
    have eq : kept A (F i.1) (R i.1) = F i.1 := filter_eq_self.mpr (ok i.1 (mem_product.mp hi).1).reqSub
    have pa : (#A:ℝ) ≠ 0 := by positivity
    simp [Xj,eq,curve,div_self pa,err]
  · intro j hj B hB _
    have live : 0 < #B := by rw [hB.2]; omega
    obtain ⟨P,dP,z⟩ := sample_law B (by positivity)
    refine ⟨P,fun x => B \ {x},fun x hx => ⟨sdiff_subset.trans hB.1,?_⟩,?_⟩
    · rw [dP] at hx
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx),hB.2,card_singleton]
      omega
    intro i hi
    obtain ⟨ii,u⟩ := i
    have it := (mem_product.mp hi).1
    have jA : (j:ℝ) < #A := by exact_mod_cast (hj.trans_le size)
    have Bj : (#B:ℝ) = #A-(j:ℝ) := by rw [hB.2,Nat.cast_sub (hj.le.trans size)]
    obtain ⟨move,ref⟩ := curve_step (by positivity) jA (by exact_mod_cast pos)
      (by positivity) (show (#(F ii):ℝ) ≤ 2*#A by exact_mod_cast bound ii it) (ok ii it).small
    simp only [Xj,Nat.cast_succ,kept_step]
    rw [← Bj] at ref
    exact ((ok ii it).kept_test B).control z (by positivity) (sign_abs u) move
      (by rw [mul_zero]; linarith) (ref.trans hm) (by positivity) hr he he'

end Alspach
