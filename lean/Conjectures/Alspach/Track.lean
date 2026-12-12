import Conjectures.Alspach.Stage

/-! Local regularity of the residual triple system from the
singleton and link tests. We keep tracking the link of a point even
after that point has itself been removed. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {X J : Type*} {A B : Finset X} {H S : Finset (Finset X)}


structure TripleSystem (A : Finset X) (H : Finset (Finset X)) : Prop where
  sub : ∀ F ∈ H, F ⊆ A
  size : ∀ F ∈ H, #F = 3
  pair : ∀ x y, x ≠ y → #(H.filter fun E => x ∈ E ∧ y ∈ E) ≤ 2

def items (A : Finset X) (H : Finset (Finset X)) : Option X → Finset (Finset X)
  | none => A.image fun x => {x}
  | some x => H.filter fun F => x ∈ F

def need : Option X → Finset X → Finset X
  | none => id
  | some x => fun F => F.erase x

def dim : Option X → ℕ
  | none => 1
  | some _ => 2

lemma TripleSystem.test (h : TripleSystem A H) (i : Option X) :
    Test (items A H i) (need i) A (dim i) := by
  cases i with
  | some x =>
    refine ⟨fun F hf => (erase_subset ..).trans (h.sub F (mem_filter.mp hf).1),
      ?_,le_refl _,?_⟩
    · intro F hf
      obtain ⟨hh,hx⟩ := mem_filter.mp hf
      rw [need,card_erase_of_mem hx,h.size _ hh]
      rfl
    · intro y
      by_cases eq : x = y
      · simp [← eq,need]
      refine le_trans (card_le_card ?_) (h.pair x y eq)
      intro F hf
      simp only [need,items,mem_filter,mem_erase] at hf ⊢
      tauto
  | none =>
    refine ⟨?_,?_,by norm_num [dim],?_⟩
    · intro F hf
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
      exact singleton_subset_iff.mpr hx
    · intro F hf
      obtain ⟨x,_,rfl⟩ := mem_image.mp hf
      rfl
    · intro y
      apply le_trans _ (show #({{y}} : Finset (Finset X)) ≤ 2 by simp)
      apply card_le_card
      intro E hy
      obtain ⟨he,hy⟩ := mem_filter.mp hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp he
      simpa using congrArg (fun z : X => ({z} : Finset X)) (mem_singleton.mp hy).symm

lemma live_card (H : Finset (Finset X)) (sub : B ⊆ A) :
    #(kept B (items A H none) (need none)) = #B := by
  have eq : kept B (items A H none) (need none) = B.image fun x => {x} := by
    ext E
    rw [kept,mem_filter,items,need,mem_image,mem_image,id_eq]
    constructor
    · rintro ⟨⟨x,_,rfl⟩,xs⟩
      exact ⟨x,singleton_subset_iff.mp xs,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,sub hx,rfl⟩,singleton_subset_iff.mpr hx⟩
  rw [eq,card_image_of_injOn (by intro x _ y _; simp)]

lemma live_deg (A : Finset X) (H : Finset (Finset X)) {x : X} (hx : x ∈ B) :
    #(kept B (items A H (some x)) (need (some x))) = deg (kept B H id) x := by
  unfold deg
  congr 1
  ext E
  simp only [kept,items,need,mem_filter,id_eq,subset_iff,mem_erase]
  grind

/-- Symmetric reference trajectories; the initial target for point
degrees is allowed a discrepancy of 32 + b. -/
def start (A : Finset X) (R : ℝ) : Option X → ℝ
  | none => #A
  | some _ => R

def stat (A : Finset X) (H : Finset (Finset X)) (m R b η : ℝ)
    (j : ℕ) (s : Stage X) (i : Option X) (z : Bool) :=
  err (sign z) #(kept s.free (items A H i) (need i))
    (curve m j (start A R i) (dim i)) b η j

structure Params (m R b η r w u B ρ : ℝ) (N : ℕ) : Prop where
  m1 : 1 ≤ m
  R0 : 0 ≤ R
  Rm : R ≤ 2*m
  b0 : 0 ≤ b
  η1 : η ≤ 1
  r0 : 0 < r
  re : 4096*r ≤ η
  tiny : 2/m ≤ η/4
  w0 : 0 ≤ w
  w1 : w ≤ 1
  up : 0 < u
  rho : 0 < ρ
  rho1 : 2048*ρ ≤ 1
  B0 : 0 ≤ B
  stop : (N:ℝ) < m
  pad : 2*(b+32+N*η) ≤ m-N
  limit : 3*(R+(b+32+N*η)) ≤ u
  gap : 2*(b+32+N*η) ≤ w * curve m N R 2
  drift : 4*m ≤ (η/4)*((m-N)*curve m N R 2)

def cap (m R b η j : ℝ) := curve m j R 2 + (b + 32 + j * η)

variable {m R b η r w u C ρ : ℝ} {N j : ℕ} {s : Stage X} {P : Law (Finset X)}

lemma bounds (q : Params m R b η r w u C ρ N) (hj : j ≤ N) :
    0 < cap m R b η j ∧ 3*cap m R b η j ≤ u ∧
    2*(b+32+j*η) ≤ w * cap m R b η j ∧
    2*m * (2/((m-j)*cap m R b η j)) ≤ η/4 := by
  have pj : (j:ℝ) ≤ N := by exact_mod_cast hj
  have pm : 0 < m := by linarith [q.m1]
  have mn : 0 < m - N := sub_pos.mpr q.stop
  have mj : 0 < m - j := by linarith
  have r0 := q.R0
  have ep : 0 ≤ η := by linarith [q.re,q.r0]
  have pb : b+32+j*η > 0 := by linarith [q.b0,mul_nonneg (Nat.cast_nonneg j) ep]
  have pb' : b+32+j*η ≤ b+32+N*η := by gcongr
  have low : curve m N R 2 ≤ curve m j R 2 := by
    unfold curve
    gcongr
  have high : curve m j R 2 ≤ R := by
    refine mul_le_of_le_one_right r0 (pow_le_one₀ (by positivity) ?_)
    rw [div_le_one pm]
    simp
  have sc : 0 ≤ curve m N R 2 := by unfold curve; positivity
  have pc : 0 < cap m R b η j := by unfold cap; linarith
  have lo : curve m N R 2 ≤ cap m R b η j := by unfold cap; linarith
  refine ⟨pc,by unfold cap; linarith [q.limit],?_,?_⟩
  · linarith [q.gap,mul_le_mul_of_nonneg_left lo q.w0]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have l : (m-N)*curve m N R 2 ≤ (m-j)*cap m R b η j := by gcongr
  linarith [q.drift,mul_le_mul_of_nonneg_left l (show 0 ≤ η/4 by positivity)]

lemma TripleSystem.now (g : TripleSystem A H) (q : Params m R b η r w u C ρ N) (hj : j ≤ N)
    (card : (#A:ℝ) ≤ m/2) (gs : GoodStage A H s)
    (ok : ∀ i ∈ insert none (A.image some), ∀ z, stat A H m R b η j s i z ≤ 0) :
    ∃ P, Lottery s.free (kept s.free H id) (cap m R b η j) (m-j) P ∧
    ∀ x ∈ s.free, cap m R b η j - (deg (kept s.free H id) x : ℝ) ≤ w * cap m R b η j := by
  obtain ⟨lc,_,gap,_⟩ := bounds q hj
  have mj : 0 < m-j := by linarith [q.stop,show (j:ℝ) ≤ N by exact_mod_cast hj]
  have small : (#s.free:ℝ) ≤ m-j := by
    have d := control_pair (ok none (by simp))
    rw [live_card H gs.1,start,dim,curve,pow_one] at d
    have pm : 0 < m := by linarith [q.m1]
    have l : (#A:ℝ)*((m-j)/m) ≤ (m-j)/2 := by
      rw [← mul_div_assoc,div_le_iff₀ pm]
      nlinarith [mul_le_mul_of_nonneg_right card mj.le]
    have e : 0 ≤ η := by linarith [q.r0,q.re]
    have pl : (j:ℝ) ≤ N := by exact_mod_cast hj
    linarith [q.pad,(abs_le.mp d).2,mul_le_mul_of_nonneg_right pl e]
  have bd (x : X) (hx : x ∈ s.free) :
      |(deg (kept s.free H id) x : ℝ) - curve m j R 2| ≤ b + 32 + j*η := by
    have d := control_pair (ok (some x) (by simp [gs.1 hx]))
    rw [live_deg A H hx] at d
    exact d
  have l : Live s.free (kept s.free H id) (cap m R b η j) := by
    refine ⟨fun _ hf => (mem_filter.mp hf).2,fun _ hf => g.size _ (mem_filter.mp hf).1,
      fun x y ne => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (g.pair x y ne),fun x hx => ?_⟩
    unfold cap
    linarith [(abs_le.mp (bd x hx)).2]
  obtain ⟨P,lot⟩ := l.lottery small mj lc
  refine ⟨P,lot,fun x hx => ?_⟩
  have := (abs_le.mp (bd x hx)).1
  unfold cap at *
  linarith

end Alspach
