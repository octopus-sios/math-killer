import Conjectures.Schrijver.Ratio
import Conjectures.Schrijver.Matching
namespace SchrijverEulerianOrientations.Mix
open Finset Five
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {a b : ℕ} {s t : Rec}

structure Checks : Prop where
  safe : ∀ a, 0 < a → ∀ s, valid a s → Safe a s
  rows : ∀ a b, 0 < b → b ≤ a → ∀ s t, valid a s → valid b t →
    ¬(exactLow s ∧ exactLow t) → Row a b s t

noncomputable section

theorem seed_val (k) (hk : EvenTo 8 k) (x) : (val (seed k) x:ℝ) = start k x := by
  by_cases h : k=8 <;> cases x <;>
    simp [val,seed,h,nonePinned,hiVal,lowVal,pw,fw,start,Four.four]

theorem seed_budget (k) (hk : EvenTo 8 k) :
    price k (seed k) ≤ c k * factor k * extra k := by
  by_cases h : k=8
  · subst k
    have hc := c_pos (by decide : EvenTo 10 8)
    have ht : lo 8 (seed 8) = 7632204325635332467 * 2^38 * D^8 := by decide +kernel
    rw [price,ite_eq_right (by decide +kernel : ¬exactLow (seed 8)),ht,factor,extra]
    apply le_of_pow_le_pow_left₀ (by decide : 8+1 ≠ (0:ℕ)) (by norm_num [D]; positivity)
    rw [mul_pow, mul_pow (c 8),c_pow]
    norm_num [S,D,tour]
  have hr : EvenTo 6 k := by unfold EvenTo at *; omega
  have he : price k (seed k) = P k (initial k) := by
    simp [price,seed,h,exactLow,size,nonePinned]
  rw [he,Four.at_initial hr]
  simp [factor,extra,h,mul_comm]

theorem vanish (B : Checks) (hs : valid a s) (h : price a s = 0) (x) :
    (val s x:ℝ) = 0 := by
  by_cases hp : 0 < a
  · have hh := up_source hs (B.safe a hp _ hs) x
    rw [h,mul_zero] at hh
    by_contra hn
    have hu : 0 < (units (tag x):ℝ) := by unfold units D; split <;> norm_num
    have ht : 0 < (T:ℝ) := by norm_num [T]
    exact (not_lt.mpr hh) (mul_pos (mul_pos
      (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)) ht) (pow_pos hu _))
  have hz : a = 0 := by omega
  subst a
  rw [← base _ hs] at h
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.cast_nonneg _)).mp h x (mem_univ _)

theorem local_bound (B : Checks) (hs : valid a s) (ht : valid b t) (hp : 0 < b)
    (hl : b ≤ a) : ∑ x, (val s x:ℝ) * price (b-1) (step t x)^a ≤
      price a s * (((gain a b:ℝ)/1000) * price b t)^a := by
  by_cases he : exactLow s ∧ exactLow t
  · obtain ⟨hl1,hp1,ha,hq⟩ := exact_of hs he.1
    obtain ⟨hl2,hp2,hb,hr⟩ := exact_of ht he.2
    have hh := Four.sys.pair (a := a) (b := b) (z := s.q) (t := t.q) ⟨ha,hq⟩ ⟨hb,hr⟩ hp hl
    have heq : a ≠ 8 := by omega
    simpa [Fintype.sum_sum_type,step,val,price,hl1,hl2,hp1,hp2,lowVal,pw,exactLow,size,
      nonePinned,gain,heq,Four.sys] using hh
  exact sum_bound hs ht hp (B.safe _ (hp.trans_le hl) _ hs) (B.safe _ hp _ ht)
    (B.rows a b hp hl s t hs ht he)

def system (B : Checks) : System C Rec where
  mat x y := M x y
  sym := by
    have he : ∀ x y, M x y = M y x := by decide +kernel
    intro x y; rw [he]
  val s x := val s x
  nonneg _ _ := Nat.cast_nonneg _
  fixAt := step
  update := by intros; rw [update,Nat.cast_mul]
  valid := valid
  down := down
  price := price
  nn := nn
  vanishes := vanish B
  base := by intro s hs; exact base s hs
  pair := by
    intro a b s t hs ht hp hl
    apply (local_bound B hs ht hp hl).trans
    apply mul_le_mul_of_nonneg_left _ (nn _ _)
    apply pow_le_pow_left₀ (mul_nonneg (by positivity) (nn _ _))
    apply mul_le_of_le_one_left (nn _ _)
    unfold gain; split <;> norm_num

def cert (B : Checks) : Certificate Rec where
  sys := system B
  saving := {
    pos := by norm_num
    le := by norm_num
    live := valid
    down := down
    pay := by
      intro b s t hs ht hp hl
      simpa only [system,gain,hl,eq_self, and_self, ite_true,Nat.cast_ofNat] using
        local_bound B hs ht hp hl.le }
  seed := seed
  mat _ _ := rfl
  val := seed_val
  valid := seed_valid
  live := seed_valid
  budget := seed_budget

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] {G : Graph V}
  {l u : Finset V} {f g : I → V}

theorem mixed (B : Checks) (h : ∀ i ∈ l, EvenTo 8 (G.deg l i)) : G.Sharp l :=
  mixed_of_certificate (cert B) h

attribute [local instance] Cut.copyOrder in
theorem matching (B : Checks) (h : Cut.Bridge G u l f g) (hi : ∀ i ∈ u, G.deg (u ∪ l) i = 10)
    (ht : ∀ i ∈ l, EvenTo 8 (G.deg (u ∪ l) i)) : G.Sharp (u ∪ l) := by
  apply Cut.reduction h hi ht
  apply mixed B
  rintro ⟨a,i⟩ he
  rw [Cut.degree h.rev (Cut.in_two.mp he),union_comm l u]
  exact ht _ (Cut.in_two.mp he)

end
end SchrijverEulerianOrientations.Mix
