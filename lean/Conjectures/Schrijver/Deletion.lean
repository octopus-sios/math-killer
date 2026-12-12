import Conjectures.Schrijver.Spin
import Mathlib.Analysis.MeanInequalities

/-! A maximum-degree deletion principle with equality information. -/
namespace SchrijverEulerianOrientations
open Finset
noncomputable section

variable {V C U : Type*} [Fintype C]

/-- Equal-exponent Hölder, with a necessary condition for saturation. -/
theorem star (s : Finset V) (hs : 0 < s.card) (u : C → ℝ)
    (f : C → V → ℝ) (p : ℝ) (q : V → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hf : ∀ x, ∀ i ∈ s, 0 ≤ f x i)
    (hq : ∀ i ∈ s, 0 < q i)
    (hl : ∀ i ∈ s, ∑ x, u x * f x i ^ s.card ≤ p * q i ^ s.card) :
    (∑ x, u x * ∏ i ∈ s, f x i) ≤ p * ∏ i ∈ s, q i ∧
    ((∑ x, u x * ∏ i ∈ s, f x i) = p * ∏ i ∈ s, q i →
      ∀ i ∈ s, ∑ x, u x * f x i ^ s.card = p * q i ^ s.card) := by
  let g (x : C) (i : V) := f x i / q i
  have hg (x) (i) (hi : i ∈ s) : 0 ≤ g x i := div_nonneg (hf x i hi) (hq i hi).le
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have hmean (x : C) : (∏ i ∈ s, g x i) * s.card ≤ ∑ i ∈ s, g x i ^ s.card := by
    have h := Real.geom_mean_le_arith_mean s (fun _ => 1) (fun i => g x i ^ s.card)
      (by intros; norm_num) (by simpa using hs) (fun i hi => pow_nonneg (hg x i hi) _)
    simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul, prod_pow] at h
    rw [Real.pow_rpow_inv_natCast (prod_nonneg fun i hi => hg x i hi) hs.ne'] at h
    exact (le_div_iff₀ hs').mp h
  have hsum (i) (hi : i ∈ s) : (∑ x, u x * g x i ^ s.card) ≤ p := by
    simp only [g, div_pow, ← mul_div_assoc]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (pow_pos (hq i hi) _)).mpr (hl i hi)
  have he : (∑ x, u x * ∏ i ∈ s, f x i) / (∏ i ∈ s, q i) * s.card ≤
      ∑ i ∈ s, ∑ x, u x * g x i ^ s.card := by
    rw [sum_comm]
    simp only [div_eq_mul_inv, sum_mul]
    apply sum_le_sum
    intro x _
    rw [← mul_sum, mul_assoc (u x), mul_assoc (u x), ← div_eq_mul_inv, ← prod_div_distrib]
    exact mul_le_mul_of_nonneg_left (hmean x) (hu x)
  have hle := sum_le_sum hsum
  rw [sum_const, nsmul_eq_mul, mul_comm] at hle
  have hp := prod_pos hq
  constructor
  · exact (div_le_iff₀ hp).mp (le_of_mul_le_mul_right (he.trans hle) hs')
  intro h i hi
  rw [h, mul_div_cancel_right₀ _ hp.ne'] at he
  have ha := (sum_eq_sum_iff_of_le hsum).mp (by
    rw [sum_const, nsmul_eq_mul, mul_comm]; exact le_antisymm hle he) i hi
  simp only [g, div_pow] at ha
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul] at ha
  rw [← div_eq_mul_inv] at ha
  exact (div_eq_iff (pow_ne_zero _ (hq i hi).ne')).mp ha

structure System (C U : Type*) [Fintype C] where
  mat : C → C → ℝ
  sym : ∀ x y, mat x y = mat y x
  val : U → C → ℝ
  nonneg : ∀ z x, 0 ≤ val z x
  fixAt : U → C → U
  update : ∀ z x y, val (fixAt z x) y = val z y * mat x y
  valid : ℕ → U → Prop
  down : ∀ {k z}, valid k z → 0 < k → ∀ x, valid (k-1) (fixAt z x)
  price : ℕ → U → ℝ
  nn : ∀ k z, 0 ≤ price k z
  vanishes : ∀ {k z}, valid k z → price k z = 0 → ∀ x, val z x = 0
  base : ∀ {z}, valid 0 z → ∑ x, val z x = price 0 z
  pair : ∀ {a b z t}, valid a z → valid b t → 0 < b → b ≤ a →
    ∑ x, val z x * price (b-1) (fixAt t x) ^ a ≤ price a z * price b t ^ a

namespace System
variable [LinearOrder V] [Fintype V] [Nonempty C] (S : System C U) (G : Graph V)

def Z (s : Finset V) (u : V → U) := G.spin s (fun _ _ => S.mat) (fun i => S.val (u i))
def cost (s : Finset V) (u : V → U) (v : V) := S.price (G.deg s v) (u v)
def budget (s : Finset V) (u : V → U) := ∏ v ∈ s, S.cost G s u v
def next (u : V → U) (w : V) (x : C) (i : V) :=
  if G.adj w i then S.fixAt (u i) x else u i
def Valid (s : Finset V) (u : V → U) := ∀ i ∈ s, S.valid (G.deg s i) (u i)

variable {S G} {s : Finset V} {u : V → U} {w : V}

theorem recur (hw : w ∈ s) (S : System C U) (G : Graph V) (u : V → U) :
    S.Z G s u = ∑ x, S.val (u w) x * S.Z G (s.erase w) (S.next G u w x) := by
  unfold Z
  rw [Graph.spin_step hw (fun i j => S.sym)]
  apply sum_congr rfl
  intro x _
  congr 1
  apply Graph.spin_congr
  intro i hi y
  by_cases h : G.adj w i <;> simp [h, Graph.updateField, next, S.update]

omit [LinearOrder V] [Fintype V] [Nonempty C] in
theorem adj_pos (hw : w ∈ s) {i : V} (hi : G.adj w i) : 0 < G.deg s i :=
  card_pos.mpr ⟨w,G.mem_N.mpr ⟨hw,G.sym hi⟩⟩

omit [Fintype V] [Nonempty C] in
theorem Valid.next (h : S.Valid G s u) (hw : w ∈ s) (x : C) :
    S.Valid G (s.erase w) (S.next G u w x) := by
  intro i hi
  specialize h i (mem_of_mem_erase hi)
  rw [Graph.deg_erase _ hw, System.next]
  split
  · next ha => exact S.down h (adj_pos hw ha) _
  exact h

omit [Fintype V] [Nonempty C] in
theorem step (hu : S.Valid G s u) (hw : w ∈ s)
    (hmax : ∀ i ∈ s, G.deg s i ≤ G.deg s w)
    (hpos : ∀ i ∈ s, 0 < S.cost G s u i) :
    (∑ x, S.val (u w) x * S.budget G (s.erase w) (S.next G u w x)) ≤ S.budget G s u ∧
    ((∑ x, S.val (u w) x * S.budget G (s.erase w) (S.next G u w x)) = S.budget G s u →
      ∀ i ∈ G.N s w, ∑ x, S.val (u w) x *
        S.price (G.deg s i - 1) (S.fixAt (u i) x) ^ G.deg s w =
          S.cost G s u w * S.cost G s u i ^ G.deg s w) := by
  let t := (s.erase w).filter fun i => ¬G.adj w i
  let k := S.cost G s u
  let f (x : C) (i : V) := S.price (G.deg s i - 1) (S.fixAt (u i) x)
  have he (r : V → ℝ) : (∏ i ∈ s.erase w, r i) =
      (∏ i ∈ G.N s w, r i) * ∏ i ∈ t, r i := by
    rw [← G.N_erase, Graph.N]
    exact (prod_filter_mul_prod_filter_not _ _ _).symm
  have ht : 0 < ∏ i ∈ t, k i :=
    prod_pos fun i hi => hpos i (mem_of_mem_erase (mem_filter.mp hi).1)
  have hx (x) : S.budget G (s.erase w) (S.next G u w x) =
      (∏ i ∈ G.N s w, f x i) * ∏ i ∈ t, k i := by
    rw [budget, he]
    congr 1
    · apply prod_congr rfl
      intro i hi
      simp only [cost, G.deg_erase hw, next, (G.mem_N.mp hi).2, ite_true, f]
    · apply prod_congr rfl
      intro i hi
      simp [cost, G.deg_erase hw, next, (mem_filter.mp hi).2, k]
  have hb : S.budget G s u = k w * (∏ i ∈ G.N s w, k i) * ∏ i ∈ t, k i := by
    rw [budget, ← mul_prod_erase _ _ hw, he, ← mul_assoc]
  simp only [hx, hb, ← mul_assoc, ← sum_mul, mul_le_mul_iff_left₀ ht, mul_left_inj' ht.ne']
  by_cases hn : 0 < (G.N s w).card
  · exact star (G.N s w) hn (S.val (u w)) f (k w) k (S.nonneg _) (fun _ _ _ => S.nn _ _)
      (fun i hi => hpos i (G.mem_N.mp hi).1)
      (fun i hi => S.pair (hu w hw) (hu i (G.mem_N.mp hi).1)
        (adj_pos hw (G.mem_N.mp hi).2) (hmax i (G.mem_N.mp hi).1))
  · have hz : G.deg s w = 0 := Nat.eq_zero_of_not_pos hn
    have ha := hu w hw
    rw [hz] at ha
    simp [card_eq_zero.mp hz, k, cost, hz, S.base ha]

theorem bound (hu : S.Valid G s u) : S.Z G s u ≤ S.budget G s u := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; simp [Z, budget]
    by_cases hp : ∀ i ∈ s, 0 < S.cost G s u i
    · obtain ⟨w, hw, hm⟩ := s.exists_max_image (G.deg s) h
      rw [recur hw]
      exact le_trans (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (ih _ (erase_ssubset hw) (hu.next hw x)) (S.nonneg _ _))) (step hu hw hm hp).1
    · push Not at hp
      obtain ⟨w,hw,h0⟩ := hp
      have hz := le_antisymm h0 (S.nn _ _)
      rw [recur hw, budget, prod_eq_zero hw hz]
      simp [S.vanishes (hu w hw) hz]

end System
end
end SchrijverEulerianOrientations
