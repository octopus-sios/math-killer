import Conjectures.Schrijver.Deletion
import Conjectures.Schrijver.Components
import Conjectures.Schrijver.Rows

namespace SchrijverEulerianOrientations
open Finset
noncomputable section

namespace Four
set_option maxRecDepth 8192

def four : Grid Color where
  D := -1
  den := 2
  hd := by decide
  scale := 1
  a i := match i.val with
    | 0 => (2,0) | 1 => (1,1) | 2 => (0,2) | _ => (-1,1)
  mat i j := if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -1 else M i j
  start r i := (initial r).get i
  edge := by decide +kernel

theorem mem {r} (hr : EvenTo 6 r) : initial r ∈ family r := by
  have h := initial_mem_family ⟨r/2, by omega⟩
  simpa only [show 2*(r/2) = r by omega] using h

theorem zero {k z} (hk : k ≤ 6) (hz : z ∈ family k) (h : P k z = 0) (x : Color) :
    z.get x = 0 := by
  have ht : ∀ i : Fin 7, ∀ v ∈ family i.val, K i.val v = 0 → ∀ y, v.get y = 0 := by
    decide +kernel
  have he := P_pow k z
  rw [h, zero_pow (by decide : 420 ≠ 0)] at he
  exact ht ⟨k,by omega⟩ z hz (by exact_mod_cast he.symm) x

def sys : System Color Weight where
  mat i j := M i j
  sym := by
    have h : ∀ i j, M i j = M j i := by decide +kernel
    intro x y; rw [h]
  val z x := z.get x
  nonneg _ _ := Nat.cast_nonneg _
  fixAt := pin
  update := by
    intro z x y
    have he : (pin z x).get y = z.get y * M x y := by
      fin_cases x <;> fin_cases y <;> simp [M, pin, Weight.get, initial, mul_comm]
    rw [he, Nat.cast_mul]
  valid k z := k ≤ 6 ∧ z ∈ family k
  down := by
    rintro k z ⟨hk,hz⟩ hp x
    cases k with
    | zero => omega
    | succ k => exact ⟨by omega,pin_mem_family ⟨k,by omega⟩ z hz x⟩
  price := P
  nn := P_nonneg
  vanishes := by
    rintro k z ⟨hk,hz⟩ he x
    simp [zero hk hz he x]
  base h := zero_list_sum h.2
  pair := by
    rintro a b z t ⟨ha,hz⟩ ⟨hb,ht⟩ hp hl
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b => exact local_inequality ⟨a,by omega⟩ ⟨b,by omega⟩ (show b ≤ a by omega) z hz t ht

theorem at_initial {r} (hr : EvenTo 6 r) : P r (initial r) = 4 * c r := by
  have he : ∀ i : Fin 7, EvenTo 6 i.val →
      K i.val (initial i.val) = 4^420 * tour i.val ^ (420 / (i.val+1)) ∧
      (i.val+1) * (420 / (i.val+1)) = 420 := by decide +kernel
  obtain ⟨h1,h2⟩ := he ⟨r,by omega⟩ hr
  have hc : c r ^ 420 = (tour r : ℝ) ^ (420 / (r+1)) := by
    rw [← c_pow, ← pow_mul, show (r+1) * (420 / (r+1)) = 420 from h2]
  apply (pow_left_inj₀ (P_nonneg _ _) (mul_nonneg (by norm_num)
    (c_pos (show EvenTo 10 r by unfold EvenTo at *; omega)).le) (by decide : (420:ℕ) ≠ 0)).mp
  rw [P_pow, mul_pow, hc]
  exact_mod_cast h1

abbrev Strict (a b : ℕ) (v : Weight) :=
  RowOn 100 a (initial a) b v ∧ (∑ x : Color, share 100 a (initial a) b v x) < 100

set_option maxHeartbeats 0 in
theorem strictRows : ∀ i : Fin 7, EvenTo 6 i.val → 0 < i.val →
    (∀ j : Fin 7, EvenTo 6 j.val → 0 < j.val → j.val < i.val →
      Strict i.val j.val (initial j.val)) ∧
    ∀ x, Strict i.val (i.val-1) (pin (initial i.val) x) := by
  decide +kernel

theorem strict {a b : ℕ} {v : Weight} (h : Strict a b v)
    (ha : 0 < P a (initial a)) (hb : 0 < P b v) :
    ∑ x : Color, ((initial a).get x:ℝ) * P (b-1) (pin v x)^a <
      P a (initial a) * P b v^a := by
  have he : (∑ x : Color, (share 100 a (initial a) b v x : ℝ)) < ((100:ℕ):ℝ) := by
    exact_mod_cast h.2
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (grid_bound h.1)
    (mul_lt_mul_of_pos_right he (mul_pos ha (pow_pos hb _)))) (by norm_num)

variable {V : Type*} [Fintype V] [LinearOrder V] {G : Graph V} {s : Finset V}

theorem formula (h : ∀ i ∈ s, EvenTo 6 (G.deg s i)) :
    four.S G s = G.count s * (4:ℝ)^s.card := by
  have ht : ∀ j k : Fin 7, EvenTo 6 (j.val + k.val) →
      four.Check j.val k.val (if j.val=k.val then Fintype.card Color * four.scale^j.val else 0) := by
    decide +kernel
  have hz : Complex.I^2 = four.D := by simp [four]
  have he := Grid.exact_count G s hz (by
    intro i hi j k ha
    have hh := h i hi
    rw [← ha] at hh
    exact ht ⟨j,by omega⟩ ⟨k,by omega⟩ hh)
  simpa [Color,four] using he

def start (G : Graph V) (s : Finset V) (i : V) := initial (G.deg s i)

theorem majorize (h : ∀ i ∈ s, EvenTo 6 (G.deg s i)) :
    G.count s * (4:ℝ)^s.card ≤ sys.Z G s (start G s) := by
  rw [← formula h, Grid.S, System.Z, Graph.spin, Graph.spin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro σ _
  unfold Graph.term
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have he : ∀ i j, (four.mat i j).natAbs = M i j := by decide +kernel
  apply le_trans (le_abs_self _)
  rw [abs_prod]
  apply le_of_eq
  apply prod_congr rfl
  intro e _
  change |((four.mat _ _ : ℤ):ℝ)| = (M _ _:ℝ)
  rw [← he, ← Int.cast_abs]; norm_cast; simp

end Four
end
end SchrijverEulerianOrientations
