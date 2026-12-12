import Conjectures.Alspach.Far

/-! Derivation of numerical tolerances for greedy exposure. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {X J : Type*} {A B : Finset X} {H S : Finset (Finset X)}

namespace Far
variable {d l R : ℝ} {M : ℕ}

lemma stop_time (q : Far d l) :
    ∃ M : ℕ, errAt d l 11 ≤ 8*d-M ∧ 8*d-M ≤ 2 * errAt d l 11 := by
  have sm := q.sep (by decide : 0 < 11)
  rw [show errAt d l 0 = d by simp [errAt]] at sm
  have hi := q.big (by decide : 11 < 300)
  have pd := q.dp
  let m := 8*d-errAt d l 11
  have lo : 0 ≤ m := by unfold m; linarith
  exact ⟨⌊m⌋₊,by linarith [Nat.floor_le lo],by linarith [Nat.lt_floor_add_one m]⟩

set_option maxHeartbeats 1500000 in
lemma params (q : Far d l) (dR : d ≤ R) (Rd : R ≤ 2*d)
    (lo : errAt d l 11 ≤ 8*d-M) (up : 8*d-M ≤ 2 * errAt d l 11) :
    Params (8*d) R (errAt d l 42) (1/l^44) ((1/l^44)/4096)
      (1/l^14) (100*d) (errAt d l 2) ((1/l^2)/4096) M := by
  have pl := q.pos
  have pd := q.dp
  have pd' : 0 < d := by linarith
  have pm := q.ep 11
  have le : (M : ℝ) < 8*d := by linarith
  have l44 : 1 ≤ l^44 := one_le_pow₀ q.one
  have l14 : 1 ≤ l^14 := one_le_pow₀ q.one
  have l2 : 1 ≤ l^2 := one_le_pow₀ q.one
  have ref : d * (1/l^44) = errAt d l 44 := by simp [errAt,div_eq_mul_inv]
  have pad : errAt d l 42 + 32 + M*(1/l^44) ≤ 2 * errAt d l 42 := by
    have := mul_le_mul_of_nonneg_right le.le (show 0 ≤ 1/l^44 by positivity)
    linarith [q.big (by decide : 42 < 300),q.sep (by decide : 42 < 44)]
  have ll : errAt d l 22 / 64 ≤ curve (8*d) M R 2 := by
    calc
      _ = d*(errAt d l 11/(8*d))^2 := by unfold errAt; field_simp; norm_num
      _ ≤ _ := by
        have : 0 ≤ R := by linarith
        unfold curve; gcongr
  have er : errAt d l 0 = d := by simp [errAt]
  refine ⟨by linarith, by linarith, by linarith, (q.ep _).le,
    (div_le_one (by positivity)).mpr l44,by positivity,by linarith,?_,
    by positivity,(div_le_one (by positivity)).mpr l14,by positivity,by positivity,?_,
    (q.ep _).le,le,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [q.big (by decide : 44 < 300)]
  · linarith [(div_le_one (by positivity : 0 < l^2)).mpr l2]
  · linarith [q.sep (by decide : 11 < 42)]
  · linarith [q.sep (by decide : 0 < 42)]
  · have := mul_le_mul_of_nonneg_left ll (show 0 ≤ 1/l^14 by positivity)
    have eq := q.scaled 22 14
    rw [show 22+14=36 from rfl] at eq
    linarith [q.sep (by decide : 36 < 42), q.ep 42]
  · have huge : 10000 ≤ errAt d l 77 := by linarith [q.big (by decide : 77 < 300)]
    calc
      _ ≤ d * errAt d l 77 / 256 := by nlinarith
      _ = (1/l^44/4)*(errAt d l 11 * (errAt d l 22 / 64)) := by
        unfold errAt; field_simp <;> ring
      _ ≤ _ := by have := q.ep 22; gcongr

lemma errors (q : Far d l) (lo : errAt d l 11 ≤ 8*d-M)
    (up : 8*d-M ≤ 2 * errAt d l 11) :
    8*d-M + M*(1/l^14) + errAt d l 42 + M*(2048*((1/l^44)/4096)) ≤ errAt d l 10 ∧
    8*d-M + errAt d l 2 + M*(2048*((1/l^2)/4096)) ≤ 10*errAt d l 2 := by
  have pl := q.pos
  have le : (M:ℝ) ≤ 8*d := by linarith [q.ep 11]
  have aux (i : ℕ) : M*(1/l^i) ≤ 8*errAt d l i := by
    rw [errAt,div_eq_mul_one_div d,← mul_assoc]
    exact mul_le_mul_of_nonneg_right le (by positivity)
  constructor
  · linarith [aux 14,aux 44,q.sep (by decide : 10 < 11),
      q.sep (by decide : 10 < 42),q.sep (by decide : 10 < 14),q.sep (by decide : 10 < 44),
      q.ep 10]
  · linarith [aux 2,q.sep (by decide : 2 < 11),q.ep 2]

end Far
end Alspach
