import Conjectures.StanleyJackBlock
import Conjectures.StanleyJackHook

/-! The two-strip Cauchy relation, in fixed homogeneous degrees.
An operator acts on the function to its right by taking one step
from the current diagram. -/

namespace StanleyJackNearPieri.Exchange

open Finset
open scoped Classical
noncomputable section

variable {N : ℕ}

theorem mass_vac (n : ℕ) : vac α n = Power.mass α n := by
  induction n with
  | zero => simp [vac,Power.mass,Power.massAt,Power.z]
  | succ n ih =>
    have hn : (n:Q)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    unfold vac at *
    rw [prod_range_succ, ih, base, sub_neg_eq_add]
    apply mul_left_cancel₀ hn
    rw [Power.mass_succ]
    field_simp
    ring

def up (i : ℕ) (g : Rows N → Q) (p : Rows N) :=
  ∑ u : Finset (Fin N), if u.card=i then U p u * g (addBoxes p u) else 0

def dn (i : ℕ) (g : Rows N → Q) (p : Rows N) :=
  ∑ v : Finset (Fin N), if v.card=i then D p v * g (removeBoxes p v) else 0

private theorem sum_pair {ι : Type*} [Fintype ι] (i j : ℕ) (G : Finset ι → Finset ι → Q) :
    (∑ u : Finset _, ∑ v : Finset _, if u.card=i ∧ v.card=j then G u v else 0) =
      ∑ u : Finset ι, if u.card=i then ∑ v : Finset ι, if v.card=j then G u v else 0 else 0 := by
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u.card=i <;> simp [hu]

private def read (g : Rows N → Q) (x : Point N) :=
  g (Function.invFun (pos (N := N)) x)

private theorem read_pos (g : Rows N → Q) (p : Rows N) :
    read g (pos p) = g p := by
  have hi : Function.Injective (pos (N := N)) := by
    intro q r h
    exact funext fun i => (lin_inj (congrFun h i)).1
  unfold read
  rw [Function.leftInverse_invFun hi p]

private def ask (i j : ℕ) (g : Rows N → Q) : Probe N :=
  fun x n m => if n=i ∧ m=j then read g x else 0

private theorem peaks_sum (p : Rows N) (hp : Monotone p) (i j : ℕ) (g : Rows N → Q) :
    (∑ u, ∑ v, peakProbe (pos p) (ask i j g) u v) = up i (dn j g) p := by
  let G (u v : Finset (Fin N)) :=
    U p u * (D (addBoxes p u) v * g (removeBoxes (addBoxes p u) v))
  calc
    _ = ∑ u : Finset _, ∑ v : Finset _, if u.card=i ∧ v.card=j then G u v else 0 := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      unfold peakProbe ask G
      by_cases hu : U p u = 0
      · have he : rise α (pos p) u = 0 := hu
        simp [hu,he]
      rw [← pos_add]
      by_cases hv : D (addBoxes p u) v = 0
      · have he : fall α (pos (addBoxes p u)) v = 0 := hv
        simp [hv,he]
      rw [← pos_remove _ _ (up_legal _ _ hp hu) hv, read_pos]
      simp only [U,D,mul_ite,mul_zero,mul_assoc]
    _ = _ := by
      rw [sum_pair]
      simp only [G,up,dn,mul_sum,mul_ite,mul_zero]

private theorem valleys_sum (p : Rows N) (hp : Monotone p) (i j : ℕ) (g : Rows N → Q) :
    (∑ u, ∑ v, valleyProbe (pos p) (ask i j g) u v) = dn j (up i g) p := by
  let G (v u : Finset (Fin N)) :=
    D p v * (U (removeBoxes p v) u * g (addBoxes (removeBoxes p v) u))
  rw [sum_comm]
  calc
    _ = ∑ v : Finset _, ∑ u : Finset _, if v.card=j ∧ u.card=i then G v u else 0 := by
      refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
      unfold valleyProbe ask G
      by_cases hv : D p v = 0
      · have he : fall α (pos p) v = 0 := hv
        simp [hv,he]
      rw [← pos_remove _ _ hp hv, ← pos_add, read_pos]
      simp only [U,D,mul_ite,mul_zero,mul_assoc,and_comm]
    _ = _ := by
      rw [sum_pair]
      simp only [G,up,dn,mul_sum,mul_ite,mul_zero]

private theorem contract_ask (i j : ℕ) (g : Rows N → Q)
    (x : Point N) (n m : ℕ) :
    contracted i (ask i j g) x n m =
      ∑ k ∈ range (min i j+1), vac α k * ask (i-k) (j-k) g x n m := by
  unfold contracted
  symm
  calc
    _ = ∑ k ∈ range (min i j+1), vac α k * ask i j g x (n+k) (m+k) := by
      refine sum_congr rfl fun k hk => ?_
      have h := mem_range.mp hk
      simp only [ask, show n+k=i ↔ n=i-k by omega, show m+k=j ↔ m=j-k by omega]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro k hk he
      simp only [mem_range] at hk he
      simp [ask,show m+k ≠ j by omega]

theorem edge_exchange (p : Rows N) (hp : Monotone p) (i j : ℕ)
    (hn : boxes p+i+i ≤ N) (g : Rows N → Q) :
    up i (dn j g) p = ∑ k ∈ range (min i j+1),
      Power.mass α k * dn (j-k) (up (i-k) g) p := by
  have hb : Bounded i (ask i j g) := fun x n m h => by simp [ask,h.ne']
  rw [← peaks_sum p hp, operator_exchange p hp i hn _ hb]
  simp_rw [← valleys_sum p hp, ← mass_vac]
  unfold valleyProbe
  simp only [contract_ask, mul_sum]
  rw [sum_comm (s := range (min i j+1))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun v _ => by ring

end
end StanleyJackNearPieri.Exchange
