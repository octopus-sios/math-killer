import Conjectures.NbKDiscard

/-! Local accounting for splitting a two-terminal flow at an articulation.
Each pole is charged also for a fictitious external unit stub. A degree-one
pole instead carries two units of credit less the vertex toll. A higher-degree pole which cannot
belong to a clean K4 saves a fixed discount. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}


namespace Block

def toll : ℝ := 1/1000000
def rate (d : ℕ) : ℝ := 11/2 - 11/(d : ℝ)

def pole (d e : ℕ) (q : ℝ) :=
  if d = 1 then 2-toll else rate (d+1)*(q+1) +
    if d = 2 then 1/12 else if e = 1 then 0 else -(1/10)

theorem mono {d e : ℕ} (h : 0 < d) (le : d ≤ e) : rate d ≤ rate e := by
  unfold rate
  have hp : (0:ℝ) < d := by exact_mod_cast h
  have hd : (d : ℝ) ≤ e := by exact_mod_cast le
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) hp hd) _

theorem rate_nn {d : ℕ} (hd : 2 ≤ d) : 0 ≤ rate d :=
  le_trans (by norm_num [rate] : 0 ≤ rate 2) (mono (by decide) hd)

private theorem rise {d e : ℕ} (hd : 0 < d) (hle : d ≤ e) :
    rate (e+1) - rate e ≤ rate (d+1) - rate d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hle' : (d:ℝ) ≤ e := by exact_mod_cast hle
  have he := hd'.trans_le hle'
  unfold rate
  push_cast
  field_simp
  nlinarith

private theorem saving {d e : ℕ} (hd : 0 < d) (he : 1 ≤ e) :
    rate (d+1) + rate (e+1) - rate (d+e) ≤
    rate ((d+1)+1) + rate (e+1) - rate ((d+1)+e) := by
  have hl := rise (d := d+1) (e := d+e) (by omega) (by omega)
  rw [show d+1+e = d+e+1 by omega]
  linarith

private theorem save_le {d e D E : ℕ} (hd : 0 < d) (he : 0 < e) (l : d ≤ D) (r : e ≤ E) :
    rate (d+1) + rate (e+1) - rate (d+e) ≤ rate (D+1) + rate (E+1) - rate (D+E) := by
  have hu {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (le : a ≤ k) :
      rate (a+1) + rate (b+1) - rate (a+b) ≤ rate (k+1) + rate (b+1) - rate (k+b) := by
    induction k,le using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih => exact ih.trans (saving (by omega) hb)
  have h1 := hu hd he l
  have h2 := hu he (show 0 < D by omega) r
  rw [add_comm e D, add_comm E D] at h2
  linarith

private theorem save23 {d e : ℕ} (hd : 2 ≤ d) (he : 3 ≤ e) :
    77/30 ≤ 2*(rate (d+1) + rate (e+1) - rate (d+e)) := by
  have h := save_le (by decide : 0 < 2) (by decide : 0 < 3) hd he
  have heq : rate (2+1) + rate (3+1) - rate (2+3) = 77/60 := by norm_num [rate]
  linarith

private theorem glue_one {e : ℕ} (he : 1 ≤ e) {p q : ℝ} (hp : p ≤ 1) (hq : q ≤ 1) :
    rate (1+e)*(p+q) + (2-toll) ≤ pole 1 e p + pole e 1 q := by
  by_cases h : e = 1
  · subst e; norm_num [pole,rate,toll]
  rw [add_comm 1 e]
  have hl := mul_le_mul_of_nonneg_left hp (rate_nn (d := e+1) (by omega))
  simp only [pole,h,if_true,if_false]
  split <;> linarith

theorem glue {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {p q : ℝ} (hp : p ≤ 1) (hq : q ≤ 1) :
    rate (d+e)*(p+q) + (2-toll) ≤ pole d e p + pole e d q := by
  by_cases h1 : d = 1
  · subst d; exact glue_one he hp hq
  by_cases h2 : e = 1
  · subst e; rw [add_comm d 1,add_comm p q,add_comm (pole _ _ _)]
    exact glue_one hd hq hp
  have u := mul_nonneg (sub_nonneg.mpr (mono (by omega : 0 < d+1)
    (show d+1 ≤ d+e by omega))) (sub_nonneg.mpr hp)
  have v := mul_nonneg (sub_nonneg.mpr (mono (by omega : 0 < e+1)
    (show e+1 ≤ d+e by omega))) (sub_nonneg.mpr hq)
  by_cases small : d = 2 ∧ e = 2
  · obtain ⟨rfl,rfl⟩ := small
    norm_num [pole,rate,toll] at *
    <;> linarith
  have hs : 77/30 ≤ 2*(rate (d+1) + rate (e+1) - rate (d+e)) := by
    by_cases h : 3 ≤ e
    · exact save23 (by omega) h
    · rw [add_comm d e, add_comm (rate (d+1))]
      exact save23 (by omega) (by omega)
  simp only [pole,h1,h2,if_false]
  unfold toll
  split_ifs <;> linarith only [u,v,hs]

theorem root {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p) :
    11 * max 0 ((1:ℝ)/2 - 1/(d:ℝ)) * p ≤ pole d 0 p := by
  by_cases h : d = 1
  · subst d; norm_num [pole,toll]
  have hh : 2 ≤ d := by omega
  have he : 11 * max 0 ((1:ℝ)/2 - 1/(d:ℝ)) = rate d := by
    rw [max_eq_right (sub_nonneg.mpr (one_div_le_one_div_of_le
      (by norm_num) (by exact_mod_cast hh)))]
    unfold rate; ring
  have hu := mono hd (Nat.le_succ d)
  have hl : 11/6 ≤ rate (d+1) :=
    le_trans (by norm_num [rate] : 11/6 ≤ rate 3) (mono (by decide) (by omega))
  rw [he]
  simp only [pole,h,if_false,show (0:ℕ) ≠ 1 by decide]
  split <;> linarith only [hl,mul_le_mul_of_nonneg_right hu hp]

end Block
end Net
end NbK
