import Mathlib.Tactic.IntervalCases
import Conjectures.DefantDilatedTreeNarayana.Support
import Conjectures.DefantDilatedTreeNarayana.Slices
import Conjectures.DefantDilatedTreeNarayana.Seam

/-! # The matrix symbol and its composition rule -/
noncomputable section
namespace TreeNarayana
open Finset

def sym (F : Kernel) (M h u : ℕ) : Bi := if u ≤ M then F h (M-u) else 0
def Good (F : Kernel) (d : ℕ) := ∀ M, PropDL (sym F M) (d+M)

variable {F G : Kernel} {d r : ℕ}

theorem Good.nn (hf : Good F d) (h j) : NN (F h j) := by
  intro a b
  have hh := (hf j).1.nn ![a,b,h,0]
  change 0 ≤ cf (sym F j h 0) a b at hh
  simpa [sym] using hh

theorem Good.deg (hf : Good F d) {h j a b} (hc : 0 < cf (F h j) a b) :
    a + b + h = d + j := by
  have h1 := (hf j).2 ![a,b,h,0] (by
    change cf (sym F j h 0) a b ≠ 0
    simpa [sym] using hc.ne')
  rw [mass4] at h1
  exact h1

theorem Good.high (hf : Good F d) {h j} (hh : d+j < h) : F h j = 0 := by
  ext a b
  simp only [Polynomial.coeff_zero]
  exact le_antisymm (le_of_not_gt fun hc => by
    have := hf.deg (a := a) (b := b) (h := h) (j := j) hc; omega) (hf.nn h j a b)

theorem good_comp {H : Kernel} (hf : Good F d) (hg : Good G r)
    (ev : ∀ h j L, r+j ≤ L → (∑ i ∈ range (L+1), F h i * G i j) = H h j) :
    Good H (d+r) := by
  intro M
  let L := r + M
  have E : sym H M = fun h u => link (sym F L) (sym G M) L h u := by
    funext h u
    by_cases hu : u ≤ M
    · have hL : r+(M-u) ≤ L := by unfold L; omega
      rw [sym, ite_eq_left hu, ← ev h _ L hL, link]
      refine sum_congr rfl fun i hi => ?_
      have he : L-(L-i) = i := by simp at hi; omega
      simp [sym,hu,he]
    simp [sym,hu,link]
  obtain ⟨hl,hp⟩ := link_pair (hf L) (hg M)
  rw [E]
  exact ⟨slice_mid hl L, by convert mid_pure hp L using 1; omega⟩

def simplex (k : ℕ) (p : V → ℕ) : ℝ := if mass p = k then 1 else 0

theorem simplex_dl (k : ℕ) : DL (simplex k) where
  nn p := by unfold simplex; split <;> norm_num
  ex := by
    intro p q hp hq i hi
    have eq (s) (h : 0 < simplex k s) : mass s = k := by
      by_contra hn; simp [simplex,hn] at h
    have a := eq p hp
    have b := eq q hq
    have hx : ∃ j, p j < q j := by
      by_contra! h
      have hh : mass q < mass p := sum_lt_sum (fun j _ => h j) ⟨i,mem_univ i,hi⟩
      omega
    obtain ⟨j,hj⟩ := hx
    obtain ⟨s,rfl⟩ := peel (p := p) (i := i) (by omega)
    rw [mass_inc] at a
    exact ⟨j,s+e j,hj,add_right_comm _ _ _,by simp [simplex,a]⟩
  sig p := by
    by_cases h : mass p + 1 + 1 = k
    · have E : Hess (simplex k) p = fun _ _ => (1:ℝ) * 1 := by
        funext i j; simp [simplex,Hess,h]
      rw [E]
      exact ⟨fun _ => 1, fun v hv => by rw [bil_rank,hv]; simp⟩
    convert sig_zero (I := V) using 1
    funext i j; simp [Hess,simplex,h]

theorem walk_pure (n M) : Pure (ar (sym (walk n) M)) (n+M) := by
  intro p hp
  unfold ar sym at hp
  split at hp
  · have := (walk_pos ..).mp (lt_of_le_of_ne (walk_nn ..) (Ne.symm hp))
    rw [mass4]; omega
  simp at hp

theorem walk_unit (n : ℕ) (hn : n ≤ 1) (h j a b) :
    cf (walk n h j) a b = if a+b+h = n+j ∧ a ≤ n ∧ b ≤ n then 1 else 0 := by
  by_cases hs : a+b+h = n+j ∧ a ≤ n ∧ b ≤ n
  · rw [ite_eq_left hs]
    have ha : a ≤ 1 := by omega
    have hb : b ≤ 1 := by omega
    interval_cases n <;> interval_cases a <;> interval_cases b <;>
      simp only [cf_walk_succ,walk0] <;> split_ifs <;> norm_num <;> first | omega | tauto
  rw [ite_eq_right hs]
  exact le_antisymm (le_of_not_gt fun hp => hs ((walk_pos ..).mp hp)) (walk_nn ..)

theorem walk_good (n : ℕ) : Good (walk n) n := by
  have h (t) (ht : t ≤ 1) : Good (walk t) t := by
    intro M
    refine ⟨?_,walk_pure _ _⟩
    have E : ar (sym (walk t) M) =
        trunc (trunc (trunc (simplex (t+M)) 0 t) 1 t) 3 M := by
      funext p
      simp only [ar,sym,trunc,simplex,mass4]
      split
      · rw [walk_unit t ht]
        split_ifs <;> first | rfl | omega
      exact cf_zero _ _
    rw [E]
    exact (((simplex_dl _).trunc_dl _ _).trunc_dl _ _).trunc_dl _ _
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih => exact good_comp ih (h 1 le_rfl) (walk_mul n 1)

end TreeNarayana
