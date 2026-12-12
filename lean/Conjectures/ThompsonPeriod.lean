import Conjectures.ThompsonPartition
import Mathlib.Tactic.Linarith

/-! Arithmetic of the large-field cutoff. The last factor in the product
absorbs a larger block size, avoiding Chevalley--Warning for this part. -/
namespace ThompsonCyclicMatrix
open Finset

def period (q r : ℕ) := ∏ j ∈ range r, (q^(j+1) - 1)

def cutoff (q h : ℕ) := q^2 * (q^2+1 + h * period q (q^2+1) + h)

lemma period_pos {q : ℕ} (hq : 1 < q) (r : ℕ) : 0 < period q r :=
  prod_pos fun j _ => Nat.sub_pos_of_lt (one_lt_pow₀ hq (Nat.succ_ne_zero j))

lemma period_dvd {q e r : ℕ} (he : 0 < e) (hr : e ≤ r) :
    q^e - 1 ∣ period q r := by
  have h := dvd_prod_of_mem (fun j => q^(j+1)-1) (mem_range.mpr (show e-1 < r by omega))
  rwa [Nat.sub_add_cancel he] at h

private lemma period_coprime {q p : ℕ} (hp : p.Prime) (hd : p ∣ q) (hq : 0 < q) (r : ℕ) :
    Nat.Coprime p (period q r) := by
  induction r with
  | zero => simp [period]
  | succ r ih =>
    rw [period, prod_range_succ]
    apply ih.mul_right
    apply hp.coprime_iff_not_dvd.mpr
    intro he
    have hh := hd.trans (dvd_pow_self q (Nat.succ_ne_zero r))
    have ht : p ∣ 1 := by
      have hpos := pow_pos hq (r+1)
      rw [show (1:ℕ) = q^(r+1) - (q^(r+1)-1) by omega]
      exact Nat.dvd_sub hh he
    exact hp.not_dvd_one ht

private lemma room {q p : ℕ} (hq : 5 ≤ q) (hp : p ≤ q) :
    (q^2 + 1 + 1) * (q*p) ≤ q^(q^2+1)-1 := by
  have h1 : 5 ≤ q^2+1 := by nlinarith
  have h2 := Nat.pow_le_pow_right (show 0 < q by omega) h1
  have h3 : q^2 + 1 + 1 ≤ 2*q^2 := by nlinarith
  have h4 : 2*q^2 * (q*q) < q^5 := by
    calc
      _ = 2 * q^4 := by ring
      _ < q * q^4 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
      _ = q^5 := by ring
  exact Nat.le_sub_one_of_lt ((Nat.mul_le_mul h3 (Nat.mul_le_mul_left q hp)).trans_lt
    (h4.trans_le h2))

lemma choose_length {q p n : ℕ} (hq : 5 ≤ q) (hp : p.Prime) (hd : p ∣ q)
    (hq' : ∃ a : ℕ, q = p^a) (hn : q^2 * period q (q^2 + 1) ≤ n) :
    ∃ k, q^2+1 ≤ k ∧ k < period q (q^2 + 1) ∧ k < n ∧ q*p ∣ n-k ∧
      k ≡ 1 [MOD period q (q^2)] := by
  let L := period q (q^2)
  let h := q*p
  let D := q^2 + 1
  have hl : 0 < L := period_pos (by omega) _
  have hh : 0 < h := Nat.mul_pos (by omega) hp.pos
  have hc : Nat.Coprime h L := by
    obtain ⟨a,ha⟩ := hq'
    have h1 : Nat.Coprime p L := period_coprime hp hd (by omega) (q^2)
    unfold h
    rw [ha, ← pow_succ]
    exact h1.pow_left _
  let t := Nat.chineseRemainder hc n 1
  let k := t.val % (h*L) + D*(h*L)
  have he := Nat.mod_lt t.val (Nat.mul_pos hh hl)
  have hmod : k ≡ t.val [MOD h*L] := by
    unfold k Nat.ModEq
    rw [mul_comm D, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hk : k < period q D := by
    calc
      k < h*L + D*(h*L) := Nat.add_lt_add_right he _
      _ = (D+1)*h*L := by ring
      _ ≤ (q^D-1)*L := Nat.mul_le_mul_right L (room hq (Nat.le_of_dvd (by omega) hd))
      _ = period q D := by rw [show D = q^2+1 from rfl, period, prod_range_succ, mul_comm]; rfl
  have hkn : k < n := hk.trans_le ((Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)).trans hn)
  refine ⟨k, (Nat.le_mul_of_pos_right D (Nat.mul_pos hh hl)).trans
    (Nat.le_add_left _ _), hk, hkn, ?_, ?_⟩
  · exact (Nat.modEq_iff_dvd' hkn.le).mp ((hmod.of_dvd (dvd_mul_right h L)).trans t.property.1)
  · exact (hmod.of_dvd (dvd_mul_left L h)).trans t.property.2

end ThompsonCyclicMatrix
