import Conjectures.DysonSix.Coverage
import Conjectures.DysonSix.Packed
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Fin

/-!
## Two encoding lemmas

The selector extracts the fifteen edges of one flag in a single
multiply. The second lemma decodes a bounded signed palindrome; only
the actual expanded digits are checked.
-/

namespace DysonSix

open Finset
set_option exponentiation.threshold 500

abbrev Edges := Fin 28
abbrev Bits := Fin 15

def spread (b : Edges → ℕ) := ∑ i, b i * 2^(15*i.val)
def gather (p : Bits → Edges) : ℕ := ∑ j, 2^(420 - 15*(p j).val + j.val)
def flag (b : Edges → ℕ) (p : Bits → Edges) := ∑ j, b (p j) * 2^j.val

private def remTerm (b : Edges → ℕ) (p : Bits → Edges) (j : Bits) (i : Edges) : ℕ :=
  if i < p j then b i * 2^(15*(i.val+28-(p j).val)+j.val) else 0

private theorem rem_bound {b : Edges → ℕ} (p : Bits → Edges) (h : ∀ i, b i ≤ 1) (j : Bits) :
    ∑ i, remTerm b p j i ≤ ∑ i : Edges, 2^(15*i.val+j.val) := by
  let f (i : Edges) : Edges := ⟨(i.val+28-(p j).val)%28, Nat.mod_lt _ (by decide)⟩
  have bij : Function.Bijective f := Finite.injective_iff_bijective.mp (by
    intro i k he
    have := congrArg Fin.val he
    change (i.val+28-(p j).val)%28 = (k.val+28-(p j).val)%28 at this
    ext
    omega)
  conv_rhs => rw [← Equiv.sum_comp (Equiv.ofBijective f bij)]
  apply sum_le_sum
  intro i _
  unfold remTerm
  split_ifs with hi
  · have hlt : i.val < (p j).val := hi
    have hf : (f i).val = i.val+28-(p j).val := Nat.mod_eq_of_lt (by omega)
    simp only [Equiv.ofBijective_apply,hf]
    simpa using Nat.mul_le_mul_right (2^(15*(i.val+28-(p j).val)+j.val)) (h i)
  · exact Nat.zero_le _

private theorem sel_one (b : Edges → ℕ) (p : Bits → Edges) (j : Bits) :
    spread b * 2^(420-15*(p j).val+j.val) % 2^435 =
      ((∑ i, remTerm b p j i) + b (p j)*2^j.val*2^420) % 2^435 := by
  let f (i : Edges) := b i * 2^(15*(i.val+28-(p j).val)+j.val)
  have e : ∑ i, f i = (∑ i, remTerm b p j i) + b (p j)*2^j.val*2^420 +
      ∑ i, if p j < i then f i else 0 := by
    have t : b (p j)*2^j.val*2^420 = ∑ i, if i = p j then f i else 0 := by
      rw [mul_assoc, ← pow_add]
      simp [f,Nat.add_comm]
    rw [t,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy i (p j) with h|h|h
    · simp [remTerm,f,h,ne_of_lt h,not_lt_of_ge h.le]
    · simp [remTerm,h]
    · simp [remTerm,h,ne_of_gt h,not_lt_of_ge h.le]
  have z : 2^435 ∣ ∑ i, if p j < i then f i else 0 := by
    apply dvd_sum
    intro i _
    split_ifs with h
    · have h' : (p j).val < i.val := h
      unfold f
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  have s : spread b * 2^(420-15*(p j).val+j.val) = ∑ i, f i := by
    unfold spread f
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc, ← pow_add,show 15*i.val+(420-15*(p j).val+j.val) =
      15*(i.val+28-(p j).val)+j.val by omega]
  rw [s,e,Nat.add_mod,Nat.mod_eq_zero_of_dvd z,add_zero,Nat.mod_mod]

set_option maxHeartbeats 600000 in
private theorem total_rem {b : Edges → ℕ} (p : Bits → Edges) (h : ∀ i, b i ≤ 1) :
    (∑ j, ∑ i, remTerm b p j i) < 2^420 := by
  apply lt_of_le_of_lt (sum_le_sum (fun j _ => rem_bound p h j))
  decide +kernel

/-- A single multiply in base 32768 extracts all fifteen selected bits.
Selector bits have different residues mod 15, eliminating carries. -/
theorem select_bits {b : Edges → ℕ} (p : Bits → Edges) (h : ∀ i, b i ≤ 1) :
    (spread b * gather p / 2^420) % 2^15 = flag b p := by
  have e : (spread b * gather p) % 2^435 =
      ((∑ j, ∑ i, remTerm b p j i) + flag b p*2^420) % 2^435 := by
    unfold gather flag
    rw [mul_sum,sum_mul,← sum_add_distrib]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    simp_rw [sel_one]
  have bnd : flag b p < 2^15 := by
    have t : flag b p ≤ ∑ j : Bits, 2^j.val := sum_le_sum fun j _ => by
      simpa using Nat.mul_le_mul_right (2^j.val) (h (p j))
    exact lt_of_le_of_lt t (by decide +kernel)
  have lo := total_rem p h
  have hi : (∑ j, ∑ i, remTerm b p j i) + flag b p*2^420 < 2^435 := by omega
  rw [Nat.mod_eq_of_lt hi] at e
  rw [← Nat.mod_mul_right_div_self,show (2:ℕ)^420*2^15 = 2^435 by decide +kernel,e,
    mul_comm (flag b p),Nat.add_mul_div_left _ _ (by decide +kernel),
    Nat.div_eq_of_lt lo,zero_add]

end DysonSix

namespace DysonSix

open Finset
open scoped Classical
noncomputable section

def vi : Pattern → ℕ := Sum.elim (fun x => x.val) (fun x => 4+x.val)

def lo : Bits → Pattern :=
  (fun i => match i.val with
  | 0 => .inl 0
  | 1 => .inl 0
  | 2 => .inl 1
  | 3 => .inl 0
  | 4 => .inl 1
  | 5 => .inl 2
  | 6 => .inl 0
  | 7 => .inl 1
  | 8 => .inl 2
  | 9 => .inl 3
  | 10 => .inl 0
  | 11 => .inl 1
  | 12 => .inl 2
  | 13 => .inl 3
  | _ => .inr 0)

def hi : Bits → Pattern :=
  (fun i => match i.val with
  | 0 => .inl 1
  | 1 => .inl 2
  | 2 => .inl 2
  | 3 => .inl 3
  | 4 => .inl 3
  | 5 => .inl 3
  | 6 => .inr 0
  | 7 => .inr 0
  | 8 => .inr 0
  | 9 => .inr 0
  | 10 => .inr 1
  | 11 => .inr 1
  | 12 => .inr 1
  | 13 => .inr 1
  | _ => .inr 1)

def tri (i j : ℕ) := (max i j)*(max i j-1)/2 + min i j

def idx6 (i j : Pattern) : Bits := ⟨tri (vi i) (vi j)%15,by omega⟩

theorem indexed (i j : Pattern) (h : i ≠ j) :
    (lo (idx6 i j) = i ∧ hi (idx6 i j) = j) ∨ (lo (idx6 i j) = j ∧ hi (idx6 i j) = i) := by
  revert i j h
  decide +kernel

def abit (H : SimpleGraph Pattern) (j : Bits) : ℕ := if H.Adj (hi j) (lo j) then 1 else 0
def encode (H : SimpleGraph Pattern) := ∑ j, abit H j * 2 ^ j.val

theorem enc_lt (H : SimpleGraph Pattern) : encode H < 32768 := by
  apply lt_of_le_of_lt (b := ∑ j : Bits, 2^j.val)
  · apply sum_le_sum
    intro i _
    unfold abit
    split <;> simp
  · decide +kernel

theorem abit_idx (H : SimpleGraph Pattern) (i j : Pattern) (h : i ≠ j) :
    abit H (idx6 i j) = if H.Adj i j then 1 else 0 := by
  unfold abit
  rcases indexed i j h with t|t
  · rw [t.1,t.2,show H.Adj j i ↔ H.Adj i j from ⟨fun h => h.symm, fun h => h.symm⟩]
  · simp [t.1,t.2]

theorem abit_perm (H : SimpleGraph Pattern) (p : Equiv.Perm (Fin 4))
    (q : Equiv.Perm (Fin 2)) (j : Bits) :
    abit (H.comap (Sum.map p q)) j =
      abit H (idx6 (Sum.map p q (hi j)) (Sum.map p q (lo j))) := by
  have ne : hi j ≠ lo j := by revert j; decide +kernel
  have inj : Sum.map p q (hi j) ≠ Sum.map p q (lo j) := (Equiv.sumCongr p q).injective.ne ne
  rw [abit_idx H _ _ inj]
  simp [abit,SimpleGraph.comap_adj]

theorem abit_compl (H : SimpleGraph Pattern) (j : Bits) : abit H j + abit Hᶜ j = 1 := by
  have ne : hi j ≠ lo j := by revert j; decide +kernel
  simp [abit,SimpleGraph.compl_adj,ne]
  split <;> simp_all

theorem enc_compl (H : SimpleGraph Pattern) : encode Hᶜ = 32767-encode H := by
  have h : encode H + encode Hᶜ = 32767 := by
    unfold encode
    rw [← sum_add_distrib]
    simp_rw [← add_mul, abit_compl, one_mul]
    decide +kernel
  omega

end
end DysonSix

namespace DysonSix

open Finset Search

def digit72 (a j : Nat) := (a / 2^(72*j)) % 2^72

def pal (a : Nat) :=
  allN (fun j => Nat.ble (digit72 a j) 131072 &&
    Nat.beq (digit72 a j) (digit72 a (139-j))) 140

def vector (a : ℕ) (j : Fin 140) : ℤ := (digit72 a j : ℤ) - 65536

def bias : ℕ := ((2^10080-1)/(2^72-1))*65536

private theorem sumDigits (a k : ℕ) :
    (∑ i ∈ range k, digit72 a i * (2^72)^i) + a/(2^72)^k * (2^72)^k = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_assoc]
    have div : a / (2 ^ 72) ^ (k + 1) = a / (2^72)^k / 2^72 := by
      rw [Nat.div_div_eq_div_mul,pow_succ]
    rw [div,pow_succ' (2^72 : ℕ) k,← mul_assoc,← add_mul,digit72,pow_mul,
      mul_comm (_ / _ / _) _, Nat.mod_add_div,ih]

set_option exponentiation.threshold 11000 in
set_option maxRecDepth 8192 in
private theorem bias_sum :
    ∑ i : Fin 140, (65536 : ℤ) * radix ^ i.val = bias := by
  decide +kernel

set_option exponentiation.threshold 11000 in
set_option maxRecDepth 8192 in
theorem represents_of_pal {a : ℕ} (ha : a < 2^10080) (e : pal a = true) :
    Represents (n := 138) radix 65536 (↑(2^10080+a-bias : ℕ)) (vector a) := by
  have h (i : Fin 140) :
      digit72 a i ≤ 131072 ∧ digit72 a i = digit72 a i.rev := by
    unfold pal at e
    have q := allN_spec _ _ e i i.isLt
    rw [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at q
    rwa [Fin.val_rev,show 140-(i.val+1) = 139-i.val by omega]
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold vector
    rw [abs_le]
    have := (h i).1
    omega
  · intro i
    unfold vector
    rw [(h i).2]
  · have eq : ∑ i : Fin 140, (digit72 a i : ℤ) * radix^i.val = a := by
      have u := sumDigits a 140
      rw [Nat.div_eq_of_lt (by exact ha.trans_eq (by decide +kernel)),zero_mul,
        add_zero,← Fin.sum_univ_eq_sum_range] at u
      have c := congrArg (Nat.cast : ℕ → ℤ) u
      simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at c
      exact c
    have b : bias ≤ 2^10080 := by decide +kernel
    change (↑(2^10080+a-bias : ℕ) : ℤ) ≡ ∑ i : Fin 140, vector a i * radix^i.val
      [ZMOD radix*(radix*radix^138)]
    simp only [vector,sub_mul,sum_sub_distrib,eq,bias_sum]
    rw [Int.natCast_sub (by omega),Int.natCast_add,Nat.cast_pow,Nat.cast_ofNat,
      show radix*(radix*radix^138) = (2 : ℤ)^10080 by decide +kernel]
    exact ((Int.modEq_zero_iff_dvd.mpr (dvd_refl _)).add (Int.ModEq.refl _)
      |>.sub (Int.ModEq.refl _)).trans (by simp)

end DysonSix
