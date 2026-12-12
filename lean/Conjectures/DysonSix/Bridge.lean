import Conjectures.DysonSix.Codec
import Conjectures.DysonSix.Evaluate

/-!
## The packed test implies negativity of the window score

Every root record is checked against the definition of its two-sets,
multipliers and weights; the list of roots has neither gaps nor duplicates.
The six contributions are combined as squares in opposite pairs.
-/

noncomputable section

namespace DysonSix

open Finset Search
open scoped Classical
set_option exponentiation.threshold 500

namespace Raw

def k8 (i j : Fin 8) : Edges := ⟨tri i j % 28, by omega⟩

private theorem k8_ok (i j : Fin 8) (h : i ≠ j) :
    get positions 6 (k8 i j) = 8*i.val+j.val ∨
    get positions 6 (k8 i j) = 8*j.val+i.val := by
  revert i j h
  decide +kernel

def data (a : Nat) (i : Edges) := spacedBit a i

theorem data_le (a : Nat) (i : Edges) : data a i ≤ 1 := Nat.and_le_right

private theorem bit_zero (x : ℕ) (h : x ≤ 1) : x.testBit 0 = true ↔ x = 1 := by
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl <;> decide

theorem data_eq {a : Nat} {H : Graph 8} (e : Enc H a) (i j : Fin 8) (ne : i ≠ j) :
    data a (k8 i j) = if H.Adj i j then 1 else 0 := by
  have t : data a (k8 i j) = 1 ↔ H.Adj i j := by
    rw [← bit_zero _ (data_le _ _)]
    have hget (u : Nat) : (Nat.land (Nat.shiftRight a u) 1).testBit 0 = a.testBit u := by
      change ((a >>> u) &&& 1).testBit 0 = _
      simp
    rw [data,spacedBit,hget]
    rcases k8_ok i j ne with h|h
    · rw [h,e]
    · rw [h,e]
      exact ⟨fun h => h.symm,fun h => h.symm⟩
  have := data_le a (k8 i j)
  split
  · exact t.mpr ‹_›
  · have ne1 : data a (k8 i j) ≠ 1 := fun h => ‹¬H.Adj i j› (t.mp h)
    omega

theorem space_eq (a : Nat) : space a 28 = spread (data a) := by
  suffices ∀ n : Nat, space a n = ∑ i ∈ range n, spacedBit a i * 2^(15*i) by
    rw [this, ← Fin.sum_univ_eq_sum_range]
    rfl
  intro n
  induction n with
  | zero => simp [space]
  | succ n ih =>
    rw [space, ih, sum_range_succ,add_comm]
    exact congrArg (fun x => x + ∑ i ∈ range n, spacedBit a i * 2^(15*i))
      (Nat.shiftLeft_eq (spacedBit a n) (15*n))

def rt (a : ℕ) (i : Fin 4) : Fin 8 := ⟨name a i,get_lt a 3 i⟩

def ends : Fin 6 → Fin 2 → ℕ :=
  fun i j => match i.val, j.val with
  | 0,0 | 1,0 | 2,0 => 4
  | 0,_ | 3,0 | 4,0 => 5
  | 1,_ | 3,_ | 5,0 => 6
  | _,_ => 7

def tl (a : ℕ) (j : Fin 6) (i : Fin 2) : Fin 8 :=
  ⟨name a (ends j i),get_lt a 3 _⟩

def prm (a : ℕ) (j : Fin 6) : Pattern → Fin 8 := Sum.elim (rt a) (tl a j)

def indices (a : ℕ) (j : Fin 6) (i : Bits) : Edges :=
  k8 (prm a j (hi i)) (prm a j (lo i))

def roots (a : ℕ) := univ.image (rt a)
def tails (a : ℕ) (j : Fin 6) := univ.image (tl a j)

abbrev Good (a : ℕ) :=
  (∀ i j, rt a i = rt a j → i = j) ∧
  (∀ t i j, tl a t i = tl a t j → i = j) ∧
  (∀ t i, prm a t (hi i) ≠ prm a t (lo i)) ∧
  (∀ t : Fin 6, pick a t.val = gather (indices a t)) ∧
  (∀ s t, tails a s = tails a t → s = t) ∧
  univ.image (tails a) = (univ \ roots a).powersetCard 2 ∧
  (∀ i j, weight (tails a i) (tails a j) =
    (if i = j then 2 else if i.rev = j then 1640 else 41))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem schedule_ok (a : ℕ) (ha : a ∈ schedule) : Good a := by
  have ok : schedule.all (fun a => decide (Good a)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok a ha)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem root_list :
    (schedule.map roots).Nodup ∧ (schedule.map roots).toFinset = univ.powersetCard 4 := by
  decide +kernel

theorem flag_eq {a : Nat} {H : Graph 8} (e : Enc H a) (r : Nat) (hr : Good r) (j : Fin 6) :
    flag (data a) (indices r j) = encode (H.comap (prm r j)) := by
  apply sum_congr rfl
  intro i _
  rw [indices, data_eq e _ _ (hr.2.2.1 j i)]
  simp [abit,SimpleGraph.comap_adj]

private theorem cut (x : ℕ) :
    Nat.land (Nat.shiftRight x 420) 32767 = x / 2^420 % 2^15 := by
  change (x >>> 420) &&& (2^15-1) = _
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,Bool.and_comm]

theorem read_eq {a : Nat} {H : Graph 8} (e : Enc H a) (r : Nat) (hr : Good r) (j : Fin 6) :
    readFlag (space a 28) (pick r j.val) =
      labels (idx (encode (H.comap (prm r j)))) := by
  rw [space_eq,hr.2.2.2.1 j,readFlag,cut]
  change labels (idx (spread (data a) * gather (indices r j) / 2^420 % 2^15)) = _
  rw [select_bits _ (data_le a),flag_eq e r hr]

end Raw
end DysonSix

namespace DysonSix

open Finset

/-- Kneser pairs in order (0,5), (1,4), (2,3). -/
def rowWeight (i j : Fin 6) : ℤ :=
  if i = j then 2 else if i.rev = j then 1640 else 41

namespace Raw

private theorem cast_sub {a b : ℕ} {n : ℤ} (h : (a : ℤ) - b = n)
    (hn : 0 ≤ n) : ((Nat.sub a b : ℕ) : ℤ) = n := by
  change ((a-b : ℕ) : ℤ) = n
  omega

private theorem w (i j : Fin 6) :
    rowWeight i j = if i.val = j.val then 2 else if i.val+j.val = 5 then 1640 else 41 := by
  revert i j
  decide +kernel

set_option maxHeartbeats 600000 in
theorem row_eq (v : Fin 6 → ℕ) :
    (row (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) : ℤ) =
      ∑ i, ∑ j, rowWeight i j * ((v i : ℤ) * v j) := by
  apply cast_sub
  · simp [sq,Fin.sum_univ_succ,w]
    ring
  · apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    apply mul_nonneg _ (by positivity)
    unfold rowWeight
    split_ifs <;> decide


open Search
open scoped Classical
noncomputable section

def idOf (H : SimpleGraph Pattern) := idx (encode H)
def vectors : Forms (Fin 140) := fun H => vector (shorter (idOf H))
def coded : Forms Unit := fun H _ => labels (idOf H)

def raw (H : Graph 8) (R P : Finset (Fin 8)) :=
  (values coded H R P ()).toNat

variable (H : Graph 8) (r : Nat) (hr : Good r)

private theorem sp (n : ℕ) (f : Fin n → Fin 8) (h : Function.Injective f) :
    span (⟨f,h⟩ : Fin n ↪ Fin 8) = univ.image f := map_eq_image _ _

theorem on_flag {I : Type} {f : Forms I} (hf : Symmetric f)
    (ok : Good r) (j : Fin 6) :
    values f H (roots r) (tails r j) = f (H.comap (prm r j)) := by
  have a : Function.Injective (rt r) := fun i j h => ok.1 _ _ h
  have b : Function.Injective (tl r j) := fun i k h => ok.2.1 j _ _ h
  rw [roots,tails,← sp _ _ a,← sp _ _ b,values_span hf]
  rfl

theorem on_raw (hc : Symmetric coded) (ok : Good r) (j : Fin 6) :
    raw H (roots r) (tails r j) = labels (idOf (H.comap (prm r j))) := by
  rw [raw,on_flag H r hc ok,coded]
  exact Int.toNat_natCast _

def subtotal (R : Finset (Fin 8)) : ℤ :=
  ∑ P ∈ (univ \ R).powersetCard 2, ∑ Q ∈ (univ \ R).powersetCard 2,
    weight P Q * ((raw H R P : ℤ) * raw H R Q)

theorem term_eq (hc : Symmetric coded) (ok : Good r) {a : Nat} (e : Enc H a) :
    (evalTerm (space a 28) r : ℤ) = subtotal H (roots r) := by
  let v (i : Fin 6) := raw H (roots r) (tails r i)
  have he (i : Fin 6) : readFlag (space a 28) (pick r i.val) = v i :=
    (read_eq e r ok i).trans (on_raw H r hc ok i).symm
  have t : evalTerm (space a 28) r = row (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
    rw [← he, ← he, ← he, ← he, ← he, ← he]
    rfl
  have it : Function.Injective (tails r) := fun i j h => ok.2.2.2.2.1 _ _ h
  rw [t,row_eq,subtotal,← ok.2.2.2.2.2.1,sum_image it.injOn]
  apply sum_congr rfl
  intro i _
  rw [sum_image it.injOn]
  apply sum_congr rfl
  intro j _
  rw [ok.2.2.2.2.2.2 i j]
  rfl

theorem full (hc : Symmetric coded) {a : Nat} (e : Enc H a) :
    (tally (space a 28) schedule : ℤ) =
      score (fun R P Q => (raw H R P : ℤ) * raw H R Q) univ := by
  change _ = ∑ R ∈ univ.powersetCard 4, subtotal H R
  rw [← root_list.2, List.sum_toFinset _ root_list.1, List.map_map]
  suffices ∀ L : List ℕ, (∀ r ∈ L, Good r) →
      (tally (space a 28) L : ℤ) = (L.map (subtotal H ∘ roots)).sum from
    this schedule schedule_ok
  intro L
  induction L with
  | nil => simp [tally]
  | cons r rs ih =>
    intro h
    rw [tally]
    change (↑(evalTerm (space a 28) r + tally (space a 28) rs) : ℤ) = _
    rw [Nat.cast_add,term_eq H r hc (h _ (by simp)) e,ih (fun s hs => h s (by simp [hs]))]
    rfl

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 11000 in
set_option maxHeartbeats 800000 in
theorem packed_point (hc : Symmetric coded) (hf : Symmetric vectors)
    (hp : ∀ F, Represents (n := 138) radix 65536 (labels (idOf F)) (vectors F))
    {a : Nat} (e : Enc H a) (neg : negative a = true) :
    points vectors H univ < 0 := by
  have hn : probe (tally (space a 28) schedule) = true := by
    unfold probe
    unfold negative at neg
    exact neg
  unfold points
  rw [show (fun (a b : Fin 8) => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin 8)) from Subsingleton.elim ..]
  refine packed_score (univ : Finset (Fin 8)) (by simp) (values vectors H) (raw H)
    ?_ (tally (space a 28) schedule) (full H hc e) hn
  intro R hr P hP
  rw [← root_list.2,List.mem_toFinset] at hr
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp hr
  have ok := schedule_ok r h
  rw [← ok.2.2.2.2.2.1] at hP
  obtain ⟨j,_,rfl⟩ := mem_image.mp hP
  rw [on_raw H r hc ok,on_flag H r hf ok]
  exact hp _

end
end Raw
end DysonSix

end
