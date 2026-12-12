import Conjectures.Schrijver.Pack

namespace SchrijverEulerianOrientations.Five
set_option maxRecDepth 16384

def width (d b : ℕ) := 77 + 11 * (d-b)

abbrev dataBound (d b : ℕ) (s : Pins) :=
  0 < price d b s ∧ size (field s) < 2^124 ∧ price d b s < 2^124 ∧
  100*price d b s ≤ 2^width d b ∧
  ∀ i, 100*price d (b-1) (add s i) ≤ 2^width d b

def L (d a b : ℕ) := if a=d ∧ b<d then 100 else 1
def R (d a b : ℕ) := if a=d ∧ b<d then 99 else 1

def vals (d a b : ℕ) (t : Pins) :=
  let f (i : F) := (L d a b * price d (b-1) (add t i))^a
  Pins.mk (f 0) (f 1) (f 2) (f 3) (f 4)

def w (d a b : ℕ) := 124 + width d b * a
def packedFields (n : ℕ) (xs : List Pins) : Pins :=
  ⟨pack n (fun s => (field s).a) xs,pack n (fun s => (field s).b) xs,
   pack n (fun s => (field s).c) xs,pack n (fun s => (field s).d) xs,
   pack n (fun s => (field s).e) xs⟩

def good (d a b : ℕ) :=
  let n := w d a b
  let xs := all (d-a)
  let fs := packedFields n xs
  let ps := pack n (price d a) xs
  (all (d-b)).all fun t =>
    let x := dot (vals d a b t) fs
    let y := (R d a b * price d b t)^a * ps
    decide ((flags n xs + y - x) &&& flags n xs = flags n xs)

theorem sound {d a b} (ha : ∀ s ∈ all (d-a), dataBound d a s)
    (hb : ∀ t ∈ all (d-b), dataBound d b t)
    (h : good d a b = true) {s t : Pins}
    (hs : s ∈ all (d-a)) (ht : t ∈ all (d-b)) :
    dot (vals d a b t) (field s) ≤ (R d a b * price d b t)^a * price d a s := by
  let x (s) := dot (vals d a b t) (field s)
  let y (s) := (R d a b * price d b t)^a * price d a s
  have hm (i : F) :
      (L d a b * price d (b-1) (add t i))^a ≤ (2^width d b)^a :=
    Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_right _ (show L d a b ≤ 100 by
      unfold L; split <;> decide)) ((hb _ ht).2.2.2.2 i)) _
  have hn : (R d a b * price d b t)^a ≤ (2^width d b)^a :=
    Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_right _ (show R d a b ≤ 100 by
      unfold R; split <;> decide)) ((hb _ ht).2.2.2.1)) _
  have hw : 2^w d a b = (2^width d b)^a * 2^124 := by
    unfold w; rw [pow_add,pow_mul,Nat.mul_comm]
  have hx (s) (hs : s ∈ all (d-a)) : x s ≤ 2^w d a b := by
    rw [hw]
    apply le_trans _ (Nat.mul_le_mul_left _ (ha _ hs).2.1.le)
    simp only [size,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ (hm 0)) (Nat.mul_le_mul_right _ (hm 1)))
      (Nat.mul_le_mul_right _ (hm 2))) (Nat.mul_le_mul_right _ (hm 3)))
      (Nat.mul_le_mul_right _ (hm 4))
  have hy (s) (hs : s ∈ all (d-a)) : y s < 2^w d a b := by
    rw [hw]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hn)
      (Nat.mul_lt_mul_of_pos_left (ha _ hs).2.2.1 (by positivity))
  apply compare_sound _ _ x y hx hy _ s hs
  have hh := of_decide_eq_true ((List.all_eq_true.mp h) t ht)
  unfold compareAll
  simp only [dot,packedFields,pack_mul,pack_add] at hh
  exact hh

/-- Share child prices between exponents, with smaller groups at the
lowest source degrees where the guard masks have the most lanes. -/
theorem levels (d : ℕ) (p : ℕ → Prop) (h₁ : ∀ i : Fin 1, p i.val)
    (h₂ : ∀ i : Fin 2, p (i.val+1)) (h₃ : ∀ i : Fin (d-3), p (i.val+3)) :
    ∀ i : Fin d, p i.val := by
  intro i
  by_cases ha : i.val < 1
  · exact h₁ ⟨i.val,ha⟩
  by_cases hb : i.val < 3
  · have h := h₂ ⟨i.val-1,by omega⟩
    change p (i.val-1+1) at h
    rwa [show i.val-1+1=i.val by omega] at h
  have h := h₃ ⟨i.val-3,by omega⟩
  change p (i.val-3+3) at h
  rwa [show i.val-3+3=i.val by omega] at h

end SchrijverEulerianOrientations.Five
