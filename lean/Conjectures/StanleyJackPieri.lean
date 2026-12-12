import Conjectures.StanleyJackLift

/-!
# Power-sum orthogonality and vertical Pieri

There are enough rows for the exchange calculation once N ≥ 2n.
The index of the cycle vector used in degree n is an *actual*
monotone row array of size n. The lift theorem supplies it, including
the dominance restriction. The proofs do not assume orthogonality,
the norm, or the multiplication rule.
-/

namespace StanleyJackNearPieri.Exchange
open Finset Power
open scoped Classical
noncomputable section

variable {N : ℕ}

private theorem choose_lift (p : Rows N) :
    ∃ f g, Monotone p → Lift p f g := by
  by_cases hp : Monotone p
  · obtain ⟨f,g,h⟩ := lift_exists p hp
    exact ⟨f,g,fun _ => h⟩
  · exact ⟨0,0,fun h => (hp h).elim⟩

def diagram (p : Rows N) := (choose_lift p).choose
def cycles (p : Rows N) := (choose_lift p).choose_spec.choose
theorem cycles_triangular (p : Rows N) (hp : Monotone p) :
    Triangular p (cycles p) :=
  ((choose_lift p).choose_spec.choose_spec hp).2.1

theorem represents (p : Rows N) (hp : Monotone p) :
    Lift p (diagram p) (cycles p) := (choose_lift p).choose_spec.choose_spec hp

/-- Power coordinates; use at n = boxes p. -/
def monic (n : ℕ) (p : Rows N) : Power.Sym Q n := encode n (cycles p)

theorem extract (n : ℕ) (hn : n+n ≤ N) (q : Rows N)
    (hq : q ∈ shapes N n) {f g} (h : Link N f g) :
    scalar α (encode n g) (monic n q) = f q := by
  obtain ⟨hl,_,hp⟩ := represents q (mem_shapes.mp hq).1
  have he := (mem_shapes.mp hq).2
  unfold monic
  rw [scalar_encode]
  change cyclePair n g (cycles q) = _
  rw [← gram h hl n hn]
  unfold rowPair
  rw [sum_eq_single_of_mem q hq]
  · rw [hp q (by rw [he]; exact hq), ite_eq_left rfl, mul_div_cancel_right₀ _ (norm_ne q)]
  · intro p hm hne
    rw [hp p (by rw [he]; exact hm), ite_eq_right hne, mul_zero, zero_div]

/-- Includes incomparable shapes, even when content sums coincide. -/
theorem orthogonal (n : ℕ) (hn : n+n ≤ N) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N n) :
    scalar α (monic n p) (monic n q) =
      if q=p then H' p / H p else 0 := by
  obtain ⟨hm,he⟩ := mem_shapes.mp hp
  obtain ⟨hl,_,h⟩ := represents p hm
  exact (extract n hn q hq hl).trans
    ((h q (by rw [he]; exact hq)).trans (by rw [hook_norm p hm]))

/-- The coefficient with the output norm still attached. -/
theorem vertical (i n : ℕ) (hn : i+n+(i+n) ≤ N) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (i+n)) :
    scalar α (Power.mul (elem Q i) (monic n p)) (monic (i+n) q) =
      ∑ s : Finset (Fin N), if s.card=i ∧ addBoxes p s=q then monicNorm q * U p s else 0 := by
  obtain ⟨hm,he⟩ := mem_shapes.mp hp
  obtain ⟨ht,hb⟩ := mem_shapes.mp hq
  obtain ⟨hl,_,h⟩ := represents p hm
  change scalar α (Power.mul (elem Q i) (encode n (cycles p))) (monic (i+n) q) = _
  rw [← encode_cut, extract _ hn q hq (.create i hl)]
  exact pivot_step hm h i ht (by omega)

/-- Actual cell-hook product when the output differs by a vertical strip. -/
theorem vertical_hooks (i n : ℕ) (hn : i+n+(i+n) ≤ N) {p : Rows N}
    (hp : p ∈ shapes N n) (s : Finset (Fin N)) (he : s.card=i)
    (hq : Monotone (addBoxes p s)) :
    scalar α (Power.mul (elem Q i) (monic n p)) (monic (i+n) (addBoxes p s)) =
      (H' (addBoxes p s) / H (addBoxes p s)) * hookPieri p s := by
  obtain ⟨hm,hb⟩ := mem_shapes.mp hp
  have h : addBoxes p s ∈ shapes N (i+n) :=
    mem_shapes.mpr ⟨hq,by rw [boxes_add,hb,he,add_comm]⟩
  rw [vertical i n hn hp h, sum_eq_single s]
  · simp [he,hook_norm _ hq,up_hooks p s hm hq]
  · intro t _ ht
    simp [show addBoxes p t ≠ addBoxes p s from fun he => ht (add_injective p he)]
  · simp

def scaled (n : ℕ) (p : Rows N) : Power.Sym Q n := fun ρ => H p * monic n p ρ

theorem scaled_norm (n : ℕ) (hn : n+n ≤ N) {p : Rows N} (hp : p ∈ shapes N n) :
    scalar α (scaled n p) (scaled n p) = H p * H' p := by
  have h := H_ne p
  unfold scaled
  rw [scalar_scale, scalar_swap, scalar_scale, orthogonal n hn hp hp, ite_eq_left rfl]
  field_simp

end
end StanleyJackNearPieri.Exchange
