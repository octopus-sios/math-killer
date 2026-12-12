import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# 36 points affinely spanning real three-space with even line counts

Upper bound for the first problem in §5 of Kalmanovich–Nivasch,
*Line-all-even sets in all dimensions*, arXiv:2612.11566.

For each point record the distinct projective directions to later points.
Each direction occurs once per point that fails to contribute a new line in
reverse insertion order. Thus an even number of occurrences suffices, even
with collinear triples. The finite arithmetic uses integer representatives:
840 clears every possible nonzero leading difference (absolute value ≤ 8).
-/

namespace LineAllEven

abbrev Z := ℤ × ℤ × ℤ

def lead (x y z : ℤ) := if x ≠ 0 then x else if y ≠ 0 then y else z

def key (p q : Z) : Z :=
  let x := p.1 - q.1
  let y := p.2.1 - q.2.1
  let z := p.2.2 - q.2.2
  let r := 840 / lead x y z
  (r*x, r*y, r*z)

def valid (p q : Z) : Bool :=
  let a := lead (p.1 - q.1) (p.2.1 - q.2.1) (p.2.2 - q.2.2)
  a * (840 / a) == 840

def losses : List Z → List Z
  | [] => []
  | p :: ps => (ps.map (key p)).dedup ++ losses ps

def ordered (p q : Z) : Bool :=
  if p.1 == q.1 then
    if p.2.1 == q.2.1 then p.2.2 ≤ q.2.2 else p.2.1 ≤ q.2.1
  else p.1 ≤ q.1

/-- A structurally recursive arrangement of the keys. Only preservation of
multiplicities matters: the final test itself checks equality within pairs. -/
def blend : ℕ → List Z → List Z → List Z
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    if ordered x y then x :: blend n xs (y::ys) else y :: blend n (x::xs) ys

lemma blend_perm (n : ℕ) (xs ys : List Z) : (blend n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => simp [blend]
  | succ n ih =>
    cases xs with
    | nil => simp [blend]
    | cons x xs =>
      cases ys with
      | nil => simp [blend]
      | cons y ys =>
        rw [blend]
        split
        · exact (ih xs (y::ys)).cons x
        · exact ((ih (x::xs) ys).cons y).trans List.perm_middle.symm

def arrange : ℕ → List Z → List Z
  | 0, xs => xs
  | n+1, xs =>
    let k := xs.length / 2
    blend xs.length (arrange n (xs.take k)) (arrange n (xs.drop k))

lemma arrange_perm (n : ℕ) (xs : List Z) : (arrange n xs).Perm xs := by
  induction n generalizing xs with
  | zero => simp [arrange]
  | succ n ih =>
    rw [arrange]
    refine (blend_perm _ _ _).trans (((ih _).append (ih _)).trans ?_)
    rw [List.take_append_drop]

def paired : List Z → Bool
  | [] => true
  | [_] => false
  | x :: y :: xs => x == y && paired xs

def points : List Z := [
  (4,0,0), (-4,0,0), (0,4,0), (0,-4,0), (0,0,4), (0,0,-4),
  (1,1,0), (-1,-1,0), (4,4,0), (-4,-4,0), (2,2,0),
  (1,-1,0), (-1,1,0), (4,-4,0), (-4,4,0), (2,-2,0),
  (0,1,1), (0,-1,-1), (0,4,4), (0,-4,-4), (0,2,2),
  (0,1,-1), (0,-1,1), (0,4,-4), (0,-4,4), (0,2,-2),
  (1,0,1), (-1,0,-1), (4,0,4), (-4,0,-4), (2,0,2),
  (-1,0,1), (1,0,-1), (-4,0,4), (4,0,-4), (-2,0,2)]

theorem ok : points.Pairwise (fun p q => valid p q = true) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem cert : paired (arrange 10 (losses points)) = true := by decide +kernel

abbrev V := ℝ × ℝ × ℝ

def coord (p : Z) : V := (p.1, p.2.1, p.2.2)

lemma coord_inj : Function.Injective coord := by
  intro p q
  simp [coord, Prod.ext_iff]

/-- Affine line in the direction u through p. -/
def through (u p : V) : Set V := Set.range (fun t : ℝ => p + t • u)

lemma through_eq (u p q : V) :
    through u p = through u q ↔ ∃ t : ℝ, p - q = t • u := by
  constructor
  · intro h
    have hp : p ∈ through u p := ⟨0, by simp⟩
    rw [h] at hp
    obtain ⟨t, ht⟩ := hp
    exact ⟨t, by rw [← ht]; simp⟩
  · rintro ⟨t, ht⟩
    have he : p = q + t • u := by rw [← ht]; abel
    rw [he]
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨t + r, by simp only [add_smul, add_assoc]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r - t, by simp only [sub_smul]; abel⟩

noncomputable def pivot (u : V) : ℝ :=
  if u.1 ≠ 0 then u.1 else if u.2.1 ≠ 0 then u.2.1 else u.2.2

noncomputable def normDir (u : V) : V := (840 / pivot u) • u

lemma pivot_ne {u : V} (hu : u ≠ 0) : pivot u ≠ 0 := by
  unfold pivot
  split_ifs with h k
  · exact h
  · exact k
  · exact fun hz => hu (Prod.ext (not_ne_iff.mp h) (Prod.ext (not_ne_iff.mp k) hz))

lemma normDir_smul (t : ℝ) (ht : t ≠ 0) (u : V) : normDir (t • u) = normDir u := by
  have hp : pivot (t • u) = t * pivot u := by
    simp [pivot, mul_ite, ht]
  unfold normDir
  rw [hp, smul_smul, mul_comm t (pivot u), div_mul_eq_div_div,
    div_mul_cancel₀ _ ht]

lemma key_spec {p q : Z} (h : valid p q = true) :
    coord p - coord q ≠ 0 ∧ coord (key p q) = normDir (coord p - coord q) := by
  let a := lead (p.1 - q.1) (p.2.1 - q.2.1) (p.2.2 - q.2.2)
  have he : a * (840 / a) = 840 := beq_iff_eq.mp h
  have hm : pivot (coord p - coord q) = (a : ℝ) := by
    simp [pivot, coord, a, lead, sub_ne_zero]
  have hr : (a : ℝ) * ((840 / a : ℤ) : ℝ) = 840 := by exact_mod_cast he
  have ha : (a : ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hr
    norm_num at hr
  constructor
  · intro hz
    rw [hz] at hm
    exact ha (by rw [← hm]; simp [pivot])
  · have hh : (840 : ℝ) / a = ((840 / a : ℤ) : ℝ) := by
      rw [div_eq_iff ha, mul_comm]; exact hr.symm
    rw [normDir, hm, hh]
    simp [key, a, coord]

lemma same_iff (u : V) {p q : Z} (h : valid p q = true) :
    through u (coord p) = through u (coord q) ↔ coord (key p q) = normDir u := by
  obtain ⟨hne, he⟩ := key_spec h
  rw [through_eq, he]
  constructor
  · rintro ⟨t, ht⟩
    have ht' : t ≠ 0 := fun h0 => hne (by rw [ht, h0, zero_smul])
    rw [ht, normDir_smul t ht']
  · intro hd
    refine ⟨(840 / pivot (coord p - coord q))⁻¹ * (840 / pivot u), ?_⟩
    have h' : (840 : ℝ) / pivot (coord p - coord q) ≠ 0 :=
      div_ne_zero (by norm_num) (pivot_ne hne)
    rw [mul_smul, ← normDir, ← hd, normDir, inv_smul_smul₀ h']

open scoped Classical

lemma paired_even (v : V) (l : List Z) (h : paired l = true) :
    Even ((l.map coord).count v) := by
  induction l using paired.induct with
  | case1 => simp
  | case2 => simp [paired] at h
  | case3 x y xs ih =>
    simp [paired] at h
    obtain ⟨rfl, hp⟩ := h
    specialize ih hp
    by_cases hxy : coord x = v
    · simp [hxy, Nat.even_iff] at ih ⊢
      omega
    · simpa [List.count_cons, hxy] using ih

/-- Inserting p loses one new line precisely in directions to some later point.
The deduplication at p is essential when three or more points are collinear. -/
lemma losses_count (u : V) (ps : List Z)
    (hp : ps.Pairwise (fun p q => valid p q = true)) :
    ((ps.toFinset.image coord).image (through u)).card +
      ((losses ps).map coord).count (normDir u) = ps.length := by
  induction ps with
  | nil => simp [losses]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp hp
    specialize ih ht
    let T := (ps.toFinset.image coord).image (through u)
    have hm : normDir u ∈ (ps.map (key p)).map coord ↔ through u (coord p) ∈ T := by
      simp only [List.mem_map, T, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨q,hq,rfl⟩, h⟩
        exact ⟨coord q, ⟨q,hq,rfl⟩, ((same_iff u (hp q hq)).mpr h).symm⟩
      · rintro ⟨_, ⟨q,hq,rfl⟩, h⟩
        exact ⟨key p q, ⟨q,hq,rfl⟩, (same_iff u (hp q hq)).mp h.symm⟩
    rw [List.toFinset_cons, Finset.image_insert, Finset.image_insert, losses,
      List.map_append, ← List.dedup_map_of_injective coord_inj, List.count_append,
      List.count_dedup, if_congr hm rfl rfl, List.length_cons]
    by_cases h : through u (coord p) ∈ T
    · rw [ite_eq_left h, Finset.insert_eq_of_mem h, ← ih]; ac_rfl
    · rw [ite_eq_right h, Finset.card_insert_of_notMem h, zero_add, ← ih]; ac_rfl

noncomputable def witness : Finset V := points.toFinset.image coord

lemma spans : affineSpan ℝ (witness : Set V) = ⊤ := by
  let A := affineSpan ℝ (witness : Set V)
  have h (p : Z) (hp : p ∈ points) : coord p ∈ A :=
    subset_affineSpan ℝ (witness : Set V)
      (Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,rfl⟩)
  have hx := h (4,0,0) (by decide)
  have nx := h (-4,0,0) (by decide)
  have hy := h (0,4,0) (by decide)
  have ny := h (0,-4,0) (by decide)
  have hz := h (0,0,4) (by decide)
  have nz := h (0,0,-4) (by decide)
  refine top_unique ?_
  rintro ⟨x,y,z⟩ _
  have hh := A.smul_vsub_vadd_mem (z/8) hz nz
    (A.smul_vsub_vadd_mem (y/8) hy ny (A.smul_vsub_vadd_mem ((x-4)/8) hx nx hx))
  convert hh using 1
  ext <;> norm_num [vadd_eq_add, vsub_eq_sub, coord]

/-- An upper bound, not an assertion of minimality. -/
theorem exists_nonplanar :
    ∃ S : Finset (ℝ × ℝ × ℝ), S.card = 36 ∧ affineSpan ℝ (S : Set V) = ⊤ ∧
      ∀ u : V, u ≠ 0 → Even (S.image (fun p => Set.range (fun t : ℝ => p + t • u))).card := by
  refine ⟨witness, ?_, spans, ?_⟩
  · rw [witness, Finset.card_image_of_injective _ coord_inj,
      List.toFinset_card_of_nodup (by decide : points.Nodup)]
    rfl
  · intro u _
    change Even (witness.image (through u)).card
    have hc := paired_even (normDir u) _ cert
    rw [((arrange_perm _ _).map coord).count_eq] at hc
    have he := losses_count u points ok
    have ht : Even points.length := by rw [Nat.even_iff]; rfl
    rw [← he, Nat.even_add] at ht
    exact ht.mpr hc

end LineAllEven
