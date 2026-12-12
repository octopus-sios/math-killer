import Conjectures.StanleyJackDominance
import Conjectures.StanleyJackEncode

/-!
# Lifting individual diagrams into the power-sum space

Use inverse-norm measure, so the vector representing the monic
polynomial at p has a single nonzero entry N(p)=H'(p)/H(p).
Removing an entire left column gives a smaller diagram q. Applying
the elementary creator of the column height to the vector for q gives
the desired pivot with coefficient one; every other term lies strictly
below it in dominance. Induction uses the sum of prefix sums.
-/

namespace StanleyJackNearPieri.Exchange
open Finset Power
open scoped Classical
noncomputable section

variable {N : ℕ}

/-- Span of elementary products indexed by the columns of shapes
dominated by p. Raising a top set increments precisely those rows;
a column corresponds to that elementary generator, by encode_cut. -/
inductive Triangular : Rows N → (Cycles → Q) → Prop
  | start : Triangular 0 emptyCycle
  | zero (p : Rows N) : Triangular p (fun _ => 0)
  | add {p f g} : Triangular p f → Triangular p g →
      Triangular p (fun s => f s + g s)
  | scale {p g} (a : Q) : Triangular p g → Triangular p (fun s => a * g s)
  | column {p g} (s : Finset (Fin N)) : Top s → Triangular p g →
      Triangular (addBoxes p s) (cut s.card g)
  | lower {p q g} : boxes p = boxes q → Dominated p q →
      Triangular p g → Triangular q g

def Pivot (p : Rows N) (f : Rows N → Q) :=
  ∀ t ∈ shapes N (boxes p), f t = if t=p then monicNorm p else 0

def Lift (p : Rows N) (f : Rows N → Q) (g : Cycles → Q) :=
  Link N f g ∧ Triangular p g ∧ Pivot p f

theorem add_injective (p : Rows N) : Function.Injective (addBoxes p) := by
  intro s t h
  ext i
  have he := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [addBoxes,hs,ht] at he ⊢

theorem pivot_step {p : Rows N} (hp : Monotone p) {f : Rows N → Q} (hf : Pivot p f)
    (i : ℕ) {t : Rows N} (ht : Monotone t) (hn : boxes t = i+boxes p) :
    dn i f t = ∑ s : Finset (Fin N),
      if s.card=i ∧ addBoxes p s=t then monicNorm t * U p s else 0 := by
  refine sum_congr rfl fun s _ => ?_
  by_cases he : s.card = i
  · simp only [he, ↓reduceIte, true_and]
    by_cases h : addBoxes p s=t
    · subst t
      have hh := detailed_balance p s hp ht
      rw [remove_add, hf p (mem_shapes.mpr ⟨hp,rfl⟩)]
      simp only [↓reduceIte]
      rw [mul_comm, ← hh, mul_comm]
    · rw [ite_eq_right h]
      by_cases hd : D t s = 0
      · rw [hd,zero_mul]
      have hq := boxes_remove t s ht hd
      have he' : removeBoxes t s ≠ p := fun ha =>
        h (ha ▸ add_remove t s ht hd)
      rw [hf _ (mem_shapes.mpr ⟨down_legal t s ht hd,by omega⟩),
        ite_eq_right he',mul_zero]
  · simp [he]

private theorem column_pivot {q : Rows N} (hq : Monotone q)
    {f : Rows N → Q} (hf : Pivot q f) (s : Finset (Fin N)) (hs : Top s)
    (hp : Monotone (addBoxes q s)) :
    dn s.card f (addBoxes q s) = monicNorm (addBoxes q s) := by
  rw [pivot_step hq hf _ hp (by rw [boxes_add,add_comm]),sum_eq_single s]
  · simp [top_rise q s hs]
  · intro t _ ht
    simp [show addBoxes q t ≠ addBoxes q s from fun he => ht (add_injective q he)]
  · simp

private theorem column_support {q : Rows N} (hq : Monotone q)
    {f : Rows N → Q} (hf : Pivot q f) (s : Finset (Fin N)) (hs : Top s)
    {t : Rows N} (ht : t ∈ shapes N (boxes (addBoxes q s)))
    (hne : t ≠ addBoxes q s) (hd : dn s.card f t ≠ 0) :
    Dominated t (addBoxes q s) ∧ score t < score (addBoxes q s) := by
  obtain ⟨h,hb⟩ := mem_shapes.mp ht
  rw [boxes_add] at hb
  rw [pivot_step hq hf _ h (by omega)] at hd
  by_contra hn
  apply hd
  refine sum_eq_zero fun u _ => ?_
  split
  · rename_i hu
    obtain ⟨he,rfl⟩ := hu
    exact (hn ⟨column_max q hs he.le,column_strict q hs he
      (by rintro rfl; exact hne rfl)⟩).elim
  · rfl

private theorem eliminate {p : Rows N} {f : Rows N → Q} {g : Cycles → Q}
    (h : Link N f g) (ht : Triangular p g) (he : f p = monicNorm p)
    (hs : ∀ t ∈ shapes N (boxes p), t ≠ p → f t ≠ 0 → Dominated t p ∧ score t < score p)
    (ih : ∀ t : Rows N, score t < score p → Monotone t → ∃ F G, Lift t F G) :
    ∃ F G, Lift p F G := by
  let L := (shapes N (boxes p)).filter (fun t => Dominated t p ∧ score t < score p)
  have ex (t : Rows N) : ∃ F G, Link N F G ∧ Triangular p G ∧
      ∀ u ∈ shapes N (boxes p),
      F u = if t ∈ L ∧ t=u then -(f t) else 0 := by
    by_cases hm : t ∈ L
    · obtain ⟨hs',hd,hr⟩ := mem_filter.mp hm
      obtain ⟨hmo,hb⟩ := mem_shapes.mp hs'
      obtain ⟨F,G,hl,hT,hP⟩ := ih t hr hmo
      let c := -(f t)/monicNorm t
      refine ⟨_,_,.scale c hl,.scale c (.lower hb hd hT),?_⟩
      intro u hu
      rw [hP u (by rw [hb]; exact hu)]
      by_cases htu : t=u
      · subst u; simp [hm,c,norm_ne]
      · simp [hm,htu,Ne.symm htu]
    · exact ⟨_,_,.zero,.zero p,fun _ _ => by simp [hm]⟩
  choose F G hL hT hF using ex
  have ht' : Triangular p (fun s => ∑ t ∈ L, G t s) := by
    suffices ∀ S : Finset (Rows N), Triangular p (fun s => ∑ t ∈ S, G t s) from this _
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using Triangular.zero p
    | insert t S hn hi => simp only [sum_insert hn]; exact .add (hT t) hi
  refine ⟨_,_,.add h (link_sum L F G (fun t _ => hL t)),.add ht ht',?_⟩
  intro u hu
  change f u + (∑ t ∈ L, F t u) = _
  simp_rw [fun t => hF t u hu]
  have hw : (∑ t ∈ L, if t ∈ L ∧ t=u then -(f t) else 0) =
      if u ∈ L then -(f u) else 0 := by
    rw [← sum_ite_eq' L u (fun t => -(f t))]
    exact sum_congr rfl fun t hm => by simp [hm]
  rw [hw]
  by_cases hne : u=p
  · subst u
    simp [L,he]
  · rw [ite_eq_right hne]
    by_cases hf : f u = 0
    · simp [hf]
    · have hm : u ∈ L := mem_filter.mpr ⟨hu,hs u hu hne hf⟩
      simp [hm]

/-- Every shape has a triangular lift. No induction on a total
order arbitrarily resolving ties in an operator spectrum. -/
theorem lift_exists (p : Rows N) (hp : Monotone p) : ∃ F G, Lift p F G := by
  induction p using (measure (score (N := N))).wf.induction with
  | h p ih =>
    by_cases hz : p = 0
    · subst p
      refine ⟨_,_,.start,.start,fun t _ => ?_⟩
      simp [emptyRow,norm_empty]
    obtain ⟨q,s,hq,hs,he,hlt⟩ := remove_column p hp hz
    obtain ⟨F,G,hl,hT,hP⟩ := ih q hlt hq
    subst p
    exact eliminate (.create s.card hl) (.column s hs hT)
      (column_pivot hq hP s hs hp)
      (fun _ h => column_support hq hP s hs h) (fun t h => ih t h)

end
end StanleyJackNearPieri.Exchange
