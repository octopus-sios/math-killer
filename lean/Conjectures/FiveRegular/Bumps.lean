import Conjectures.FiveRegular.Position
import Mathlib.Tactic.FinCases

namespace FiveRegular.Voltage.Quinary

open Cyclic (Vert Edge)

def bump {K : Type} [AddCommGroup K] (x : Six K) (j : Dbl) (k : K) : Six K :=
  [
   ⟨x.a+k,x.b,x.c,x.d,x.e,x.f⟩,
   ⟨x.a-k,x.b-k,x.c,x.d+k,x.e,x.f-k⟩,
   ⟨x.a-k,x.b,x.c-k,x.d,x.e+k,x.f⟩,
   ⟨x.a+k,x.b+k,x.c+k,x.d-k,x.e-k,x.f⟩,
   ⟨x.a-k,x.b,x.c,x.d+k,x.e,x.f-k⟩,
   ⟨x.a+k,x.b+k,x.c+k,x.d,x.e-k,x.f⟩,
   ⟨x.a+k,x.b,x.c+k,x.d,x.e,x.f⟩,
   ⟨x.a-k,x.b-k,x.c,x.d+k,x.e+k,x.f⟩
  ].getD j.val x

def diff {K : Type} [AddCommGroup K] (s : Edge → K) (j : Dbl) :=
  s (aux j) - s (main j)

def flipAt (j : Dbl) := Equiv.swap (main j) (aux j)

private theorem flipBad (s : Edge → F) (h : ¬Full false s) {a b : Edge}
    (hs : sameEnds false a b) : ¬ Full false (s ∘ Equiv.swap a b) := swap_full _ hs h

private theorem coords {K : Type} [AddCommGroup K] (r : Edge → K) :
    signature r = Six.mk
      (0 + r 11 - (r 1 + r 12 + r 7 - r 14 - r 3 + r 13 - r 6))
      (r 1 + r 2 - (r 1 + r 12 + r 7 - r 14 - r 3))
      (r 1 + r 12 + r 7 + r 9 - (r 1 + r 12 + r 7 - r 14 - r 3 + r 13 - r 6))
      (r 1 + r 12 + r 7 - r 14 + r 4 - -r 0)
      (r 1 + r 12 + r 7 - r 14 - r 3 + r 13 + r 8 - (r 1 + r 12 - r 5))
      (-r 0 + r 10 - (r 1 + r 12 - r 5)) := rfl

set_option maxHeartbeats 3000000 in
theorem bump_eq {K : Type} [AddCommGroup K] (s : Edge → K) (j : Dbl) :
    signature (s ∘ flipAt j) = bump (signature s) j (diff s j) := by
  let t (j : Dbl) (u : Edge) := if u = main j then s (aux j) else s u
  have H : signature (s ∘ flipAt j) = signature (t j) := by
    have h (u : Edge) (hu : u.val < 15) : (s ∘ flipAt j) u = t j u := by
      have hv : flipAt j u = if u = main j then aux j else u :=
        (show ∀ i x, x.val < 15 → flipAt i x = if x = main i then aux i else x by decide +kernel) j u hu
      simp only [Function.comp_apply,hv,t,apply_ite s]
    rw [coords,coords (t j)]
    rw [h 0 (by decide),
      h 1 (by decide),
      h 2 (by decide),
      h 3 (by decide),
      h 4 (by decide),
      h 5 (by decide),
      h 6 (by decide),
      h 7 (by decide),
      h 8 (by decide),
      h 9 (by decide),
      h 10 (by decide),
      h 11 (by decide),
      h 12 (by decide),
      h 13 (by decide),
      h 14 (by decide)]
  rw [H]
  fin_cases j
  · change signature (fun u : Edge => if u = 11 then s 16 else s u) = ⟨(signature s).a + (s 16 - s 11), (signature s).b, (signature s).c, (signature s).d, (signature s).e, (signature s).f⟩
    rw [coords,coords s]
    simp +decide only [↓reduceIte]
    congr 1 <;> abel
  · change signature (fun u : Edge => if u = 12 then s 17 else s u) = ⟨(signature s).a - (s 17 - s 12), (signature s).b - (s 17 - s 12), (signature s).c, (signature s).d + (s 17 - s 12), (signature s).e, (signature s).f - (s 17 - s 12)⟩
    rw [coords,coords s]
    simp +decide only [↓reduceIte]
    congr 1 <;> abel
  · change signature (fun u : Edge => if u = 13 then s 18 else s u) = ⟨(signature s).a - (s 18 - s 13), (signature s).b, (signature s).c - (s 18 - s 13), (signature s).d, (signature s).e + (s 18 - s 13), (signature s).f⟩
    rw [coords,coords s]
    simp +decide only [↓reduceIte]
    congr 1 <;> abel
  · change signature (fun u : Edge => if u = 14 then s 19 else s u) = ⟨(signature s).a + (s 19 - s 14), (signature s).b + (s 19 - s 14), (signature s).c + (s 19 - s 14), (signature s).d - (s 19 - s 14), (signature s).e - (s 19 - s 14), (signature s).f⟩
    rw [coords,coords s]
    simp +decide only [↓reduceIte]
    congr 1 <;> abel
  · change signature (fun u : Edge => if u = 1 then s 21 else s u) = ⟨(signature s).a - (s 21 - s 1), (signature s).b, (signature s).c, (signature s).d + (s 21 - s 1), (signature s).e, (signature s).f - (s 21 - s 1)⟩
    rw [coords,coords s]
    simp +decide only [↓reduceIte]
    congr 1 <;> abel
  · change signature (fun u : Edge => if u = 3 then s 22 else s u) = ⟨(signature s).a + (s 22 - s 3), (signature s).b + (s 22 - s 3), (signature s).c + (s 22 - s 3), (signature s).d, (signature s).e - (s 22 - s 3), (signature s).f⟩
    rw [coords,coords s]
    simp +decide only [↓reduceIte]
    congr 1 <;> abel
  · change signature (fun u : Edge => if u = 6 then s 23 else s u) = ⟨(signature s).a + (s 23 - s 6), (signature s).b, (signature s).c + (s 23 - s 6), (signature s).d, (signature s).e, (signature s).f⟩
    rw [coords,coords s]
    simp +decide only [↓reduceIte]
    congr 1 <;> abel
  · change signature (fun u : Edge => if u = 7 then s 24 else s u) = ⟨(signature s).a - (s 24 - s 7), (signature s).b - (s 24 - s 7), (signature s).c, (signature s).d + (s 24 - s 7), (signature s).e + (s 24 - s 7), (signature s).f⟩
    rw [coords,coords s]
    simp +decide only [↓reduceIte]
    congr 1 <;> abel

private theorem t_eq (s : Edge → F) (e : Edge) (h : e = 15 ∨ e = 20) :
    signature (s ∘ Equiv.swap 10 e) = inc (signature s) (s e - s 10) := by
  let t := s ∘ Equiv.swap 10 e
  have he (i : Edge) (hi : i.val < 15) (hn : i ≠ 10) : t i = s i := by
    have hv : i ≠ e := fun a => (show ¬e.val < 15 by rcases h with rfl|rfl <;> decide) (a ▸ hi)
    exact congrArg s (Equiv.swap_apply_of_ne_of_ne hn hv)
  change signature t = _
  rw [coords t,coords s,show t 10 = s e by simp [t],
    he 0 (by decide) (by decide),
    he 1 (by decide) (by decide),
    he 2 (by decide) (by decide),
    he 3 (by decide) (by decide),
    he 4 (by decide) (by decide),
    he 5 (by decide) (by decide),
    he 6 (by decide) (by decide),
    he 7 (by decide) (by decide),
    he 8 (by decide) (by decide),
    he 9 (by decide) (by decide),
    he 11 (by decide) (by decide),
    he 12 (by decide) (by decide),
    he 13 (by decide) (by decide),
    he 14 (by decide) (by decide)]
  simp only [inc,Six.mk.injEq,true_and]
  abel

def Can (x : X) (g : F) : Bool := allowed x && (g == 0 || allowed (inc x (-1)))

def Test (g : F) (s : Edge → F) :=
  ¬Full false s ∧ s 15 - s 10 = 1 ∧ s 20 - s 10 = g ∧ (g = 0 ∨ g = -1)

theorem Test.swap {g : F} {s : Edge → F} (h : Test g s) (i : Dbl) :
    Test g (s ∘ flipAt i) := by
  have H := (show ∀ j, sameEnds false (main j) (aux j) ∧ flipAt j 10 = 10 ∧
    flipAt j 15 = 15 ∧ flipAt j 20 = 20 by decide +kernel) i
  exact ⟨flipBad _ h.1 H.1,by simpa only [Function.comp_apply,H.2.1,H.2.2.1,H.2.2.2] using h.2⟩

theorem Test.bad {g : F} {s : Edge → F} (h : Test g s) :
    Bad (signature s) ∧ Can (signature s) g = true := by
  have first : ¬Good (signature s) := fun H => h.1 (enough _ _ (restore _ H))
  have other (e : Edge) (he : e = 15 ∨ e = 20) :
      ¬Good (inc (signature s) (s e - s 10)) := by
    rw [← t_eq _ _ he]
    have hs : sameEnds false 10 e := by rcases he with rfl|rfl <;> decide
    exact fun H => flipBad _ h.1 hs (enough _ _ (restore _ H))
  have second := other 15 (.inl rfl)
  rw [h.2.1] at second
  have hb : Bad (signature s) := ⟨first,second⟩
  refine ⟨hb,?_⟩
  simp only [Can,allows hb,Bool.true_and,Bool.or_eq_true,beq_iff_eq]
  rcases h.2.2.2 with z|z
  · exact .inl z
  · have third := other 20 (.inr rfl)
    rw [h.2.2.1,z] at third
    apply Or.inr
    apply allows
    exact ⟨third,by simpa [inc] using first⟩

theorem unchanged {s : Edge → F} {i j : Dbl} (h : i ≠ j) :
    diff (s ∘ flipAt i) j = diff s j := by
  have H := (show ∀ i j, i ≠ j → flipAt i (aux j) = aux j ∧ flipAt i (main j) = main j by
    decide +kernel) i j h
  simp only [diff,Function.comp_apply,H.1,H.2]

end FiveRegular.Voltage.Quinary
