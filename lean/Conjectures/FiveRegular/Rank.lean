import Conjectures.FiveRegular.Base
import Mathlib.Data.Fintype.Pi

/-!
The four-prime theorem reduces to finite *scalar* sufficient
conditions. Even at five, four nonflat restrictions suffice for
the distinct base: deleting an edge from an unsplit double never
helps, and only two single edges lie inside the core.
-/

namespace FiveRegular.Voltage

open Cyclic (Vert Edge)

def distinctTest {K : Type} [Add K] (t : Edge → K) :=
  ¬Flat (base false) t triple ∧ ¬Flat (base false) t core ∧
  ∀ i j, triple i → core j → ¬Flat (base false) t (except i j)

variable {A K : Type} [AddCommGroup A]

private theorem disj : ∀ i, triple i → ¬core i := by decide +kernel

private theorem twin : ∀ i j, triple i → triple j →
    (base false).src i = (base false).src j ∧ (base false).dst i = (base false).dst j := by
  decide +kernel

private theorem single : ∀ i, core i → i ≠ 2 → i ≠ 9 →
    ∃ j, core j ∧ i ≠ j ∧ (base false).src i = (base false).src j ∧
      (base false).dst i = (base false).dst j := by decide +kernel

private def pair (a b : Edge) := fun e => e = a ∨ e = b

private theorem pair_nonflat (s : Edge → A) {a b : Edge}
    (h : (base false).src a = (base false).src b ∧ (base false).dst a = (base false).dst b)
    (hne : s a ≠ s b) : ¬Flat (base false) s (pair a b) := by
  rintro ⟨x,hx⟩
  have ha := hx a (.inl rfl)
  have hb := hx b (.inr rfl)
  rw [h.1,h.2] at ha
  exact hne (add_left_cancel (ha.trans hb.symm))

/-- Keep one active core restriction. Deleting any one core edge
except possibly a or b cannot make the projected core flat. -/
private theorem pin_core (s : Edge → A) (hn : ¬Flat (base false) s core)
    (K : Type) [AddCommGroup K] :
    ∃ (D : Edge → Prop) (a b : Edge), ¬Flat (base false) s D ∧
      ∀ f : A → K, ¬Flat (base false) (f ∘ s) D →
        ¬Flat (base false) (f ∘ s) core ∧
        ∀ i j, triple i → core j → Flat (base false) (f ∘ s) (except i j) →
          j = a ∨ j = b := by
  by_cases h : ∃ a b, core a ∧ core b ∧
      ((base false).src a = (base false).src b ∧ (base false).dst a = (base false).dst b) ∧
      s a ≠ s b
  · obtain ⟨a,b,ha,hb,hp,hne⟩ := h
    refine ⟨pair a b,a,b,pair_nonflat s hp hne,fun f hf => ⟨?_,?_⟩⟩
    · rintro ⟨w,hw⟩
      exact hf ⟨w,fun e he => hw e (by rcases he with rfl|rfl <;> assumption)⟩
    · rintro i j hi _ ⟨w,hw⟩
      by_contra he
      apply hf
      refine ⟨w,fun e he' => hw e ?_⟩
      have := disj i hi
      unfold except
      rcases he' with rfl|rfl <;> grind
  · refine ⟨core,2,9,hn,fun f hf => ⟨hf,?_⟩⟩
    rintro i j hi hj ⟨w,hw⟩
    by_contra he
    obtain ⟨k,hk,hjk,h₁,h₂⟩ := single j hj (fun h => he (.inl h)) (fun h => he (.inr h))
    have heq : s j = s k := by
      by_contra h'
      exact h ⟨j,k,hj,hk,⟨h₁,h₂⟩,h'⟩
    apply hf
    refine ⟨w,fun e he => ?_⟩
    have ni := disj i hi
    by_cases hj' : e = j
    · rw [hj', h₁, h₂, Function.comp_apply, heq]
      exact hw k ⟨by grind,Ne.symm hjk⟩
    · exact hw e ⟨by grind,hj'⟩

private theorem third : ∀ a b, triple a → triple b → a ≠ b →
    ∃ c, ∀ i, triple i → i ≠ c → i = a ∨ i = b := by decide +kernel

variable [Field K] [Fintype K] {I : Type}

theorem distinct_projection (hk : 4 ≤ Fintype.card K) (s : Edge → I → K)
    (ht : ¬Flat (base false) s triple) (hc : ¬Flat (base false) s core)
    (he : ∀ i j, ¬Flat (base false) s (except i j)) :
    ∃ f : (I → K) →ₗ[K] K, distinctTest (f ∘ s) := by
  by_cases hm : ∃ a b, triple a ∧ triple b ∧ a ≠ b ∧ s a = s b
  · obtain ⟨a,b,ha,hb,hab,heq⟩ := hm
    obtain ⟨c,hc'⟩ := third a b ha hb hab
    obtain ⟨D,x,y,hD,hpin⟩ := pin_core s hc K
    obtain ⟨f,hf⟩ := project (base false) s [triple,D,except c x,except c y]
      (by simp [ht,hD,he]) hk
    have hft := hf triple (by simp)
    obtain ⟨hfc,hor⟩ := hpin f (hf D (by simp))
    refine ⟨f,hft,hfc,?_⟩
    intro i j hi hj H
    by_cases h : i = c
    · have hxy := hor i j hi hj H
      exact hf (except i j) (by rcases hxy with e|e <;> simp [h,e]) H
    obtain ⟨w,hw⟩ := H
    apply hft
    refine ⟨w,fun e he' => ?_⟩
    have nj : e ≠ j := by rintro rfl; exact disj e he' hj
    by_cases hi' : e = i
    · subst e
      obtain ⟨h₁,h₂⟩ := twin a b ha hb
      have na : a ≠ j := by rintro rfl; exact disj a ha hj
      have nb : b ≠ j := by rintro rfl; exact disj b hb hj
      rcases hc' i hi h with rfl|rfl
      · rw [h₁,h₂,Function.comp_apply,heq]
        exact hw b ⟨Ne.symm hab,nb⟩
      · rw [← h₁,← h₂,Function.comp_apply,← heq]
        exact hw a ⟨hab,na⟩
    · exact hw e ⟨hi',nj⟩
  · have hn (a b : Edge) (ha : triple a) (hb : triple b) (h : a ≠ b) :=
      pair_nonflat s (twin a b ha hb) (fun e => hm ⟨a,b,ha,hb,h,e⟩)
    let L := [core,pair 10 15,pair 10 20,pair 15 20]
    obtain ⟨f,hf⟩ := project (base false) s L (by
      simp only [L,List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl|rfl|rfl)
      · exact hc
      all_goals exact hn _ _ (by decide) (by decide) (by decide)) hk
    refine ⟨f,?_,hf core (by simp [L]),?_⟩
    · rintro ⟨w,hw⟩
      exact hf (pair 10 15) (by simp [L]) ⟨w,fun e he =>
        hw e (by rcases he with rfl|rfl <;> decide)⟩
    · rintro i j hi hj ⟨w,hw⟩
      have nj := fun e (he : triple e) => (show e ≠ j from fun h => disj e he (h.symm ▸ hj))
      have hp (a b : Edge) (ha : triple a) (hb : triple b) (ai : a ≠ i) (bi : b ≠ i)
          (hl : pair a b ∈ L) : False := by
        apply hf _ hl
        refine ⟨w,fun e he => hw e ?_⟩
        rcases he with rfl|rfl
        · exact ⟨ai,nj _ ha⟩
        · exact ⟨bi,nj _ hb⟩
      rcases hi with rfl|rfl|rfl
      · exact hp 15 20 (by decide) (by decide) (by decide) (by decide) (by simp [L])
      · exact hp 10 20 (by decide) (by decide) (by decide) (by decide) (by simp [L])
      · exact hp 10 15 (by decide) (by decide) (by decide) (by decide) (by simp [L])

/-- Exactly the residual scalar tasks. For the other three primes
only the common triple and the complementary core need be tested.
The hypothesis here is weaker than connectivity of the quotient. -/
def scalar (r : Bool) (t : Edge → K) :=
  if Fintype.card K = 5 then
    if r then ∀ v, ¬Flat (base true) t (spoke v) else distinctTest t
  else ¬Flat (base r) t triple ∧ ¬Flat (base r) t core

theorem sufficient [Fintype I] [DecidableEq I] [DecidableEq K] (r : Bool) (s : Edge → I → K)
    (h : (lift (base r) s).Connected 5) :
    ∃ f : (I → K) →ₗ[K] K, scalar r (f ∘ s) := by
  have ht := triple_nonflat r s h
  have hc := core_nonflat r s h
  by_cases hk : Fintype.card K = 5
  · cases r
    · simpa [scalar,hk] using
        distinct_projection (by omega : 4 ≤ Fintype.card K) s ht hc (large false s h)
    · let L := [spoke 0,spoke 1,spoke 2,spoke 3,spoke 4]
      obtain ⟨f,hf⟩ := project (base true) s L (by
        intro D hD
        simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hD
        rcases hD with rfl|rfl|rfl|rfl|rfl <;> exact spoke_nonflat _ h _)
        (by rw [hk]; exact Nat.le_refl 5)
      refine ⟨f,?_⟩
      simp only [scalar,hk,↓reduceIte]
      intro v
      have h5 := (show ∀ x : Fin 5, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 by decide) v
      exact hf _ (by rcases h5 with rfl|rfl|rfl|rfl|rfl <;> simp [L])
  · obtain ⟨f,hf⟩ := project (base r) s [triple,core]
      (by simp [ht,hc]) (Fintype.one_lt_card)
    refine ⟨f,?_⟩
    simp only [scalar,hk,↓reduceIte]
    exact ⟨hf triple (by simp),hf core (by simp)⟩

theorem reduce [DecidableEq K] [Fintype I] [DecidableEq I] (r : Bool)
    (test : ∀ t : Edge → K, scalar r t → (lift (base r) t).Colorable)
    (s : Edge → I → K) (h : (lift (base r) s).Connected 5) :
    (lift (base r) s).Colorable := by
  obtain ⟨f,hf⟩ := sufficient r s h
  exact pullback _ _ f.toAddMonoidHom (test _ hf)

end FiveRegular.Voltage
