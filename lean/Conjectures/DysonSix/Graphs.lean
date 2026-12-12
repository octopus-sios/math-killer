import Conjectures.DysonSix.Incidence
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
## From local inequalities on eight labels to induced regular subgraphs

The local checker only needs one representative of an isomorphism class.
Root and tail are ordered separately, with the order immaterial by symmetry.
-/

namespace DysonSix

open Finset
open scoped Classical
noncomputable section

variable {V W I : Type*}

abbrev Pattern := Fin 4 ⊕ Fin 2
abbrev Forms (I : Type*) := SimpleGraph Pattern → I → ℤ

def Symmetric (f : Forms I) : Prop :=
  ∀ (H : SimpleGraph Pattern) (p : Equiv.Perm (Fin 4)) (q : Equiv.Perm (Fin 2)),
    f (H.comap (Sum.map p q)) = f H

def values (f : Forms I) (G : SimpleGraph V) (R P : Finset V) : I → ℤ :=
  if h : R.card = 4 ∧ P.card = 2 then
    f (G.comap (Sum.elim (fun i => ((equivFinOfCardEq h.1).symm i).val)
        (fun j => ((equivFinOfCardEq h.2).symm j).val)))
  else 0

def span {n : ℕ} (a : Fin n ↪ V) := univ.map a

theorem labelling (R : Finset V) {n : ℕ} (h : R.card = n) :
    ∃ a : Fin n ↪ V, span a = R := by
  refine ⟨(equivFinOfCardEq h).symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext x
  simp only [span, mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
  exact ⟨by rintro ⟨i,rfl⟩; exact Subtype.property _, fun hx =>
    ⟨equivFinOfCardEq h ⟨x,hx⟩, by simp⟩⟩

private theorem reorder {n : ℕ} (a : Fin n ↪ V) (h : (span a).card = n) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, ((equivFinOfCardEq h).symm (p i)).val = a i := by
  let e := equivFinOfCardEq h
  let b : Fin n → span a := fun i => ⟨a i, mem_map.mpr ⟨i, mem_univ _,rfl⟩⟩
  have bi : Function.Injective b := fun _ _ he => a.injective (congrArg Subtype.val he)
  let p := Equiv.ofBijective (e ∘ b) (Finite.injective_iff_bijective.mp (e.injective.comp bi))
  exact ⟨p, fun i => by change (e.symm (e (b i))).val = a i; rw [e.symm_apply_apply]⟩

theorem values_span {f : Forms I} (hf : Symmetric f) (G : SimpleGraph V)
    (a : Fin 4 ↪ V) (b : Fin 2 ↪ V) :
    values f G (span a) (span b) = f (G.comap (Sum.elim a b)) := by
  have ha : (span a).card = 4 := by simp [span]
  have hb : (span b).card = 2 := by simp [span]
  obtain ⟨p, hp⟩ := reorder a ha
  obtain ⟨q, hq⟩ := reorder b hb
  unfold values
  rw [dite_eq_left ⟨ha,hb⟩]
  rw [← hf _ p q]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [SimpleGraph.comap_adj, hp, hq]

theorem values_map {f : Forms I} (hf : Symmetric f) (G : SimpleGraph V)
    (e : W ↪ V) (R P : Finset W) (hr : R.card = 4) (hp : P.card = 2) :
    values f G (R.map e) (P.map e) = values f (G.comap e) R P := by
  obtain ⟨a,rfl⟩ := labelling R hr
  obtain ⟨b,rfl⟩ := labelling P hp
  rw [show (span a).map e = span (a.trans e) from map_map _ _ _,
    show (span b).map e = span (b.trans e) from map_map _ _ _,
    values_span hf, values_span hf]
  congr 1
  ext i j
  cases i <;> cases j <;> rfl

variable [Fintype I]

def points (f : Forms I) (G : SimpleGraph V) (S : Finset V) :=
  score (gram (values f G)) S

theorem points_map {f : Forms I} (hf : Symmetric f) (G : SimpleGraph V)
    (e : W ↪ V) (S : Finset W) :
    points f G (S.map e) = points f (G.comap e) S := by
  unfold points score
  rw [powersetCard_map, sum_map]
  apply sum_congr rfl
  intro R hr
  change (∑ P ∈ (S.map e \ R.map e).powersetCard 2, ∑ Q ∈ (S.map e \ R.map e).powersetCard 2,
    weight P Q * gram (values f G) (R.map e) P Q) = _
  rw [← map_sdiff, powersetCard_map, sum_map]
  apply sum_congr rfl
  intro P hp
  rw [sum_map]
  apply sum_congr rfl
  intro Q hq
  change weight (P.map e) (Q.map e) * gram (values f G) (R.map e) (P.map e) (Q.map e) = _
  simp only [weight, ← map_inter, card_map, gram, values_map hf G e R P
    (mem_powersetCard.mp hr).2 (mem_powersetCard.mp hp).2, values_map hf G e R Q
    (mem_powersetCard.mp hr).2 (mem_powersetCard.mp hq).2]

/-- A direct witness on six distinct vertices. -/
def Six (G : SimpleGraph V) : Prop :=
  ∃ (a : Fin 6 ↪ V) (d : ℕ), ∀ i, (univ.filter fun j => G.Adj (a i) (a j)).card = d

theorem Six.map {G : SimpleGraph V} (e : W ↪ V) (h : Six (G.comap e)) : Six G := by
  obtain ⟨a, d, h⟩ := h
  refine ⟨a.trans e, d, fun i => ?_⟩
  simpa [SimpleGraph.comap_adj] using h i

def Conclusion (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, S.card = 6 ∧ ∃ d : ℕ, (G.induce (↑S : Set V)).IsRegularOfDegree d

theorem Six.induced {G : SimpleGraph V} (h : Six G) : Conclusion G := by
  obtain ⟨a, d, h⟩ := h
  refine ⟨span a, by simp [span], d, ?_⟩
  intro v
  obtain ⟨i, _, hi⟩ := mem_map.mp v.property
  let b : Fin 6 ↪ (↑(span a) : Set V) :=
    ⟨fun j => ⟨a j, mem_map.mpr ⟨j, mem_univ _, rfl⟩⟩,
      fun _ _ he => a.injective (congrArg Subtype.val he)⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← h i]
  symm
  refine card_bij (fun j _ => b j) ?_ ?_ ?_
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, ← hi]
    exact (mem_filter.mp hj).2
  · intro j _ k _ he
    exact b.injective he
  · intro u hu
    obtain ⟨j, _, hj⟩ := mem_map.mp u.property
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hu
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, by rw [hi, hj]; exact hu⟩, Subtype.ext hj⟩

/-- All symmetry and incidence reductions, leaving a finite obligation on
eight labels. No graph larger than eight labels occurs in the hypotheses. -/
theorem of_local (f : Forms I) (hf : Symmetric f)
    (check : ∀ H : SimpleGraph (Fin 8), 0 ≤ points f H univ → Six H)
    [Fintype V] (G : SimpleGraph V) (n : Fintype.card V = 47) : Conclusion G := by
  obtain ⟨U, hu, h⟩ := exists_nonneg (values f G) univ (by simpa)
  obtain ⟨e, rfl⟩ := labelling U (mem_powersetCard.mp hu).2
  change 0 ≤ points f G (univ.map e) at h
  rw [points_map hf] at h
  exact ((check _ h).map e).induced

end
end DysonSix
