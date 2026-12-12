import Conjectures.YiboGaoWeylConvexBalance.LongBraid
import Conjectures.YiboGaoWeylConvexBalance.Census

/-! # Verified search with one multiple bond -/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

namespace Bond

noncomputable section

open Ideals

/-- The non-simple bonds can produce one extra transitive dependency
on a four-point template. Record all its possible positions. -/
private def extra : List (List (Fin 4)) :=
  [[2,1,2,0],[1,2,3,1],[3,1,2,1],[2,0,1,2]]

private instance {m : ℕ} (E : Edges (Fin m)) (I : Fin m → Bool) : Decidable (Closed E I) := by
  unfold Closed; infer_instance

private lemma extra_sound {a : List (Fin 4)} (ha : a ∈ extra) :
    TemplateUnion (heap CoxeterMatrix.F₄ a) := by
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · refine TemplateUnion.rename (E := p₄)
      ⟨(((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 0 1)),?_⟩ .four
    decide +kernel
  · refine TemplateUnion.rename (E := p₄)
      ⟨(((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans (Equiv.swap 0 1)),?_⟩ .four
    decide +kernel
  · refine TemplateUnion.rename (E := dual p₄) ⟨Equiv.refl _,?_⟩ (.reverse .four)
    decide +kernel
  · refine TemplateUnion.rename (E := dual p₄) ⟨Equiv.refl _,?_⟩ (.reverse .four)
    decide +kernel

def accepted (M : CoxeterMatrix (Fin n)) (a : Word n) : Bool :=
  keyMatch M a || extra.any fun b => matrixKey (heap CoxeterMatrix.F₄ b) == matrixKey (heap M a)

lemma accepted_sound {a : Word n} (h : accepted M a) : TemplateUnion (heap M a) := by
  simp only [accepted,Bool.or_eq_true] at h
  rcases h with p|p
  · exact matches_sound p
  obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp p
  exact TemplateUnion.rename (same_key (eq_of_beq eq)) (extra_sound hb)

variable (b : Bond M) (d : Masks n)

/-- A node contributes a large sentinel instead of 1 in case of
depth exhaustion or failure of the ideal test. -/
def scan : ℕ → ℕ → ℕ → Word n → ℕ
  | 0,_,_,_ => 1000000
  | k+1,z,o,a =>
    if d.possible a && !accepted M a then 1000000 else
      1 + ((List.finRange n).map fun i =>
        if d.allow z o i && !b.braid i a then
          scan k (d.nextZ z i) (d.nextO z o i) (i::a)
        else 0).sum

lemma valid_node {k z o : ℕ} {a : Word n}
    (lt : b.scan d k z o a < 1000000) (p : d.possible a) :
    TemplateUnion (heap M a) := by
  apply accepted_sound
  cases k with
  | zero => simp [scan] at lt
  | succ k =>
    rw [scan] at lt
    by_contra e
    rw [Bool.not_eq_true] at e
    simp [e,p] at lt

lemma scan_pass {a : Word n} (cl : b.clean a) {k : ℕ} (lt : b.scan d k 0 0 [] < 1000000)
    (u : Word n) (pass : d.pass 0 0 (a.reverse ++ u)) :
    ∃ m z o, b.scan d m z o a < 1000000 ∧ d.pass z o u := by
  induction a generalizing u with
  | nil => exact ⟨k,0,0,lt,pass⟩
  | cons i a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at pass
    obtain ⟨m,z,o,bound,state⟩ := ih cl.1 (i::u) pass
    cases m with
    | zero => simp [scan] at bound
    | succ m =>
      obtain ⟨allowed,tail⟩ := state
      refine ⟨m,d.nextZ z i,d.nextO z o i,?_,tail⟩
      rw [scan] at bound
      split at bound
      · omega
      refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (Nat.le_add_left ..) bound)
      apply List.single_le_sum (by simp)
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,by simp [allowed,cl.2]⟩

theorem classify (ok : d.Correct M) {k : ℕ} (lt : b.scan d k 0 0 [] < 1000000)
    {a : Word n} (ra : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a)) :
    BalanceThird cs (Below cs (cs.wordProd a)) ↔ TemplateUnion (heap M a) := by
  refine ⟨fun h => ?_,template_interval cs ra fc⟩
  obtain ⟨u,ru,eu,can⟩ := canonical_word cs (cs.wordProd a)
  have fcu : FullyCommutative cs (cs.wordProd u) := by rw [eu]; exact fc
  have pass := Masks.accept ok can (safe_of_fc cs [] ru fcu)
  obtain ⟨m,z,o,sm,_⟩ := b.scan_pass d (b.clean_of_fc cs [] ru fcu) lt []
    (by simpa using pass)
  have iso := same_heap cs ru eu ra rfl fc
  have third := iso.oneThird_iff.mpr ((interval_oneThird_iff cs ra fc).mp h)
  exact .rename iso (b.valid_node d sm (Masks.possible_of_third ok third))

end
end Bond

end YiboGaoWeylConvexBalance.Automaton
