import Mathlib.Tactic.FinCases
import Conjectures.YiboGaoWeylConvexBalance.HeapInterval
import Conjectures.YiboGaoWeylConvexBalance.Components

/-! # The orientation issue in Question 3.10

We check the inverse Figure 2 word in the presented D₄ system. A small
permutation representation is used only in the forward direction:
equal words act equally. There is no faithfulness requirement.
-/

namespace YiboGaoWeylConvexBalance.DualExample

open Cuts Ideals


/-- The diagram in Figure 2, zero-based. Only the central vertex 1
is adjacent to the other three. In the pinned Mathlib version the
formula for `CoxeterMatrix.D 4` would also join the two prongs. -/
def D : CoxeterMatrix (Fin 4) where
  M := !![1,3,2,2; 3,1,3,3; 2,3,1,2; 2,3,2,1]
  off_diagonal := by intro i j; fin_cases i <;> fin_cases j <;> decide

def word : List (Fin 4) := [0,2,1,3]

private def swapWord : List (Fin 4) := [2,0,1,3]

private def move : Fin 4 → Function.End (Fin 8) :=
  ![![1,0,2,3,5,4,6,7], ![0,2,1,3,4,6,5,7],
    ![0,1,3,2,4,5,7,6], ![0,1,7,6,4,5,3,2]]

private theorem relations : D.IsLiftable move := by
  have point : ∀ i j x, ((move i * move j)^D i j) x = x := by decide +kernel
  intro i j
  funext x
  exact point i j x

private def probe : List (Fin 4) → Fin 8 → Fin 8
  | [], x => x
  | i::a, x => move i (probe a x)

private def candidates : ℕ → List (List (Fin 4))
  | 0 => [[]]
  | n+1 => [] :: (candidates n).flatMap (fun l => [0,1,2,3].map (· :: l))

private lemma candidate (a : List (Fin 4)) {n : ℕ} (h : a.length ≤ n) :
    a ∈ candidates n := by
  induction n generalizing a with
  | zero =>
    have : a = [] := by simpa using h
    simp [candidates,this]
  | succ n ih =>
    cases a with
    | nil => exact .head _
    | cons i a =>
      have all : ∀ i : Fin 4, i ∈ [0,1,2,3] := by decide
      have le : a.length ≤ n := by simpa using h
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,ih a le,
        List.mem_map.mpr ⟨i,all i,rfl⟩⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem check : (candidates 4).all (fun a =>
    decide ((∀ x, probe a x = probe word x) → a = word ∨ a = swapWord)) := by
  decide +kernel

variable {W : Type} [Group W] (sys : CoxeterSystem D W)

private lemma image_probe (a : List (Fin 4)) (x : Fin 8) :
    (sys.lift ⟨move,relations⟩) (sys.wordProd a) x = probe a x := by
  induction a with
  | nil => rw [sys.wordProd_nil,map_one]; rfl
  | cons i a ih =>
    rw [sys.wordProd_cons,map_mul,sys.lift_apply_simple]
    change move i ((sys.lift ⟨move,relations⟩) (sys.wordProd a) x) = _
    rw [ih]; rfl

lemma alternatives (a : List (Fin 4)) (h : sys.IsReduced a)
    (e : sys.wordProd a = sys.wordProd word) : a = word ∨ a = swapWord := by
  have le : a.length ≤ 4 := by rw [← h.eq,e]; exact sys.length_wordProd_le word
  refine (of_decide_eq_true (List.all_eq_true.mp check _ (candidate a le))) ?_
  intro x
  rw [← image_probe sys,← image_probe sys,e]

theorem reduced : sys.IsReduced word := by
  obtain ⟨a,ra,eq⟩ := sys.exists_isReduced (sys.wordProd word)
  rw [CoxeterSystem.IsReduced,eq,ra.eq]
  rcases alternatives sys a ra eq.symm with rfl|rfl <;> rfl

theorem fc : FullyCommutative sys (sys.wordProd word) := by
  intro a b ha hb ea eb
  rcases alternatives sys a ha ea with rfl|rfl <;>
    rcases alternatives sys b hb eb with rfl|rfl
  · exact .refl _
  · exact .swap _ _ _ rfl
  · exact .swap _ _ _ rfl
  · exact .refl _

theorem shape : SameHeap (dual p₄) (heap D word) := by
  apply Path.same_of_edges (Equiv.refl (Fin 4))
  decide +kernel

theorem equality : BalanceThird sys (Below sys (sys.wordProd word)) :=
  template_interval sys (reduced sys) (fc sys) (.rename shape (.reverse .four))


/-- The literal list in the question, *without* closing under duality. -/
inductive Figures : {X : Type} → Edges X → Prop where
  | two : Figures p₂
  | four : Figures p₄
  | seven : Figures p₇
  | union {X Y : Type} {E : Edges X} {G : Edges Y} :
      Figures E → Figures G → Figures (Ideals.union E G)
  | iso {X Y : Type} {E : Edges X} {G : Edges Y} :
      SameHeap E G → Figures E → Figures G

def HasBottom {X : Type} (E : Edges X) :=
  ∃ x, ∀ I : Ideal E, ∀ y, I.val y = true → I.val x = true

private lemma literal_size {X : Type} {E : Edges X} (h : Figures E) :
    Nonempty X ∧ (HasBottom E → Nat.card X = 2) := by
  induction h with
  | two => exact ⟨inferInstance,by simp⟩
  | four =>
    have no : ¬ HasBottom p₄ := by unfold HasBottom; decide +kernel
    exact ⟨inferInstance,fun h => False.elim (no h)⟩
  | seven =>
    have no : ¬ HasBottom p₇ := by unfold HasBottom; decide +kernel
    exact ⟨inferInstance,fun h => False.elim (no h)⟩
  | @union X Y E G _ _ ih jh =>
    obtain ⟨x⟩ := ih.1
    obtain ⟨y⟩ := jh.1
    refine ⟨⟨.inl x⟩,?_⟩
    rintro ⟨b,hb⟩
    let piece (p : Bool) : Ideal (Ideals.union E G) :=
      ⟨Sum.elim (fun _ => p) (fun _ => !p),by
        intro a c h; cases a <;> cases c <;> first | contradiction | exact id⟩
    cases b with
    | inl z =>
      have := hb (piece false) (.inr y) rfl
      contradiction
    | inr z =>
      have := hb (piece true) (.inl x) rfl
      contradiction
  | @iso X Y E G iso _ ih =>
    obtain ⟨e,good⟩ := iso
    refine ⟨ih.1.map e,?_⟩
    rintro ⟨b,hb⟩
    rw [← Nat.card_congr e]
    apply ih.2
    refine ⟨e.symm b,fun I y hy => ?_⟩
    let J := (isoIdeals e good).symm I
    have hJ : J.val (e y) = true := by
      change I.val (e.symm (e y)) = true
      simpa using hy
    exact hb J (e y) hJ

theorem not_literal : ¬Figures (heap D word) := by
  have bottom : HasBottom (heap D word) := by unfold HasBottom; decide +kernel
  intro h
  have eq := (literal_size h).2 bottom
  simp [word] at eq

end YiboGaoWeylConvexBalance.DualExample
