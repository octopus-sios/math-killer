import Conjectures.Sheehan.Trace

/-!
# Exact uncapped profiles

A table is presented by its action on arbitrary natural-valued test
functions (equivalently, test it on singleton indicators to recover its
entries). All formulas below use ordinary sums; no saturation, quotient
by permutations or pruning by domination is needed for their correctness.
-/

namespace Sheehan
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {G H L R : Edges V} {B C : Finset V}

def Fits (G H : Edges V) : Prop :=
  ∀ x, deg H x ≤ 2 ∧ deg G x ≤ deg H x + 2

def Done (G : Edges V) (B : Finset V) : Prop :=
  ∀ x ∉ B, deg G x = 0 ∨ deg G x = 4

def pieces (G : Edges V) := G.powerset.filter (Fits G)

@[simp] lemma mem_pieces : H ∈ pieces G ↔ H ⊆ G ∧ Fits G H := by simp [pieces]

abbrev Profile (V : Type) := (Sig V → ℕ) → ℕ

def table (G : Edges V) (B : Finset V) : Profile V :=
  fun f => ∑ H ∈ pieces G, f (sig H B)

/-- Degree test on boundary entries. -/
def legal (d a : V → ℕ) : Prop := ∀ x, a x ≤ 2 ∧ d x ≤ a x + 2

def merge (d : V → ℕ) (p q : Profile V) : Profile V :=
  fun f => p (fun a => q (fun b => if legal d (a.d + b.d) then f (fuse a b) else 0))

def trim (C : Finset V) (d : V → ℕ) := fun x => if x ∈ C then d x else 0

def rebag (C : Finset V) (p : Profile V) : Profile V :=
  fun f => p (fun a => f ⟨trim C a.d,a.tests⟩)

lemma face_move (h : ∀ x ∈ C, x ∉ B → deg G x = 0) : face G C = trim C (face G B) := by
  funext x
  simp only [face,trim]
  split_ifs <;> grind

lemma table_move (h : ∀ x ∈ C, x ∉ B → deg G x = 0) : table G C = rebag C (table G B) := by
  funext f
  unfold table rebag
  apply sum_congr rfl
  intro H hh
  have eq : face H C = trim C (face H B) := face_move fun x hx n =>
    Nat.eq_zero_of_le_zero ((deg_le_of_subset (mem_pieces.mp hh).1 x).trans (h x hx n).le)
  simp [sig,eq]

private lemma ends (h : Done G B) (hH : H ∈ pieces G) (x : V)
    (hx : deg H x = 1) : x ∈ B := by
  by_contra n
  obtain ⟨s,f⟩ := mem_pieces.mp hH
  have := f x
  have := deg_le_of_subset s x
  rcases h x n with e|e <;> omega

private lemma split_fit (hd : Disjoint G H) (hl : L ⊆ G) (hr : R ⊆ H)
    (hf : Fits (G ∪ H) (L ∪ R)) : Fits G L := by
  intro x
  have hp := hf x
  rw [deg_union hd,deg_union (hd.mono hl hr)] at hp
  have := deg_le_of_subset hr x
  omega

private lemma fit_union (hd : Disjoint G H)
    (sep : ∀ x ∉ B, deg G x = 0 ∨ deg H x = 0)
    (hl : L ∈ pieces G) (hr : R ∈ pieces H) :
    Fits (G ∪ H) (L ∪ R) ↔ legal (face G B + face H B) (face L B + face R B) := by
  obtain ⟨sl,fl⟩ := mem_pieces.mp hl
  obtain ⟨sr,fr⟩ := mem_pieces.mp hr
  unfold Fits legal
  apply forall_congr'
  intro x
  rw [deg_union hd,deg_union (hd.mono sl sr)]
  have l := fl x
  have r := fr x
  have lp := deg_le_of_subset sl x
  have rp := deg_le_of_subset sr x
  by_cases hx : x ∈ B
  · simp [face,hx]
  · have := sep x hx
    simp [face,hx]; omega

private lemma sum_splits {A : Type} {s t : Finset A} [DecidableEq A]
    (hd : Disjoint s t) (p : Finset A → Prop) (q r : Finset A → Prop)
    (h : ∀ a ⊆ s, ∀ b ⊆ t, p (a ∪ b) → q a ∧ r b) (f : Finset A → ℕ) :
    ∑ c ∈ (s ∪ t).powerset.filter p, f c =
    ∑ a ∈ s.powerset.filter q, ∑ b ∈ t.powerset.filter r, if p (a ∪ b) then f (a ∪ b) else 0 := by
  rw [← sum_product (f := fun z : Finset A × Finset A => if p (z.1 ∪ z.2) then f (z.1 ∪ z.2) else 0)]
  rw [← sum_filter]
  symm
  apply sum_bij (fun z _ => z.1 ∪ z.2)
  · rintro ⟨a,b⟩ hz
    simp only [mem_filter,mem_product,mem_powerset] at hz ⊢
    exact ⟨union_subset_union hz.1.1.1 hz.1.2.1,hz.2⟩
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    simp only [mem_filter,mem_product,mem_powerset,Prod.mk.injEq] at hab hcd eq ⊢
    simp only [disjoint_left,subset_iff] at hd hab hcd
    have ee : ∀ x, x ∈ a ∨ x ∈ b ↔ x ∈ c ∨ x ∈ d := by
      intro x; simpa using (show x ∈ a ∪ b ↔ x ∈ c ∪ d by rw [eq])
    constructor <;> ext x <;> grind
  · intro c hc
    obtain ⟨hs,hp⟩ := mem_filter.mp hc
    have sub := mem_powerset.mp hs
    have eq : c ∩ s ∪ c ∩ t = c := by
      ext x
      simp only [mem_union,mem_inter]
      have h' : x ∈ c → x ∈ s ∨ x ∈ t := fun hx => mem_union.mp (sub hx)
      tauto
    obtain ⟨hq,hr⟩ := h (c ∩ s) inter_subset_right (c ∩ t) inter_subset_right (by rwa [eq])
    exact ⟨(c ∩ s,c ∩ t),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,hq⟩,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,hr⟩⟩,by simpa only [eq] using hp⟩,eq⟩
  · exact fun _ _ => rfl

theorem table_union (hd : Disjoint G H) (h : Done (G ∪ H) B)
    (sep : ∀ x ∉ B, deg G x = 0 ∨ deg H x = 0) :
    table (G ∪ H) B = merge (face G B + face H B) (table G B) (table H B) := by
  funext f
  have sp : ∀ L ⊆ G, ∀ R ⊆ H, Fits (G ∪ H) (L ∪ R) → Fits G L ∧ Fits H R := by
    intro L sl R sr hf
    exact ⟨split_fit hd sl sr hf,split_fit hd.symm sr sl (by rwa [union_comm H,union_comm R])⟩
  unfold table merge pieces
  rw [sum_splits hd _ _ _ sp]
  apply sum_congr rfl
  intro L hl
  apply sum_congr rfl
  intro R hr
  change _ = if legal _ (face L B + face R B) then _ else _
  rw [← fit_union hd sep hl hr]
  split
  · rename_i hf
    have sub := union_subset_union (mem_pieces.mp hl).1 (mem_pieces.mp hr).1
    have dis := hd.mono (mem_pieces.mp hl).1 (mem_pieces.mp hr).1
    have e := ends h (mem_pieces.mpr ⟨sub,hf⟩)
    rw [sig_union dis _ e]
    intro x h1 h2
    have ht := (hf x).1
    rw [deg_union dis] at ht
    omega
  · rfl

end
end Sheehan
