import Conjectures.Sheehan.Cover

/-!
# Discarding non-extendible components

A trace may witness a hidden red component (no red ends). If there
are blue edges too, or if a vertex is unused, such an entry cannot lead
to a tour. Singleton profiles supported at these dead entries can be
added to a library for free.
-/

namespace Sheehan
noncomputable section
open scoped Classical
open Finset

variable {V : Type} [DecidableEq V] {B C : Finset V} {s t : Sig V} {p q : Profile V}

def Blue (s : Sig V) : Prop :=
  ∃ b : Prop, s.tests (fun _ => false) False b ∧ (¬b → ∀ x, s.d x = 0)

def Dead (B : Finset V) (s : Sig V) : Prop :=
  ∃ b : Prop, s.tests (fun _ => false) True b ∧ (¬b → ∃ x ∈ B, s.d x = 0)

def project (B : Finset V) (s : Sig V) : Sig V := ⟨trim B s.d,s.tests⟩

omit [DecidableEq V] in
lemma Blue.fuse_ok (a : Blue s) (b : Blue t) : Blue (fuse s t) := by
  obtain ⟨u,hu,zu⟩ := a
  obtain ⟨v,hv,zv⟩ := b
  refine ⟨u ∨ v,⟨fun _ => false,False,u,False,v,hu,hv,fun _ _ => rfl,by simp,Iff.rfl⟩,?_⟩
  intro n x
  simp [fuse,zu (fun h => n (.inl h)),zv (fun h => n (.inr h))]

lemma Blue.project_ok (a : Blue s) (B : Finset V) : Blue (project B s) := by
  obtain ⟨u,hu,zu⟩ := a
  exact ⟨u,hu,fun n x => by simp [project,trim,zu n]⟩

omit [DecidableEq V] in
lemma Dead.left (a : Dead B s) (b : Blue t) : Dead B (fuse s t) := by
  obtain ⟨u,hu,zu⟩ := a
  obtain ⟨v,hv,zv⟩ := b
  refine ⟨u ∨ v,⟨fun _ => false,True,u,False,v,hu,hv,fun _ _ => rfl,by simp,Iff.rfl⟩,?_⟩
  intro n
  obtain ⟨x,hx,zx⟩ := zu (fun h => n (.inl h))
  exact ⟨x,hx,by simp [fuse,zx,zv (fun h => n (.inr h))]⟩

omit [DecidableEq V] in
lemma Dead.right (a : Blue s) (b : Dead B t) : Dead B (fuse s t) := by
  obtain ⟨u,hu,zu⟩ := a
  obtain ⟨v,hv,zv⟩ := b
  refine ⟨u ∨ v,⟨fun _ => false,False,u,True,v,hu,hv,fun _ _ => rfl,by simp,Iff.rfl⟩,?_⟩
  intro n
  obtain ⟨x,hx,zx⟩ := zv (fun h => n (.inr h))
  exact ⟨x,hx,by simp [fuse,zx,zu (fun h => n (.inl h))]⟩

lemma Dead.forget {x : V} (a : Dead (insert x C) s) (h : C ⊆ B) (hx : s.d x ≠ 0) :
    Dead B (project B s) := by
  obtain ⟨u,hu,zu⟩ := a
  refine ⟨u,hu,fun n => ?_⟩
  obtain ⟨y,hy,zy⟩ := zu n
  have yb : y ∈ B := h ((mem_insert.mp hy).resolve_left (by grind))
  exact ⟨y,yb,by simp [project,trim,yb,zy]⟩

omit [DecidableEq V] in
lemma Dead.zero (a : Dead B s) {n : ℕ} (hn : 0 < n) : demand B n s = 0 := by
  obtain ⟨u,hu,zu⟩ := a
  unfold demand
  split
  · rename_i h
    by_cases h' : u
    · rw [propext (iff_true_intro h')] at hu
      exact (h.1 _ hu).elim
    obtain ⟨x,hx,zx⟩ := zu h'
    exact (hn.ne' ((h.2 x hx).symm.trans zx)).elim
  · rfl

/-- Pick a single positive summand, with a bound valid for *all* tests. -/
def Supports (P : Sig V → Prop) (p : Profile V) : Prop :=
  ∀ f, 0 < p f → ∃ a, P a ∧ 0 < f a ∧ ∀ g, g a ≤ p g

lemma Supports.table_ok (G : Edges V) (B : Finset V) : Supports Blue (table G B) := by
  intro f h
  have ex : ∃ a ∈ pieces G, 0 < f (sig a B) := by
    by_contra! h'
    have hz : table G B f = 0 := sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (h' a ha)
    omega
  obtain ⟨a,ha,pa⟩ := ex
  refine ⟨sig a B,?_,pa,fun g =>
    single_le_sum (f := fun a => g (sig a B)) (fun _ _ => Nat.zero_le _) ha⟩
  refine ⟨Seen a (fun _ => false) false,⟨fun _ => false,fun _ _ _ _ _ _ => rfl,
    fun _ _ => rfl,by simp [Seen],Iff.rfl⟩,?_⟩
  intro n x
  have eq : deg a x = 0 := Nat.eq_zero_of_not_pos fun p => n ⟨x,p,rfl⟩
  simp [sig,face,eq]

variable {P Q W : Sig V → Prop}

omit [DecidableEq V] in
lemma Supports.merge_ok (hp : Supports P p) (hq : Supports Q q) {d : V → ℕ}
    (h : ∀ a b, P a → Q b → legal d (a.d + b.d) → W (fuse a b)) :
    Supports W (merge d p q) := by
  intro f hf
  unfold merge at hf
  obtain ⟨a,ha,pa,la⟩ := hp _ hf
  obtain ⟨b,hb,pb,lb⟩ := hq _ pa
  split at pb
  · rename_i ok
    refine ⟨_,h a b ha hb ok,pb,fun g => ?_⟩
    unfold merge
    apply le_trans _ (la _)
    apply le_trans _ (lb _)
    simp [ok]
  · omega

lemma Supports.project_ok (hp : Supports P p)
    (h : ∀ a, P a → W (project B a)) : Supports W (rebag B p) := by
  intro f hf
  obtain ⟨a,ha,pa,la⟩ := hp _ hf
  refine ⟨_,h a ha,pa,fun g => ?_⟩
  exact la (fun a => g (project B a))

def screen (B : Finset V) (p : Profile V) : Profile V :=
  fun f => p (fun a => if Dead B a then 0 else f a)

def point (s : Sig V) : Profile V := fun f => f s

def extended (D : Library V) : Library V := fun B d p =>
  D B d p ∨ (B.card ≤ 5 ∧ (∀ x ∉ B, d x = 0) ∧ ∃ a, Blue a ∧ Dead B a ∧ p = point a)

omit [DecidableEq V] in
lemma screen_cover {D : Library V} {d : V → ℕ} (size : B.card ≤ 5)
    (support : ∀ x ∉ B, d x = 0)
    (h : Supports Blue p) (st : Stable p) (c : Covered (D B d) (screen B p)) :
    Covered (extended D B d) p := by
  intro f hf
  by_cases pos : 0 < screen B p f
  · have ext : Covered (extended D B d) (screen B p) := by
      intro g hg
      obtain ⟨r,hr,l⟩ := c g hg
      exact ⟨r,.inl hr,l⟩
    refine ext.trans pos ?_ hf
    intro g
    apply st
    intro a
    split <;> omega
  obtain ⟨a,ha,pa,la⟩ := h f hf.1
  have da : Dead B a := by
    by_contra na
    apply pos
    exact lt_of_lt_of_le (by simpa [na] using pa)
      (la (fun b => if Dead B b then 0 else f b))
  exact ⟨point a,.inr ⟨size,support,a,ha,da,rfl⟩,fun _ _ h => h a,
    fun _ h => ⟨a,h,fun _ i => i⟩,pa,fun g => (min_le_right ..).trans (la g)⟩

omit [DecidableEq V] in
lemma screen_dead (h : Supports (Dead B) p) (S : Profile V → Prop) : Covered S (screen B p) := by
  intro f hf
  obtain ⟨a,ha,pa,_⟩ := h _ hf.1
  simp [ha] at pa

end
end Sheehan
