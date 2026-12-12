import Conjectures.Sheehan.Root

/-!
# Reduction to closure under marked domination

Comparisons are on all nonnegative linear tests, truncated at six. We
can thus replace a child for a specific small contribution without first
computing the full parent profile. A representative does not itself need
to be reachable.
-/

namespace Sheehan
noncomputable section
open scoped Classical
open Finset

variable {V : Type} [DecidableEq V]

def SmallValue (a : ℕ) := 0 < a ∧ a < 6

def Below (q p : Profile V) := ∀ f, min 6 (q f) ≤ p f

def Stable (p : Profile V) := ∀ f g, (∀ a, min 6 (f a) ≤ g a) → min 6 (p f) ≤ p g

def Atomic (p : Profile V) := ∀ f, SmallValue (p f) →
  ∃ a, SmallValue (f a) ∧ ∀ g, 0 < g a → 0 < p g

lemma atomic_table (G : Edges V) (B : Finset V) : Atomic (table G B) := by
  intro f h
  unfold SmallValue table at h
  have ex : ∃ a ∈ pieces G, 0 < f (sig a B) := by
    by_contra! h'
    have hz : (∑ a ∈ pieces G, f (sig a B)) = 0 :=
      sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (h' a ha)
    omega
  obtain ⟨a,ha,pa⟩ := ex
  have ub (g : Sig V → ℕ) : g (sig a B) ≤ table G B g :=
    single_le_sum (f := fun a => g (sig a B)) (fun _ _ => Nat.zero_le _) ha
  exact ⟨_,⟨pa,lt_of_le_of_lt (ub f) h.2⟩,fun g hg => lt_of_lt_of_le hg (ub g)⟩

lemma stable_table (G : Edges V) (B : Finset V) : Stable (table G B) := by
  intro f g h
  unfold table
  generalize pieces G = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx]
    have := h (sig x B)
    omega

lemma stable_rebag {p : Profile V} (hp : Stable p) (B : Finset V) :
    Stable (rebag B p) := fun _ _ h => hp _ _ fun _ => h _

omit [DecidableEq V] in
lemma stable_merge {p q : Profile V} (hp : Stable p) (hq : Stable q) (d : V → ℕ) :
    Stable (merge d p q) := by
  intro f g h
  unfold merge
  apply hp
  intro a
  apply hq
  intro b
  split
  · exact h _
  · simp

lemma Generated.stable {B : Finset V} {d : V → ℕ} {p : Profile V} {k} (h : Generated k B d p) :
    Stable p := by
  induction h with
  | start => exact stable_table _ _
  | step _ _ _ _ _ _ _ _ i j =>
    exact stable_merge i (stable_rebag (stable_merge j (stable_table _ _) _) _) _

abbrev Library (V : Type) := Finset V → (V → ℕ) → Profile V → Prop

def Covered (S : Profile V → Prop) (p : Profile V) :=
  ∀ f, SmallValue (p f) → ∃ q, S q ∧ Stable q ∧ Atomic q ∧ 0 < q f ∧ Below q p

omit [DecidableEq V] in
lemma Covered.trans {S : Profile V → Prop} {p q : Profile V} {f : Sig V → ℕ}
    (h : Covered S q) (pos : 0 < q f) (lo : Below q p) (small : SmallValue (p f)) :
    ∃ r, S r ∧ Stable r ∧ Atomic r ∧ 0 < r f ∧ Below r p := by
  have sm : SmallValue (q f) := by
    have := lo f
    unfold SmallValue at *
    omega
  obtain ⟨r,hr,st,at',pr,lr⟩ := h f sm
  refine ⟨r,hr,st,at',pr,fun g => ?_⟩
  have hr' := lr g
  have hp' := lo g
  omega

def attach (B : Finset V) (d z : V → ℕ) (p q t : Profile V) :=
  merge d p (rebag B (merge z q t))

lemma cover_attach {B : Finset V} {d z : V → ℕ} {p q t : Profile V}
    {A D S : Profile V → Prop}
    (hp : Covered A p) (hq : Covered D q)
    (close : ∀ a b, A a → D b → Covered S (attach B d z a b t)) :
    Covered S (attach B d z p q t) := by
  intro f hf
  let L (f : Sig V → ℕ) (u : Sig V) (v : Sig V) :=
    if legal d (u.d + (trim B v.d)) then f (fuse u ⟨trim B v.d,v.tests⟩) else 0
  let F (f : Sig V → ℕ) (u v : Sig V) :=
    t (fun w => if legal z (v.d + w.d) then L f u (fuse v w) else 0)
  have eq (a b : Profile V) (g : Sig V → ℕ) :
      attach B d z a b t g = a (fun u => b (F g u)) := rfl
  rw [eq] at hf
  obtain ⟨a,ha,sa,atom,pa,la⟩ := hp _ hf
  have sm : SmallValue (a (fun u => q (F f u))) := by
    have := la (fun u => q (F f u))
    unfold SmallValue at *
    omega
  -- For arbitrary profiles, the implication below uses the finite-sum
  -- law of a representative, not just monotonicity.
  obtain ⟨u,su,pu⟩ := atom _ sm
  obtain ⟨b,hb,_,_,pb,lb⟩ := hq (F f u) su
  refine (close a b ha hb).trans ?_ ?_ ?_
  · rw [eq]
    exact pu _ pb
  · intro g
    rw [eq,eq]
    have h1 := sa (fun u => b (F g u)) (fun u => q (F g u)) (fun u => lb _)
    have h2 := la (fun u => q (F g u))
    omega
  · exact hf

structure Closed (D : Library V) : Prop where
  start : ∀ B : Finset V, B.card ≤ 5 → Covered (D B 0) (table ∅ B)
  step : ∀ {B C : Finset V} {x : V} {d r : V → ℕ} {K : Edges V},
      C ⊆ B → x ∉ B → Simple K → (∀ e ∈ K, x ∈ e ∧ e ⊆ insert x C) →
      r x + deg K x = 4 →
      (∀ y, d y + trim B (r + face K (insert x C)) y ≤ 4) →
      ∀ p q, D B d p → D (insert x C) r q →
        Covered (D B (d + trim B (r + face K (insert x C))))
          (attach B (d + trim B (r + face K (insert x C)))
            (r + face K (insert x C)) p q (table K (insert x C)))
  final : ∀ e p, (e : Finset V).card = 2 → D e (rootDegree e) p →
      Gap (p (demand e 1)) ∧ Gap (p (demand e 2))

theorem Closed.covers {D : Library V} (h : Closed D) {B d p} (b : Generated 5 B d p) :
    Covered (D B d) p := by
  induction b with
  | start hb => exact h.start _ hb
  | @step B C x d r p q K _ _ hs hn hk he hr hd i j =>
    exact cover_attach i j (h.step hs hn hk he hr hd)

theorem Closed.exclusion {D : Library V} (h : Closed D) : Exclusion V := by
  intro e p he hp
  have gap (f : Sig V → ℕ) (u : ∀ q, D e (rootDegree e) q → Gap (q f)) : Gap (p f) := by
    by_contra n
    have sm : SmallValue (p f) := by unfold SmallValue; unfold Gap at n; omega
    obtain ⟨q,hq,_,_,pq,lq⟩ := h.covers hp f sm
    have lo := lq f
    have := u q hq
    unfold Gap at *
    omega
  exact ⟨gap _ (fun q hq => (h.final _ q he hq).1),gap _ (fun q hq => (h.final _ q he hq).2)⟩

end
end Sheehan
