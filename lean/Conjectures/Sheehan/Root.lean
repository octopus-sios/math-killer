import Conjectures.Sheehan.Grammar

/-! # The two terminal tests

We identify the two scalar outputs of the abstract grammar with counts
of actual Hamiltonian edge sets. This is a reduction, not a certificate
that the finite exclusion holds.
-/

namespace Sheehan
open Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {G H : Edges V} {e : Finset V}

def demand (e : Finset V) (n : ℕ) (s : Sig V) : ℕ :=
  if single s.tests ∧ ∀ x ∈ e, s.d x = n then 1 else 0

def goal (e : Finset V) (n : ℕ) (H : Edges V) : Prop :=
  Connected H ∧ ∀ x, deg H x = if x ∈ e then n else 2

lemma terminals (q : Regular G 4) (he : e ∈ G) (x : V) :
    deg (G.erase e) x = if x ∈ e then 3 else 4 := by
  have h := deg_insert (notMem_erase e G) x
  rw [insert_erase he,q] at h
  split_ifs at * <;> omega

lemma scalar (q : Regular G 4) (he : e ∈ G) {n : ℕ} (hn : n = 1 ∨ n = 2) :
    table (G.erase e) e (demand e n) = ((G.erase e).powerset.filter (goal e n)).card := by
  unfold table demand
  rw [← card_filter]
  apply congrArg Finset.card
  ext H
  rw [mem_filter,mem_filter,mem_pieces,mem_powerset]
  simp only [sig]
  constructor
  · rintro ⟨⟨sub,fit⟩,s,d⟩
    have pos (x : V) : 0 < deg H x := by
      have h := fit x
      rw [terminals q he x] at h
      split at h <;> omega
    refine ⟨sub,(single_iff pos).mp s,?_⟩
    intro x
    split
    · rename_i h; simpa [face,h] using d x h
    · rename_i h
      have h' := fit x
      rw [terminals q he x,ite_eq_right h] at h'
      omega
  · rintro ⟨sub,h,d⟩
    have pos (x : V) : 0 < deg H x := by rw [d]; split <;> omega
    refine ⟨⟨sub,?_⟩,(single_iff pos).mpr h,?_⟩
    · intro x
      rw [terminals q he x,d]; split_ifs <;> omega
    · intro x hx; simp [face,hx,d]

variable [Fintype V]

lemma part_erase (s : Simple G) (he : e ∈ G) :
    part G (univ \ e) = G.erase e := by
  ext a
  simp only [part,mem_filter,mem_erase,mem_sdiff,mem_univ,true_and]
  constructor
  · rintro ⟨ha,x,hx,n⟩
    exact ⟨by rintro rfl; exact n hx,ha⟩
  · rintro ⟨ne,ha⟩
    refine ⟨ha,?_⟩
    by_contra n
    apply ne
    apply eq_of_subset_of_card_le _ (by rw [s a ha,s e he])
    exact fun x hx => Classical.byContradiction fun nx => n ⟨x,hx,nx⟩

def rootDegree (e : Finset V) := fun x => if x ∈ e then 3 else 0

/-- The same abstract profile works simultaneously for the two counts. -/
theorem root_profile (s : Simple G) (q : Regular G 4) (w : WidthLE G 4) (he : e ∈ G) :
    ∃ p, Generated 5 e (rootDegree e) p ∧
      p (demand e 1) = (uses G e).card ∧ p (demand e 2) = (avoids G e).card := by
  have h := (w.atEdge he).generated s q
  rw [part_erase s he,show face (G.erase e) e = rootDegree e from by
    funext x; by_cases hx : x ∈ e <;> simp [face,rootDegree,terminals q he,hx]] at h
  refine ⟨_,h,?_,?_⟩
  · rw [use_eq s he,scalar q he (.inl rfl)]
    rfl
  · rw [avoid_eq,scalar q he (.inr rfl)]
    have eq : goal e 2 = Tour := by
      funext a
      apply propext
      simp only [goal,Tour,Regular,ite_self,and_comm]
    rw [eq]; rfl

/-- Remaining profile exclusion, stated separately from the graph semantics. -/
def Exclusion (V : Type) [DecidableEq V] : Prop :=
  ∀ (e : Finset V) (p : Profile V), e.card = 2 → Generated 5 e (rootDegree e) p →
    Gap (p (demand e 1)) ∧ Gap (p (demand e 2))

theorem reduction (s : Simple G) (q : Regular G 4) (w : WidthLE G 4) :
    Exclusion V →
    (∀ e ∈ G, Gap (uses G e).card ∧ Gap (avoids G e).card) ∧
    (Nonempty V → (cycles G).Nonempty → 12 ≤ (cycles G).card) := by
  intro h
  have edges (e) (he : e ∈ G) : Gap (uses G e).card ∧ Gap (avoids G e).card := by
    obtain ⟨p,hp,u,a⟩ := root_profile s q w he
    rw [← u,← a]
    exact h e p (s e he) hp
  exact ⟨edges,fun _ => twelve_of_edge edges⟩

end
end Sheehan
