import Conjectures.Sheehan.Tree

/-! # Edge-set Hamilton cycles and the two-terminal reduction -/

namespace Sheehan
open Finset

variable {V : Type} [DecidableEq V] {G H : Edges V} {x : V} {e : Finset V}

def MonoOn (H : Edges V) (f : V → Bool) : Prop :=
  ∀ e ∈ H, ∀ x ∈ e, ∀ y ∈ e, f x = f y

/-- Connectivity by absence of a nontrivial cut. -/
def Connected (H : Edges V) : Prop :=
  ∀ f, MonoOn H f → ∀ x y, f x = f y

def Tour (H : Edges V) : Prop := Regular H 2 ∧ Connected H

lemma deg_union (hd : Disjoint G H) (x : V) :
    deg (G ∪ H) x = deg G x + deg H x := by
  unfold deg
  rw [filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

lemma deg_le_of_subset (h : H ⊆ G) (x : V) : deg H x ≤ deg G x :=
  card_le_card (filter_subset_filter _ h)

lemma deg_insert (h : e ∉ G) (x : V) :
    deg (insert e G) x = deg G x + if x ∈ e then 1 else 0 := by
  unfold deg
  by_cases hx : x ∈ e <;> simp [hx,filter_insert,h]

lemma deg_pos : 0 < deg H x ↔ ∃ e ∈ H, x ∈ e := by
  simp [deg,card_pos,Finset.Nonempty]

lemma deg_zero : deg H x = 0 ↔ ∀ e ∈ H, x ∉ e := by
  have h : deg H x = 0 ↔ ¬ 0 < deg H x := by omega
  rw [h,deg_pos]; simp

noncomputable section
open scoped Classical

def cycles (G : Edges V) := G.powerset.filter Tour

def uses (G : Edges V) (e : Finset V) := (cycles G).filter (e ∈ ·)

def avoids (G : Edges V) (e : Finset V) := (cycles G).filter (e ∉ ·)

@[simp] lemma mem_cycles : H ∈ cycles G ↔ H ⊆ G ∧ Tour H := by simp [cycles]
@[simp] lemma mem_uses : H ∈ uses G e ↔ (H ⊆ G ∧ Tour H) ∧ e ∈ H := by simp [uses]
@[simp] lemma mem_avoids : H ∈ avoids G e ↔ (H ⊆ G ∧ Tour H) ∧ e ∉ H := by simp [avoids]

def OpenAt (e : Finset V) (H : Edges V) : Prop :=
  Connected H ∧ ∀ x, deg H x = if x ∈ e then 1 else 2

def pass (G : Edges V) (e : Finset V) := G.powerset.filter (OpenAt e)

lemma avoid_eq : avoids G e = cycles (G.erase e) := by
  ext H
  simp only [mem_avoids,mem_cycles,subset_iff,mem_erase]
  grind

private lemma even_sum_of_even {A : Type} [DecidableEq A] {s : Finset A} {f : A → ℕ}
    (h : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx]
    exact (h x (mem_insert_self ..)).add (ih (fun y hy => h y (mem_insert_of_mem hy)))

/-- A path can't split into two components each with one odd vertex.
Use the handshake parity of each side of a cut. -/
lemma cut_even (hs : Simple H) [Fintype V] {f : V → Bool} (hf : MonoOn H f) (b : Bool) :
    Even (∑ x ∈ univ.filter (fun x => f x = b), deg H x) := by
  let S := univ.filter (fun x => f x = b)
  simp_rw [deg,card_filter]
  rw [sum_comm]
  apply even_sum_of_even
  intro e he
  obtain ⟨x,y,hxy,eq⟩ := card_eq_two.mp (hs e he)
  have h := hf e he x (by simp [eq]) y (by simp [eq])
  subst e
  rw [← card_filter]
  by_cases hx : f x = b
  · have eq : S.filter (· ∈ ({x,y} : Finset V)) = {x,y} := by
      ext z; simp [S]; grind
    rw [show univ.filter (fun z => f z = b) = S from rfl,eq,card_pair hxy]
    exact ⟨1,rfl⟩
  · have eq : S.filter (· ∈ ({x,y} : Finset V)) = ∅ := by
      ext z; simp [S]; grind
    rw [show univ.filter (fun z => f z = b) = S from rfl,eq,card_empty]
    exact ⟨0,rfl⟩

lemma tour_iff_open [Fintype V] (hs : Simple H) (he : e.card = 2) (hn : e ∉ H) :
    Tour (insert e H) ↔ OpenAt e H := by
  have hdeg : Regular (insert e H) 2 ↔ ∀ x, deg H x = if x ∈ e then 1 else 2 := by
    unfold Regular
    apply forall_congr'
    intro x; rw [deg_insert hn]
    split <;> omega
  unfold Tour OpenAt
  rw [hdeg]
  constructor
  · rintro ⟨d,h⟩
    refine ⟨?_,d⟩
    intro f hf
    apply h f
    intro a ha i hi j hj
    rcases mem_insert.mp ha with rfl|ha
    · by_contra nf
      have ne : i ≠ j := by grind
      have ea : a = {i,j} := (eq_of_subset_of_card_le (show ({i,j} : Finset V) ⊆ a by
        exact insert_subset hi (singleton_subset_iff.mpr hj)) (by rw [card_pair ne,he])).symm
      have hp := cut_even hs hf (f i)
      let S := univ.filter (fun x => f x = f i)
      have im : i ∈ S := by simp [S]
      rw [← add_sum_erase S _ im, d i, ite_eq_left hi] at hp
      have ev : Even (∑ x ∈ S.erase i, deg H x) := by
        apply even_sum_of_even
        intro x hx
        have nx : x ∉ a := by
          simp [S] at hx
          simp [ea]; grind
        rw [d x,ite_eq_right nx]; exact ⟨1,rfl⟩
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := ev
      omega
    · exact hf a ha i hi j hj
  · rintro ⟨h,d⟩
    exact ⟨d,fun f hf => h f (fun a ha => hf a (mem_insert_of_mem ha))⟩

theorem use_eq [Fintype V] (hs : Simple G) (he : e ∈ G) :
    (uses G e).card = (pass (G.erase e) e).card := by
  symm
  refine card_bij' (fun a _ => insert e a) (fun a _ => a.erase e) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    have sub := mem_powerset.mp ha
    have sub' := sub.trans (erase_subset _ _)
    have hn : e ∉ a := fun h => notMem_erase _ _ (sub h)
    exact mem_uses.mpr ⟨⟨insert_subset he sub',
      (tour_iff_open (fun f hf => hs f (sub' hf)) (hs e he) hn).mpr hp⟩,mem_insert_self ..⟩
  · intro a ha
    obtain ⟨⟨sub,ht⟩,hm⟩ := mem_uses.mp ha
    refine mem_filter.mpr ⟨mem_powerset.mpr (erase_subset_erase _ sub),?_⟩
    apply (tour_iff_open (fun f hf => hs f (sub (mem_of_mem_erase hf))) (hs e he)
      (notMem_erase _ a)).mp
    rwa [insert_erase hm]
  · intro a ha
    have sub := mem_powerset.mp (mem_filter.mp ha).1
    exact erase_insert (fun h => notMem_erase _ _ (sub h))
  · intro a ha
    exact insert_erase (mem_uses.mp ha).2

def Gap (n : ℕ) := n = 0 ∨ 6 ≤ n

theorem twelve_of_edge [Nonempty V] (h : ∀ e ∈ G,
    Gap (uses G e).card ∧ Gap (avoids G e).card) (hn : (cycles G).Nonempty) :
    12 ≤ (cycles G).card := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨sub,d,_⟩ := mem_cycles.mp ha
  obtain ⟨e,he,_⟩ := deg_pos.mp (show 0 < deg a x by rw [d]; decide)
  have ase : a ∈ uses G e := mem_filter.mpr ⟨ha,he⟩
  have c := ((h e (sub he)).1).resolve_left (card_pos.mpr ⟨a,ase⟩).ne'
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #((uses G e).erase a) by
    rw [card_erase_of_mem ase]; omega)
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  have bc := (mem_filter.mp hb).1
  by_contra lt
  suffices ∀ f ∈ G, f ∈ a ↔ f ∈ b by
    exact (ne (by
      ext f
      by_cases hg : f ∈ G
      · exact (this f hg).symm
      · exact iff_of_false (fun h => hg ((mem_cycles.mp bc).1 h)) (fun h => hg (sub h)))).elim
  intro f hf
  by_contra nf
  have up : (uses G f).Nonempty := by
    by_cases ha' : f ∈ a
    · exact ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩
    · exact ⟨b,mem_filter.mpr ⟨bc,by tauto⟩⟩
  have ap : (avoids G f).Nonempty := by
    by_cases ha' : f ∈ a
    · exact ⟨b,mem_filter.mpr ⟨bc,by tauto⟩⟩
    · exact ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩
  have sum : (uses G f).card + (avoids G f).card = (cycles G).card :=
    card_filter_add_card_filter_not _
  have h1 := ((h f hf).1).resolve_left (card_pos.mpr up).ne'
  have h2 := ((h f hf).2).resolve_left (card_pos.mpr ap).ne'
  omega

end
end Sheehan
