import Conjectures.Alspach.Fans

/-!
Switching on a closed walk of matched vertices.
There is one node for **each** endpoint, not just one per matched edge.
A step from x to y with label u uses the edge yu in the factor owning x.
-/

open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} {e : I → V → V → Prop} {S T : Finset I}
    {W U A B : Finset V} {p : V → I} {x y : V}

def Pack (e : I → V → V → Prop) (S : Finset I) (A : Finset V) :=
  ∃ q : V → I, ∀ i ∈ S, ∃ x ∈ A, ∃ y ∈ A, e i x y ∧ q x = i ∧ q y = i

lemma Pack.mono (h : Pack e S A) (ha : A ⊆ B) : Pack e S B := by
  obtain ⟨q,h⟩ := h
  refine ⟨q,fun i hi => ?_⟩
  obtain ⟨x,hx,y,hy,rest⟩ := h i hi
  exact ⟨x,ha hx,y,ha hy,rest⟩

lemma Pack.union (h : Pack e S A) (k : Pack e T B) (d : Disjoint A B) :
    Pack e (S ∪ T) (A ∪ B) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  refine ⟨fun x => if x ∈ A then p x else q x,fun i hi => ?_⟩
  rcases mem_union.mp hi with h'|k'
  · obtain ⟨x,hx,y,hy,ee,ex,ey⟩ := h i h'
    exact ⟨x,mem_union_left _ hx,y,mem_union_left _ hy,ee,by simpa [hx],by simpa [hy]⟩
  · obtain ⟨x,hx,y,hy,ee,ex,ey⟩ := k i k'
    exact ⟨x,mem_union_right _ hx,y,mem_union_right _ hy,ee,
      by simpa [disjoint_left.mp d.symm hx],by simpa [disjoint_left.mp d.symm hy]⟩

lemma Pack.small (h : Pack e S A) :
    ∃ B ⊆ A, #B ≤ 2 * #S ∧ Pack e S B := by
  obtain ⟨p,h⟩ := h
  by_cases hn : Nonempty V
  · choose! x hx y hy ep using h
    let B := S.image x ∪ S.image y
    refine ⟨B,union_subset (image_subset_iff.mpr hx) (image_subset_iff.mpr hy),
      (card_union_le _ _).trans ?_,p,fun i hi =>
        ⟨x i,mem_union_left _ (mem_image_of_mem x hi), y i,
          mem_union_right _ (mem_image_of_mem y hi),ep i hi⟩⟩
    rw [two_mul]
    exact Nat.add_le_add card_image_le card_image_le
  · exact ⟨A,Subset.rfl,by rw [card_eq_zero.mpr (eq_empty_of_forall_notMem
      fun x _ => hn ⟨x⟩)]; exact Nat.zero_le _,p,h⟩

lemma single {i : I} (h : e i x y) : Pack e {i} {x,y} :=
  ⟨fun _ => i,fun _ hi => ⟨x,by simp,y,by simp,by simpa [mem_singleton.mp hi], (mem_singleton.mp hi).symm,
    (mem_singleton.mp hi).symm⟩⟩

def area (W : Finset V) (p : V → I) (S : Finset I) :=
  W.filter fun x => p x ∈ S

def arc (e : I → V → V → Prop) (W : Finset V) (p : V → I) (U : Finset V)
    (x y u : V) := x ∈ W ∧ y ∈ W ∧ u ∈ U ∧ e (p x) y u

/-- A reassignment from row i to endpoint z may use fresh labels s,
endpoint z, and endpoints of the other rows in T. -/
private def route (e : I → V → V → Prop) (W : Finset V) (p : V → I) (s : Finset V)
    (z : V) (T : Finset I) (i : I) :=
  ∃ D ⊆ T, i ∈ D ∧ Pack e D (s ∪ insert z (area W p (D.erase i)))

/- Record a route for every departure row, so a return to the same
row can simply discard the prefix of the walk. -/
set_option maxHeartbeats 800000 in
private lemma routes {s g : Finset V} (du : Disjoint U W)
    (h : Trail (avoid (arc e W p U) g) x y s) (hx : x ∉ g) (hy : y ∈ W) :
    ∃ T ⊆ (W \ g).image p, #T ≤ #s ∧ (s.Nonempty → p x ∈ T) ∧
      ∀ i ∈ T, route e W p s y T i := by
  induction h with
  | nil => exact ⟨∅,empty_subset _,le_rfl,by simp,by simp⟩
  | @cons a b z u s step rest fresh ih =>
    obtain ⟨⟨ha,hb,hu,edge⟩,hbg⟩ := step
    obtain ⟨T,ts,cT,ht,hr⟩ := ih hbg hy
    refine ⟨insert (p a) T,insert_subset (mem_image_of_mem _ (mem_sdiff.mpr ⟨ha,hx⟩)) ts,
      (card_insert_le _ _).trans (by rw [card_insert_of_notMem fresh]; omega),
      fun _ => mem_insert_self ..,fun i hi => ?_⟩
    by_cases hit : i ∈ T
    · obtain ⟨D,dT,hd,pack⟩ := hr i hit
      exact ⟨D,dT.trans (subset_insert ..),hd,pack.mono
        (union_subset_union (subset_insert ..) Subset.rfl)⟩
    have eq := (mem_insert.mp hi).resolve_right hit
    subst i
    by_cases last : b = z
    · subst b
      exact ⟨{p a},singleton_subset_iff.mpr (mem_insert_self ..),mem_singleton_self _,
        (single edge).mono (by simp)⟩
    have ns : s.Nonempty := by
      cases rest with
      | nil => exact False.elim (last rfl)
      | cons => exact insert_nonempty ..
    obtain ⟨D,dT,hd,pack⟩ := hr (p b) (ht ns)
    have nd : p a ∉ D := fun h => hit (dT h)
    have su : s ⊆ U := rest.labels fun _ _ _ l => l.1.2.2.1
    have dis : Disjoint {b,u} (s ∪ insert z (area W p (D.erase (p b)))) := by
      have nb : b ∉ s := fun bs => disjoint_left.mp du (su bs) hb
      have nu := disjoint_left.mp du hu
      have nz : u ≠ z := by rintro rfl; exact nu hy
      simp [disjoint_insert_left,area,nb,Ne.symm last,nu,nz.symm,fresh]
    refine ⟨insert (p a) D,insert_subset_insert _ dT,mem_insert_self ..,?_⟩
    have pp := (single edge).union pack dis
    rw [singleton_union] at pp
    apply pp.mono
    rw [erase_insert nd]
    unfold area
    intro w hw
    simp only [mem_union,mem_insert,mem_singleton,mem_filter,mem_erase] at hw ⊢
    rcases hw with (rfl|rfl)|hs|rfl|⟨hw,_,hw'⟩ <;> tauto

/-- Free a chosen endpoint y of a matched pair, by closing a nonempty
walk at its partner x. No row represented only in g gets disturbed. -/
theorem release {s g : Finset V} (du : Disjoint U W) (hx : x ∈ W) (xg : x ∉ g)
    (hy : y ∈ W) (xy : x ≠ y) (py : p y = p x)
    (h : Trail (avoid (arc e W p U) g) x x s) (ns : s.Nonempty) :
    ∃ T ⊆ (W \ g).image p, #T ≤ #s ∧ p x ∈ T ∧
      Pack e T ((U ∪ area W p T).erase y) := by
  obtain ⟨B,bsub,cb,xb,r⟩ := routes du h xg hx
  obtain ⟨D,db,xd,k⟩ := r _ (xb ns)
  refine ⟨D,db.trans bsub,(card_le_card db).trans cb,xd,k.mono ?_⟩
  have su : s ⊆ U := h.labels fun _ _ _ l => l.1.2.2.1
  intro v hv
  rcases mem_union.mp hv with vs|va
  · have vy : v ≠ y := by
      rintro rfl
      exact disjoint_left.mp du (su vs) (by assumption)
    exact mem_erase.mpr ⟨vy,mem_union_left _ (su vs)⟩
  rcases mem_insert.mp va with rfl|va
  · exact mem_erase.mpr ⟨xy,mem_union_right _ (mem_filter.mpr ⟨hx,xd⟩)⟩
  obtain ⟨vw,ve⟩ := mem_filter.mp va
  obtain ⟨ne,vd⟩ := mem_erase.mp ve
  exact mem_erase.mpr ⟨fun eq => ne (eq ▸ py),mem_union_right _ (mem_filter.mpr ⟨vw,vd⟩)⟩

end Alspach
