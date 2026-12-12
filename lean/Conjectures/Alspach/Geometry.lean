import Conjectures.Alspach.Seeds

/-! Working directly in the undirected system, without choosing cycle
orientations. Partial neighbourhoods missing because the graph is not
complete are accounted for by their total deficiency. -/

open Finset
open scoped Classical
noncomputable section
namespace Alspach

/-- A spanning two-factor for each i, no shared edges. -/
structure Factors {I V : Type*} [Fintype V] (e : I → V → V → Prop) : Prop where
  sym : ∀ {i x y}, e i x y → e i y x
  loop : ∀ i x, ¬ e i x x
  deg : ∀ i x, #(univ.filter (e i x)) = 2
  uniq : ∀ {i j x y}, e i x y → e j x y → i = j

/-- p gives the owner of each of the currently active vertices W. -/
structure Active {I V : Type*} (e : I → V → V → Prop) (W : Finset V) (p : V → I) : Prop where
  pair : ∀ x ∈ W, ∃ y ∈ W, p y = p x ∧ e (p x) x y
  fiber : ∀ i, #(W.filter fun x => p x = i) ≤ 2

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop}
    {W U : Finset V} {p : V → I} {t a b f : ℕ}

def cols (e : I → V → V → Prop) (U : Finset V) (i : I) :=
  univ.filter fun v => ∃ u ∈ U, e i v u

def rows (e : I → V → V → Prop) (U : Finset V) (v : V) :=
  univ.filter fun i => ∃ u ∈ U, e i v u

lemma Factors.unique_card (h : Factors e) (x y : V) :
    #(univ.filter fun i => e i x y) ≤ 1 :=
  card_le_one.mpr fun _ hi _ hj => h.uniq (mem_filter.mp hi).2 (mem_filter.mp hj).2

omit [Fintype I] in
lemma Factors.c_col (h : Factors e) (U : Finset V) (i : I) :
    #(cols e U i) ≤ #U * 2 := by
  apply le_trans _ (card_biUnion_le_card_mul U (fun u => univ.filter (e i u))
    2 fun _ _ => (h.deg ..).le)
  apply card_le_card
  intro x hx
  obtain ⟨_,u,hu,ex⟩ := mem_filter.mp hx
  exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,h.sym ex⟩⟩

lemma Factors.c_row (h : Factors e) (U : Finset V) (v : V) :
    #(rows e U v) ≤ #U := by
  simpa using show #(rows e U v) ≤ #U * 1 from
    (card_le_card (show rows e U v ⊆ U.biUnion fun u => univ.filter fun i => e i v u from by
      intro i hi
      obtain ⟨_,u,hu,ei⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,ei⟩⟩)).trans
        (card_biUnion_le_card_mul _ _ _ fun _ _ => h.unique_card ..)

omit [Fintype I] in
lemma Factors.col_min (h : Factors e) (U : Finset V) (i : I) :
    #U ≤ #(cols e U i) := by
  have up : ∑ v ∈ cols e U i, #(U.filter (e i v)) ≤ #(cols e U i) * 2 :=
    count_bound fun v _ => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (h.deg ..).le
  rw [count_flip _ _ (e i)] at up
  have lo : #U * 2 ≤ ∑ u ∈ U, #((cols e U i).filter fun v => e i v u) := by
    refine count_lower fun u hu => (h.deg i u).symm.le.trans (card_le_card ?_)
    intro v hv
    have e' := h.sym (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,u,hu,e'⟩,e'⟩
  omega

lemma Factors.miss (h : Factors e) {k : ℕ}
    (hn : Fintype.card V ≤ 2 * Fintype.card I + k) (v : V) :
    #(univ.filter fun x => ¬∃ i, e i x v) ≤ k := by
  let D := univ.filter fun x => ∃ i, e i x v
  have up : ∑ x ∈ D, #(univ.filter fun i => e i x v) ≤ #D * 1 :=
    count_bound fun x _ => h.unique_card ..
  have lo : #(univ : Finset I) * 2 ≤ ∑ i, #(D.filter fun x => e i x v) := by
    refine count_lower fun i _ => (h.deg i v).symm.le.trans (card_le_card ?_)
    intro x hx
    have ex := h.sym (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,ex⟩,ex⟩
  have := lo.trans ((count_flip _ _ (fun i x => e i x v)).trans_le up)
  have hc : #D + #(univ.filter fun x => ¬∃ i, e i x v) = Fintype.card V :=
    (card_filter_add_card_filter_not ..).trans card_univ
  rw [card_univ] at this
  omega

lemma Factors.row_min (h : Factors e) {k : ℕ}
    (hn : Fintype.card V ≤ 2 * Fintype.card I + k) (U W : Finset V)  :
    #(W.filter fun x => 4 * #(rows e U x) < #U) ≤ 2*k := by
  let D (u : V) := univ.filter fun x => ¬∃ i, e i x u
  have bd := load_bound (f := #U) U W D (fun u _ => h.miss hn u)
    (m := 2) (n := 2*k) (by nlinarith)
  refine le_trans (card_le_card ?_) bd
  intro x hx
  obtain ⟨xw,small⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨xw,?_⟩
  have c := card_le_card_sdiff_add_card (s := U) (t := U.filter fun u => x ∈ D u)
  have sub : U \ U.filter (fun u => x ∈ D u) ⊆
      (rows e U x).biUnion fun i => univ.filter (e i x) := by
    intro u hu
    obtain ⟨uu,n⟩ := mem_sdiff.mp hu
    have : ∃ i, e i x u := by
      by_contra hn'
      exact n (mem_filter.mpr ⟨uu,mem_filter.mpr ⟨mem_univ _,hn'⟩⟩)
    obtain ⟨i,ei⟩ := this
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,u,uu,ei⟩,
      mem_filter.mpr ⟨mem_univ _,ei⟩⟩
  have := (card_le_card sub).trans
    (card_biUnion_le_card_mul _ _ 2 fun _ _ => (h.deg ..).le)
  omega

lemma wideF (h : Factors e) (m : Active e W p) (U : Finset V) :
    Wide W (fun x => cols e U (p x)) (#U) 0 := by
  constructor
  · intro y
    have sub : (W.filter fun x => y ∈ cols e U (p x)) ⊆ area W p (rows e U y) := by
      simp [area,rows,cols]
    exact (card_le_card sub).trans ((fiber_le m.fiber).trans (by have := h.c_row U y; omega))
  · rw [show (W.filter fun x => 4 * #(cols e U (p x)) < #U) = ∅ from
      eq_empty_of_forall_notMem fun x hx => by
        have := (mem_filter.mp hx).2
        have := h.col_min U (p x)
        omega]
    simp

lemma wideR (h : Factors e) {k : ℕ}
    (hn : Fintype.card V ≤ 2 * Fintype.card I + k) (U W : Finset V)  :
    Wide W (rows e U) (#U) k := by
  refine ⟨fun i => ?_,h.row_min hn U W⟩
  have sub : (W.filter fun x => i ∈ rows e U x) ⊆ cols e U i := by
    intro x hx
    simpa [rows,cols] using (mem_filter.mp hx).2
  exact (card_le_card sub).trans ((h.c_col U i).trans (by omega))

end Alspach
