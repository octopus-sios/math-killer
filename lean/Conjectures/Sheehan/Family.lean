import Conjectures.Sheehan.Cycles

/-! # Unbounded order, via squares of cycles -/

namespace Sheehan
open Finset

variable {n : ℕ}

private def advance (x : Fin n) (k : ℕ) : Fin n :=
  if h : x.val + k < n then ⟨x.val + k,h⟩ else ⟨min (x.val + k - n) (n-1),by omega⟩

private def prev (x : Fin n) (k : ℕ) : Fin n :=
  if h : k ≤ x.val then ⟨x.val - k,by omega⟩ else ⟨x.val + n - k,by omega⟩

private def layer (n k : ℕ) : Edges (Fin n) :=
  univ.image (fun i => ({i,advance i k} : Finset _))

def square (n : ℕ) := layer n 1 ∪ layer n 2

private lemma layer_mem {k} {e : Finset (Fin n)} :
    e ∈ layer n k ↔ ∃ i, ({i,advance i k} : Finset _) = e := by simp [layer]

private lemma layer_at (x : Fin n) (k : ℕ) (hk : k < n) :
    (layer n k).filter (x ∈ ·) = {{x,advance x k},{x,prev x k}} := by
  ext e
  have inv : ∀ i, advance i k = x ↔ i = prev x k := by
    intro i
    simp only [advance,prev,Fin.ext_iff]
    split_ifs <;> (try dsimp) <;> omega
  rw [mem_filter,layer_mem,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨i,rfl⟩,hx⟩
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|hx
    · exact .inl rfl
    · rw [← hx,(inv i).mp hx.symm]
      exact .inr (pair_comm ..)
  · rintro (rfl|rfl)
    · exact ⟨⟨x,rfl⟩,by simp⟩
    · exact ⟨⟨prev x k,by rw [(inv _).mpr rfl,pair_comm]⟩,by simp⟩

private lemma pair_ne {α} [DecidableEq α] (x : α) {a b : α} (h : a ≠ b) :
    ({x,a} : Finset α) ≠ {x,b} := by
  intro eq
  have ha : a ∈ ({x,b} : Finset α) := by rw [← eq]; simp
  have hb : b ∈ ({x,a} : Finset α) := by rw [eq]; simp
  simp at ha hb
  grind

private lemma square_degrees (h : 5 ≤ n) : Regular (layer n 1) 2 ∧ Regular (square n) 4 := by
  have aux (x : Fin n) :
      deg (layer n 1) x = 2 ∧ deg (square n) x = 4 := by
    have nd : advance x 1 ≠ prev x 1 ∧ advance x 1 ≠ advance x 2 ∧ advance x 1 ≠ prev x 2 ∧
        prev x 1 ≠ advance x 2 ∧ prev x 1 ≠ prev x 2 ∧ advance x 2 ≠ prev x 2 := by
      simp only [advance,prev,Ne,Fin.ext_iff]
      split_ifs <;> (try dsimp) <;> omega
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := nd
    unfold deg square
    rw [filter_union,layer_at x 1 (by omega),layer_at x 2 (by omega)]
    have d : Disjoint ({{x,advance x 1},{x,prev x 1}} : Edges (Fin n))
        {{x,advance x 2},{x,prev x 2}} := by
      simp [disjoint_left,pair_ne x h2,pair_ne x h3,pair_ne x h4,pair_ne x h5]
    rw [card_union_of_disjoint d,card_pair (pair_ne x h1),card_pair (pair_ne x h6)]
    decide
  exact ⟨fun x => (aux x).1,fun x => (aux x).2⟩

private lemma square_simple (h : 5 ≤ n) : Simple (square n) := by
  intro e he
  rcases mem_union.mp he with hm|hm <;> obtain ⟨i,rfl⟩ := layer_mem.mp hm <;>
    apply card_pair <;> simp only [Ne,Fin.ext_iff,advance] <;>
    split_ifs <;> (try dsimp) <;> omega

private lemma constant {α : Sort*} (f : Fin n → α) (h : ∀ i j : Fin n, i.val + 1 = j.val → f i = f j)
    (i j) : f i = f j := by
  have aux (x : Fin n) : f x = f ⟨0,by have := i.isLt; omega⟩ := by
    induction x using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
    | h x ih =>
      by_cases hx : x.val = 0
      · congr; exact Fin.ext hx
      let y : Fin n := ⟨x.val-1,by omega⟩
      exact (h y x (by simp [y]; omega)).symm.trans (ih y (show y.val < x.val by simp [y]; omega))
  exact (aux i).trans (aux j).symm

private lemma ring (h : 5 ≤ n) : (cycles (square n)).Nonempty := by
  refine ⟨layer n 1,mem_cycles.mpr ⟨subset_union_left, (square_degrees h).1,?_⟩⟩
  intro f hf
  apply constant f
  intro i j eq
  have ne : advance i 1 = j := by
    simp only [advance,Fin.ext_iff]; split_ifs <;> (try dsimp) <;> omega
  exact hf _ (layer_mem.mpr ⟨i,rfl⟩) i (by simp) j (by simp [ne])

private def bag (h : 5 ≤ n) (i : Fin n) : Finset (Fin n) :=
  {⟨0,by omega⟩,⟨1,by omega⟩,i,advance i 1,advance i 2}

private lemma bag_mem (h : 5 ≤ n) (i x : Fin n) :
    x ∈ bag h i ↔ x.val ≤ 1 ∨ (i.val ≤ x.val ∧ x.val ≤ i.val+2) := by
  simp only [bag,mem_insert,mem_singleton,Fin.ext_iff,advance]
  split_ifs <;> (try dsimp) <;> omega

private lemma square_width (h : 5 ≤ n) : WidthLE (square n) 4 := by
  refine ⟨Fin n,SimpleGraph.pathGraph n,bag h,SimpleGraph.isTree_pathGraph.mpr (by omega),
    ?_,?_,?_,?_⟩
  · intro i
    unfold bag
    repeat' first | exact le_of_eq (card_singleton _) | apply (card_insert_le _ _).trans; apply Nat.succ_le_succ
  · exact fun x => ⟨x,(bag_mem h x x).mpr (by omega)⟩
  · intro e he
    rcases mem_union.mp he with he|he <;> obtain ⟨i,rfl⟩ := layer_mem.mp he <;>
      exact ⟨i,by simp [bag,insert_subset_iff]⟩
  · intro x P i j xi xj pi pj
    by_contra no
    let L := fun u : Fin n => max (min i j) (min u (max i j))
    have hl (u : Fin n) : x ∈ bag h (L u) := by
      rw [bag_mem] at xi xj ⊢
      simp only [L,Fin.val_max,Fin.val_min]
      omega
    have same := constant (fun u => P (L u)) (by
      intro u v huv
      have adj : L u = L v ∨ (SimpleGraph.pathGraph n).Adj (L u) (L v) := by
        simp only [L,Fin.ext_iff,SimpleGraph.pathGraph_adj,Fin.val_max,Fin.val_min]
        omega
      rcases adj with eq|a
      · rw [eq]
      exact propext ⟨fun pu => Classical.byContradiction fun pv => no ⟨_,_,a,hl u,hl v,pu,pv⟩,
        fun pv => Classical.byContradiction fun pu => no ⟨_,_,a.symm,hl v,hl u,pv,pu⟩⟩) i j
    have li : L i = i := by simp [L]
    have lj : L j = j := by simp [L]
    rw [li,lj] at same
    exact pj (same.mp pi)

theorem all_orders (h : 5 ≤ n) :
    Simple (square n) ∧ Regular (square n) 4 ∧ WidthLE (square n) 4 ∧
    ¬ WidthLE (square n) 3 ∧ (cycles (square n)).Nonempty := by
  refine ⟨square_simple h,(square_degrees h).2,square_width h,?_,ring h⟩
  intro w
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨x,hx⟩ := w.small (square_simple h)
  rw [(square_degrees h).2 x] at hx
  omega

end Sheehan
