import Conjectures.YiboGaoWeylConvexBalance.Arm

/-! # Reduction of a connected folded support to width at most five -/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls Finset
noncomputable section
open Classical


variable {X : Type} [LinearOrder X] [Fintype X] {L : X → ℕ} {E : Edges X}
  {d : Bool} {n q : ℕ} {x y : X}


def Full (L : X → ℕ) (n : ℕ) := ∀ t, 0 < t → t ≤ n → ∃ x, L x = t

namespace Laws
variable (h : Laws E L n d)
include h

lemma pre_strip (full : Full L n) (lt : q < n)
    (none : ∀ t ≤ q, ∀ u v, ¬Miss L t u v) : Strip (preE E L q) (reg L q) q where
  limits u := ⟨(h.lim u.val).1,Nat.le_of_lt_succ u.property⟩
  full t pos le := by
    obtain ⟨u,hu⟩ := full _ pos (by omega)
    exact ⟨⟨u,by omega⟩,mem_col.mpr hu⟩
  deps u v := by
    exact ⟨h.edge _ _,fun ⟨a,b,c⟩ =>
      h.dep _ _ a (.inl (lt_of_lt_of_le u.property lt)) b c⟩
  left t ht := by
    intro u hu v hv uv
    rw [mem_col] at hu hv
    change L u.val = t at hu
    change L v.val = t at hv
    obtain ⟨a,ua,av,e⟩ := h.right u.val v.val uv (by omega) (by omega)
    exact ⟨⟨a,by omega⟩,mem_col.mpr (show L a = t+1 by omega),ua,av⟩
  right t ht := by
    intro u hu v hv uv
    rw [mem_col] at hu hv
    change L u.val = t+1 at hu
    change L v.val = t+1 at hv
    by_contra no
    apply none _ ht u.val v.val
    refine ⟨uv,hu,hv,?_⟩
    intro z uz zv e
    exact no ⟨⟨z,by omega⟩,mem_col.mpr (show L z = t by omega),uz,zv⟩

lemma plain (full : Full L n)
    (none : ∀ t ≤ n, ∀ u v, ¬Miss L t u v) :
    ∃ G, SameHeap G E ∧ Strip G L n := by
  let G : Edges X := fun u v => decide (u < v ∧ L u ≤ L v+1 ∧ L v ≤ L u+1)
  have prev (u v : X) (lt : u < v) (eq : L u = L v) :
      ∃ z, u < z ∧ z < v ∧ L z + 1 = L u := by
    by_contra no
    exact none _ (h.lim u).2 u v ⟨lt,rfl,eq.symm,fun z a b c => no ⟨z,a,b,c⟩⟩
  refine ⟨G,⟨Equiv.refl _,fun I => ?_⟩,h.lim,?_,?_,?_,?_⟩
  · constructor
    · intro p u v e
      obtain ⟨lt,a,b⟩ := of_decide_eq_true e
      by_cases reg : L u < n ∨ L v < n
      · exact p u v (h.dep _ _ lt reg a b)
      have := h.lim u
      have := h.lim v
      obtain ⟨z,uz,zv,eq⟩ := prev u v lt (by omega)
      exact fun yes => p u z (h.dep _ _ uz (.inr (by omega)) (by omega) (by omega))
        (p z v (h.dep _ _ zv (.inl (by omega)) (by omega) (by omega)) yes)
    · exact fun p u v e => p u v (decide_eq_true (h.edge u v e))
  · intro t ht tn
    obtain ⟨z,ez⟩ := full _ ht tn
    exact ⟨z,mem_col.mpr ez⟩
  · intro u v; simp [G]
  · intro t ht u hu v hv lt
    rw [mem_col] at hu hv
    obtain ⟨z,a,b,c⟩ := h.right u v lt (by omega) (by omega)
    exact ⟨z,mem_col.mpr (by omega),a,b⟩
  · intro t ht u hu v hv lt
    rw [mem_col] at hu hv
    obtain ⟨z,a,b,c⟩ := prev u v lt (by omega)
    exact ⟨z,mem_col.mpr (by omega),a,b⟩

theorem decompose (full : Full L n) :
    (∃ G, SameHeap G E ∧ Strip G L n) ∨ ∃ q x y, Seam E L n d q x y := by
  by_cases ex : ∃ t, ∃ u v, Miss L t u v
  · let k := Nat.find ex
    obtain ⟨u,v,bad⟩ := show ∃ u v, Miss L k u v from Nat.find_spec ex
    have := h.lim u
    have eq := bad.2.1
    have pos : 0 < k := by omega
    refine .inr ⟨k-1,u,v,h,h.pre_strip full (by omega) ?_,by rwa [Nat.sub_add_cancel pos]⟩
    intro t ht a b miss
    exact Nat.find_min ex (show t < k by omega) ⟨a,b,miss⟩
  · exact .inl (h.plain full (fun t _ u v e => ex ⟨t,u,v,e⟩))

theorem width (full : Full L n) (hs : Sparse E) : n + d.toNat ≤ 5 := by
  rcases h.decompose full with ⟨G,iso,strip⟩|⟨q,a,b,seam⟩
  · have := strip.short (sparse_of_same iso hs)
    cases d <;> simp <;> omega
  · exact seam.width hs

end Laws

end
end YiboGaoWeylConvexBalance.Peaks
