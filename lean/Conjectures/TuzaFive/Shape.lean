import Conjectures.TuzaFive.Bridge
import Conjectures.TuzaFive.Double

/-! ## Restrict the last possible shapes of the bipartite graph -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem Two.neigh (d : On D T) (b : Two D) (x : V)
    (h : ∀ i ∈ T, 2 ≤ q D i) (hx : x ∈ T) : q D x + 2 ≤ #T := by
  obtain ⟨A,u,p,g⟩ := ex_side d b x
  have a : nb D x ⊆ T \ A := fun _ k => mem_sdiff.mpr
    ⟨(d.ends (mem_nb.mp k)).2,(g _ _ (mem_nb.mp k)).mp (p hx)⟩
  have n : q D x ≤ #(T \ A) := card_le_card a
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h _ hx))
  obtain ⟨yt,ny⟩ := mem_sdiff.mp (a hy)
  have r : nb D y ⊆ A := by
    intro i hi
    by_contra hn
    exact ny ((g _ _ (mem_nb.mp hi)).mpr hn)
  have := (h y yt).trans (card_le_card r)
  have := card_sdiff_add_card_eq_card u
  omega

theorem Split.shape (p : Split G S T) (b : Two (J G T))
    (n : 4 ≤ #(J G T)) : #T = 4 ∧ #(J G T) = 4 ∧ ∀ x ∈ T, q (J G T) x = 2 := by
  let D := J G T
  have d : On D T := inside_on _ _
  have low : 4 ≤ #D := n
  have up : ¬7 ≤ #T := p.maxfive b
  have h : ∀ i ∈ T, 2 ≤ q D i := by
    intro i hi
    have le : q D i ≠ 0 := fun eq => (p.isolate b hi eq).not_gt (by omega)
    have ne : q D i ≠ 1 := p.noLeaf b n hi
    omega
  by_cases sm : MaxD D 3
  · obtain ⟨f,c⟩ := p.color b (Subset.refl _) sm
    have lim : 2 * #D < #D + 6 := p.limit (Subset.refl _) c
    obtain ⟨i,j,e⟩ := edge_of_pos (show 0 < #D by omega)
    obtain ⟨U,u,_,g⟩ := ex_side d b i
    have := side_bounds d g u h
    have yt := (d.ends e).1
    have := b.neigh d _ h yt
    have := h i yt
    have t : #T = 4 := by omega
    have all (x) (hx : x ∈ T) : q D x = 2 := by
      have := b.neigh d _ h hx
      have := h x hx
      omega
    have eq := side d g u
    rw [sum_congr rfl (g := fun _ => 2) (fun x hx => all x (u hx)),sum_const,smul_eq_mul] at eq
    exact ⟨t,by change #D = 4; omega,all⟩
  unfold MaxD at sm
  push Not at sm
  obtain ⟨x,hx⟩ := sm
  have xt : x ∈ T := by
    by_contra o
    have := q_zero d o
    omega
  have x4 : q D x = 4 := le_antisymm (p.four b x) hx
  obtain ⟨U,u,ux,g⟩ := ex_side d b x
  have z := side_bounds d g u h
  have a := side_high d g u h (ux xt) x4
  have k : #D ≤ #U * 4 := by
    exact (side d g u).le.trans (by simpa using sum_le_card_nsmul U (q D) 4 (fun i _ => p.four b i))
  have sz : #U = 2 := by omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(U.erase x) by rw [card_erase_of_mem (ux xt),sz]; decide)
  obtain ⟨yx,yu⟩ := mem_erase.mp hy
  have eq : U = {x,y} := (eq_of_subset_of_card_le
    (insert_subset (ux xt) (singleton_subset_iff.mpr yu)) (by simp [sz,yx.symm])).symm
  have s := side d g u
  rw [eq,sum_pair yx.symm] at s
  have y4 : q D y = 4 := by omega
  exact (p.double b x4 y4 yx.symm (fun e => (g _ _ e).mp (ux xt) yu) (by change #D ≤ 8; omega)).elim

theorem two_leaf (d : On D T) (b : Two D) (m : #D = 3)
    (a : ∀ i ∈ T, 1 ≤ q D i) :
    ∃ x y, x ∈ T ∧ y ∈ T ∧ q D x = 1 ∧ q D y = 1 ∧ x ≠ y ∧ s(x,y) ∉ D := by
  obtain ⟨i,j,e⟩ := edge_of_pos (show 0 < #D by omega)
  obtain ⟨U,u,_,g⟩ := ex_side d b i
  have sides (A : Finset V) (s : A ⊆ T) (k : ∀ i j, s(i,j) ∈ D → (i ∈ A ↔ j ∉ A)) :
      (∃ x ∈ A, ∃ y ∈ A, q D x = 1 ∧ q D y = 1 ∧ x ≠ y) ∨
      (#A ≤ 2 ∧ (#A = 2 → ∃ x ∈ A, q D x = 1)) := by
    have eq := side d k s
    have lim := (side_bounds d k s a).1
    by_cases h : #A = 3
    · have all (x) (hx : x ∈ A) : q D x = 1 := by
        have l : ∑ _ ∈ A.erase x, 1 ≤ ∑ j ∈ A.erase x, q D j :=
          sum_le_sum (fun j hj => a j (s (mem_erase.mp hj).2))
        rw [sum_const,card_erase_of_mem hx,h,smul_eq_mul] at l
        have := a _ (s hx)
        rw [← add_sum_erase _ _ hx] at eq
        omega
      obtain ⟨x,p,y,r,ne⟩ := one_lt_card.mp (show 1 < #A by omega)
      exact .inl ⟨_,p,_,r,all _ p,all _ r,ne⟩
    right
    refine ⟨by omega,?_⟩
    intro h2
    by_contra! no
    have l : ∑ _ ∈ A, 2 ≤ ∑ j ∈ A, q D j := sum_le_sum (fun j hj => by
      have := a _ (s hj)
      have := no j hj
      omega)
    rw [sum_const,h2,smul_eq_mul] at l
    omega
  have g' : ∀ i j, s(i,j) ∈ D → (i ∈ T \ U ↔ j ∉ T \ U) := by
    intro x y xy; have := g x y xy; simp [(d.ends xy).1,(d.ends xy).2]; tauto
  rcases sides U u g with ⟨x,p,y,r,h,k,ne⟩|r
  · exact ⟨x,y,u p,u r,h,k,ne,fun e => (g _ _ e).mp p r⟩
  rcases sides _ sdiff_subset g' with ⟨x,p,y,r,h,k,ne⟩|t
  · exact ⟨x,y,(mem_sdiff.mp p).1,(mem_sdiff.mp r).1,h,k,ne,fun e => (g' _ _ e).mp p r⟩
  have lim : #D ≤ #U * #(T \ U) := by
    rw [side d g u]
    apply (sum_le_card_nsmul _ _ _ (fun x hx => show q D x ≤ #(T \ U) from card_le_card
      (fun i p => mem_sdiff.mpr ⟨(d.ends (mem_nb.mp p)).2,(g _ _ (mem_nb.mp p)).mp hx⟩))).trans
    simp
  have l := Nat.mul_le_mul_right (#(T \ U)) r.1
  have z := Nat.mul_le_mul_left (#U) t.1
  obtain ⟨x,p,h⟩ := r.2 (by omega)
  obtain ⟨y,qy,k⟩ := t.2 (by omega)
  obtain ⟨yt,yu⟩ := mem_sdiff.mp qy
  refine ⟨x,y,u p,yt,h,k,by grind only,?_⟩
  intro xy
  have eq := side d g u
  rw [← add_sum_erase _ _ p,h] at eq
  have small : ∑ i ∈ U.erase x, q D i ≤ 1 := by
    have hb (i) (hi : i ∈ U.erase x) : q D i ≤ 1 := by
      have sub : nb D i ⊆ (T \ U).erase y := by
        intro j hj
        have e := mem_nb.mp hj
        refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨(d.ends e).2,(g _ _ e).mp (mem_erase.mp hi).2⟩⟩
        rintro rfl
        exact (mem_erase.mp hi).1 (card_le_one.mp k.le i (mem_nb.mpr (rev e)) x (mem_nb.mpr (rev xy)))
      exact (card_le_card sub).trans (by rw [card_erase_of_mem qy];omega)
    apply (sum_le_card_nsmul _ _ _ hb).trans
    rw [card_erase_of_mem p,smul_eq_mul];omega
  omega
end
end TuzaFive
