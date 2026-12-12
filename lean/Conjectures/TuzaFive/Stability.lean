import Conjectures.TuzaFive.Extension
import Conjectures.TuzaFive.Padding

/-! ## Counting missing cross pairs -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

/-- Incidences at an arbitrary set, counted by edges. -/
theorem degree_sum (D : Ed V) (Y : Finset V) :
    ∑ y ∈ Y, q D y = ∑ e ∈ D, #(e.toFinset ∩ Y) := by
  classical
  have eq (y : V) : q D y = ∑ e ∈ D, if y ∈ e.toFinset then 1 else 0 := by
    rw [← hub_card,sum_boole]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ a b => simp [hub_iff,Sym2.mem_iff,eq_comm]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [sum_boole,filter_mem_eq_inter,inter_comm,Nat.cast_id]

theorem total_deg (s : Simple D) :
    ∑ x, q D x = 2 * #D := by
  rw [degree_sum]
  have eq (e) (he : e ∈ D) : #(e.toFinset ∩ univ) = 2 := by
    induction e using Sym2.ind with
    | _ i j =>
      have : s(i,j).toFinset = {i,j} := by ext; simp [Sym2.mem_iff]
      rw [inter_univ,this,card_pair (s.ne he)]
  rw [sum_congr rfl (g := fun _ => 2) eq,sum_const,smul_eq_mul,mul_comm]

theorem common_limit (p : Flat G) (s : Simple G) (e : s(x,y) ∈ G) :
    #(nb G x ∩ nb G y) ≤ 6 * pk G + 2 := by
  obtain ⟨S,h,k⟩ := p.book _ e
  apply le_trans _ h
  apply card_le_card
  intro z a
  obtain ⟨u,v⟩ := mem_inter.mp a
  have iz := mem_nb.mp u;have jz := mem_nb.mp v
  have tri : triangleEdges x y z ∈ trianglesOn G :=
    mem_trianglesOn.mpr ⟨isTriangle_triangleEdges (s.ne e) (s.ne iz) (s.ne jz),
      by simp [triangleEdges,insert_subset_iff,e,iz,jz]⟩
  exact (mk_sym.mp (k _ tri (by simp) (show s(x,z) ∈ triangleEdges x y z by simp))).2

theorem stability_count (s : Simple D) (v : V)
    (i : Indep D (nb D v)) (m : ∀ y, q D y ≤ q D v) :
    #D + #(inside D (univ \ nb D v)) ≤ #(univ \ nb D v) * #(nb D v) := by
  let X := nb D v
  let Y := univ \ X
  have pay (e) (h : e ∈ D) : 1 + (if e ∈ inside D Y then 1 else 0) ≤ #(e.toFinset ∩ Y) := by
    induction e using Sym2.ind with
    | _ a b =>
      have eq : s(a,b).toFinset = {a,b} := by ext; simp [Sym2.mem_iff]
      rw [eq]
      by_cases k : s(a,b) ∈ inside D Y
      · obtain ⟨_,u,w⟩ := mem_inside.mp k
        have sub : ({a,b} : Finset V) ⊆ Y := insert_subset u (singleton_subset_iff.mpr w)
        rw [ite_eq_left k,inter_eq_left.mpr sub,card_pair (s.ne h)]
      rw [ite_eq_right k,add_zero]
      have hit : a ∈ Y ∨ b ∈ Y := by
        have no : a ∈ X → b ∉ X := fun u w => i a u b w h
        simp [Y];tauto
      rcases hit with u|u
      · exact card_pos.mpr ⟨a,mem_inter.mpr ⟨mem_insert_self ..,u⟩⟩
      exact card_pos.mpr ⟨b,mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _),u⟩⟩
  have hh := sum_le_sum pay
  rw [← degree_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,
    filter_mem_eq_inter,inter_eq_right.mpr (inside_sub D Y)] at hh
  have k := sum_le_card_nsmul Y (q D) _ (fun y _ => m y)
  rw [smul_eq_mul] at k
  exact hh.trans k

theorem missing_count (D : Ed V) (X : Finset V) (i : Indep D X) :
    #(cross X (univ \ X) \ D) + #D =
      #X * #(univ \ X) + #(inside D (univ \ X)) := by
  let Y := univ \ X
  have dis : Disjoint X Y := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)
  have eq : D \ cross X Y = inside D Y := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      have no : a ∈ X → b ∈ X → s(a,b) ∉ D := fun h k => i _ h _ k
      simp [Y];tauto
  have hh := card_sdiff_add_card_inter D (cross X Y)
  rw [eq] at hh
  have k := card_sdiff_add_card_inter (cross X Y) D
  rw [inter_comm, cross_size dis] at k
  change #(cross X Y \ D) + #D = #X * #Y + #(inside D Y)
  omega

end
end TuzaFive
