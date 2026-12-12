import Conjectures.TuzaFive.Threshold

/-! ## Two consequences of near-tight rounding -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

variable {g : Sym2 V → ℝ} {err : ℝ} {M L R : Ed V} {A B : Finset V}

structure Tight (G : Ed V) (g : Sym2 V → ℝ) (err : ℝ) : Prop where
  clean : Clean G g err
  thin : Thin G g err
  simple : Simple G
  count : (#G:ℝ) ≤ #(light G g) + (cv G:ℝ) + 2000*err

theorem Tight.keep (h : Tight G g err) (a : H ⊆ middle G g) (f : Ed V)
    (no : ∀ i j k, s(i,j) ∈ H → s(i,k) ∈ H → s(j,k) ∉ (light G g \ f ∪ H)) :
    (#H : ℝ) ≤ #f + 2001*err := by
  let L := light G g
  let K := L \ f ∪ H
  have sub : K ⊆ G := union_subset (sdiff_subset.trans (filter_subset _ _)) (a.trans (filter_subset _ _))
  have dj : Disjoint (L \ f) H := by
    refine disjoint_left.mpr ?_
    intro e k m
    exact (mem_filter.mp (mem_sdiff.mp k).1).2.not_ge (mem_filter.mp (a m)).2.1
  have cheap : Cheap K g := by
    intro x y z xy xz yz
    have low (e) (k : e ∈ K) : g e < 1/10 ∨ e ∈ H :=
      (mem_union.mp k).imp_left fun (t : e ∈ L \ f) => (mem_filter.mp (mem_sdiff.mp t).1).2
    have up (e) (k : e ∈ H) : g e < 3/5 := (mem_filter.mp (a k)).2.2
    rcases low _ xy with b|b <;> rcases low _ xz with c|c
    · rcases low _ yz with r|r
      · linarith
      linarith [up _ r]
    · rcases low _ yz with r|r
      · linarith [up _ c]
      exact (no z x y (rev c) (rev r) xy).elim
    · rcases low _ yz with r|r
      · linarith [up _ b]
      exact (no y x z (rev b) r xz).elim
    exact (no _ _ _ b c yz).elim
  have t := h.clean K sub cheap
  unfold K at t
  rw [card_union_of_disjoint dj,Nat.cast_add] at t
  have e : (#L : ℝ) ≤ #(L \ f) + (#f:ℝ) := by
    have := card_sdiff_add_card_inter L f
    have := card_le_card (show L ∩ f ⊆ f from inter_subset_right)
    exact_mod_cast (show #L ≤ #(L \ f) + #f by omega)
  unfold L at *
  linarith [h.count]

theorem Tight.single (h : Tight G g err) (U : Finset V) :
    (#(inside (middle G g) U):ℝ) ≤ 2* #(inside (light G g) U) + 4002*err := by
  let M := inside (middle G g) U
  have sub : M ⊆ middle G g := inside_sub _ _
  obtain ⟨X,p⟩ := half_cut (h.simple.mono (sub.trans (filter_subset _ _)))
  have eq := h.keep (show outside M X ⊆ middle G g from inter_subset_left.trans sub)
    (inside (light G g) U) (by
      intro i j k ij ik e
      obtain ⟨a,u⟩ := mem_outside.mp ij
      obtain ⟨b,v⟩ := mem_outside.mp ik
      rcases mem_union.mp e with l|m
      · exact (mem_sdiff.mp l).2 (mem_inside.mpr
          ⟨(mem_sdiff.mp l).1,(mem_inside.mp a).2.2,(mem_inside.mp b).2.2⟩)
      exact (mem_outside.mp m).2 (by tauto))
  have y : (#M:ℝ) ≤ 2* #(outside M X) := by exact_mod_cast p
  unfold M at *
  linarith

theorem Tight.links (h : Tight G g err) (dj : Disjoint A B) :
    (#(Links (middle G g) B A):ℝ) ≤ #(inside (light G g) A) + (#B:ℝ)^2 + 2001*err := by
  let M := middle G g
  let L := light G g
  let H := Links M B A
  have sub : H ⊆ M := by
    intro e k
    obtain ⟨i,hi,t⟩ := mem_biUnion.mp k
    obtain ⟨j,hj,rfl⟩ := mem_image.mp t
    exact (mem_A.mp hj).1
  have ends (i j) (e : s(i,j) ∈ H) : i ∈ A ∧ j ∈ B ∨ i ∈ B ∧ j ∈ A := by
    obtain ⟨u,hu,t⟩ := mem_biUnion.mp e
    obtain ⟨v,hv,eq⟩ := mem_image.mp t
    have := (mem_A.mp hv).2
    have := Sym2.eq_iff.mp eq
    grind only
  have no (i j) (a : i ∈ A) (b : j ∈ A) : s(i,j) ∉ H := fun k =>
    (ends _ _ k).elim (fun h => disjoint_left.mp dj b h.2) (fun h => disjoint_left.mp dj a h.1)
  have no' (i j) (a : i ∈ B) (b : j ∈ B) : s(i,j) ∉ H := fun k =>
    (ends _ _ k).elim (fun h => disjoint_right.mp dj a h.1) (fun h => disjoint_right.mp dj b h.2)
  have keep := h.keep sub (inside L A ∪ inside L B) (by
    intro i j k p q e
    have hh : (j ∈ A ∧ k ∈ A) ∨ (j ∈ B ∧ k ∈ B) := by
      have := ends _ _ p;have := ends _ _ q
      have d : i ∈ A → i ∉ B := fun a => disjoint_left.mp dj a
      tauto
    rcases mem_union.mp e with a|a
    · obtain ⟨r,n⟩ := mem_sdiff.mp a
      exact n (mem_union.mpr (hh.imp (fun t => mem_inside.mpr ⟨r,t⟩)
        (fun t => mem_inside.mpr ⟨r,t⟩)))
    exact hh.elim (fun t => no _ _ t.1 t.2 a) (fun t => no' _ _ t.1 t.2 a))
  have z : inside L B ⊆ Links L B B := by
    intro e k
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨e,x,y⟩ := mem_inside.mp k
      exact inLinks e x y
  have lim : (#(inside L A ∪ inside L B) : ℝ) ≤ #(inside L A) + (#B:ℝ)^2 := by
    rw [sq]
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card z).trans
      (links_size (fun _ _ => card_le_card inter_subset_right))) _)
  exact keep.trans (add_le_add lim le_rfl)

theorem Tight.neighborhood (h : Tight G g err) (x : V)
    (a : A ⊆ nb (light G g) x) :
    (#(inside (light G g) A) : ℝ) ≤ err := by
  apply h.thin x _ ((inside_sub _ _).trans (filter_subset _ _))
  intro i j e
  obtain ⟨q,b,c⟩ := mem_inside.mp e
  obtain ⟨xi,m⟩ := mem_filter.mp (mem_nb.mp (a b))
  obtain ⟨xj,n⟩ := mem_filter.mp (mem_nb.mp (a c))
  exact ⟨xi,xj,by linarith [(mem_filter.mp q).2]⟩

end Smooth
end TuzaFive
end
