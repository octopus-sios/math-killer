import Conjectures.Sheehan.Local

/-!
# Six labels suffice

Five are visible at the output of a step. One extra label is enough
to refer to the forgotten centre. The induction extends a partial
injection afresh at each step, allowing arbitrary reuse in the interior.
-/

namespace Sheehan
open Finset
noncomputable section

variable {V : Type} [DecidableEq V] {B : Finset V} {f g : V → Fin 6}
    {d : V → ℕ} {p : Profile V}

lemma Generated.size {k} (h : Generated k B d p) : B.card ≤ k := by
  induction h with
  | start hb => exact hb
  | step _ _ _ _ _ _ _ _ ih _ => exact ih

private lemma fresh {x : V} (h : Set.InjOn f ↑B) (hb : B.card ≤ 5) (hx : x ∉ B) :
    ∃ g : V → Fin 6, Set.InjOn g ↑(insert x B) ∧ ∀ y ∈ B, g y = f y := by
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (s := B.image f) (t := univ) (by rw [card_image_of_injOn h,card_univ,Fintype.card_fin]; omega)
  let g := fun y => if y = x then z else f y
  have eq (y : V) (hy : y ∈ B) : g y = f y := by simp [g,show y ≠ x by grind]
  have ne (y : V) (hy : y ∈ B) : g x ≠ g y := by
    rw [eq y hy]
    exact fun e => hz (mem_image.mpr ⟨y,hy,by simpa [g] using e.symm⟩)
  refine ⟨g,?_,eq⟩
  intro u hu v hv e
  rcases mem_insert.mp hu with ux|ub <;> rcases mem_insert.mp hv with vx|vb
  · exact ux.trans vx.symm
  · exact (ne v vb (ux ▸ e)).elim
  · exact (ne u ub (vx ▸ e.symm)).elim
  · exact h ub vb (by rwa [← eq u ub,← eq v vb])

theorem Generated.six (h : Generated 5 B d p) (inj : Set.InjOn f ↑B) :
    ∃ d' p', Generated 5 (B.image f) d' p' ∧ DRel B f d d' ∧ PRel B f p p' := by
  induction h generalizing f with
  | @start B hb =>
    have t : LocalTo B ∅ := by simp [LocalTo]
    have rel := t.profiles inj
    have e : relabel f ∅ = ∅ := by simp [relabel]
    rw [e] at rel
    exact ⟨_,_,.start ((card_image_le).trans hb),⟨fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ => rfl⟩,rel⟩
  | @step B C x d r p q K a _ sc hx sk shape full lim ih jh =>
    obtain ⟨g,gi,agree⟩ := fresh inj a.size hx
    have bi : Set.InjOn g ↑B := gi.mono (by intro y hy; exact mem_insert_of_mem hy)
    have ci : Set.InjOn g ↑(insert x C) := gi.mono (insert_subset_insert x sc)
    obtain ⟨l,u,hu,ld,lp⟩ := ih bi
    obtain ⟨m,v,hv,md,mp⟩ := jh ci
    have inner : LocalTo (insert x C) K := fun e he => (shape e he).2
    have z := md.add (inner.faces ci)
    have out := ld.add (z.trim_ok sc gi)
    have move := mp.move (inner.profiles ci) z sc gi (by
      simp only [Pi.add_apply,face,ite_eq_left (mem_insert_self ..)]; exact full)
    have rel := lp.merge_ok move bi out
    have eq : B.image g = B.image f := image_congr (fun y hy => agree y hy)
    refine ⟨l + trim (B.image g) (m + face (relabel g K) ((insert x C).image g)),
      merge (l + trim (B.image g) (m + face (relabel g K) ((insert x C).image g))) u
        (rebag (B.image g) (merge (m + face (relabel g K) ((insert x C).image g)) v
          (table (relabel g K) ((insert x C).image g)))),?_,⟨fun y hy => by rw [← agree y hy]; exact out.eq y hy,
      out.left,by rw [← eq]; exact out.right⟩,?_⟩
    · have hlim := (out.all out (fun i _ => i ≤ 4) (by decide)).mp lim
      rw [← eq]
      rw [image_insert] at hv hlim ⊢
      refine .step hu hv (image_subset_image sc) ?_ ?_ ?_ ?_ hlim
      · intro hit
        obtain ⟨y,hy,e⟩ := mem_image.mp hit
        exact hx ((gi (mem_insert_of_mem hy) (mem_insert_self ..) e) ▸ hy)
      · intro e he
        obtain ⟨w,hw,rfl⟩ := mem_image.mp he
        rw [card_image_of_injOn (ci.mono (inner w hw)),sk w hw]
      · intro e he
        obtain ⟨w,hw,rfl⟩ := mem_image.mp he
        exact ⟨mem_image_of_mem _ (shape w hw).1,by
          rw [← image_insert]; exact image_subset_image (inner w hw)⟩
      · rw [← md.eq x (mem_insert_self ..),← (inner.degrees ci).eq x (mem_insert_self ..)]
        exact full
    · intro F G H
      exact rel F G (fun a b r => H a b (by
        refine ⟨⟨fun y hy => by rw [← agree y hy]; exact r.deg.eq y hy,r.deg.left,
          by rw [← eq]; exact r.deg.right⟩,?_⟩
        intro c e u
        exact r.tests c e (fun y hy hy' => by rw [agree y hy]; exact u y hy hy')))

theorem six_suffices (h : Exclusion (Fin 6)) : Exclusion V := by
  intro e p he hp
  obtain ⟨x,y,n,eq⟩ := card_eq_two.mp he
  let f := fun v : V => if v = x then (0 : Fin 6) else 1
  have inj : Set.InjOn f ↑e := by
    intro a ha b hb fab
    simp [eq] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all [f,Ne.symm n]
  obtain ⟨d,q,g,r,s⟩ := hp.six inj
  have u : d = rootDegree (e.image f) := by
    funext z
    by_cases hz : z ∈ e.image f
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      rw [← r.eq a ha]
      simp [rootDegree,ha,mem_image_of_mem f ha]
    · simp [rootDegree,hz,r.right z hz]
  rw [u] at g
  rw [s.demand_eq inj 1,s.demand_eq inj 2]
  exact h _ _ ((card_image_of_injOn inj).trans he) g

end
end Sheehan
