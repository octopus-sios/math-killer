import Conjectures.FiveRegular.Projection

namespace FiveRegular.Voltage

variable {V E A B : Type} [Fintype V] [Fintype E] [DecidableEq V]
  [DecidableEq E] [Fintype A] [DecidableEq A] [AddCommGroup A]
  [Fintype B] [DecidableEq B] [AddCommGroup B] (G : Graph V E) (s : E → A)

def port (v : V) (x : A) (e : E) := (e, if G.src e = v then x else x - s e)

omit [Fintype V] [DecidableEq E] in
theorem star (v : V) (x : A) :
    ((G.star v).toList.map (port G s v x)).Perm
      ((lift G s).star (v,x)).toList := by
  have inj : Function.Injective (port G s v x) := fun _ _ h => congrArg Prod.fst h
  apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map inj)
    (Finset.nodup_toList _)).mpr
  rintro ⟨e,j⟩
  rw [List.mem_map, Finset.mem_toList, Graph.mem_star]
  change _ ↔ (G.src e,j) = (v,x) ∨ (G.dst e,j + s e) = (v,x)
  simp only [port,Finset.mem_toList,Graph.mem_star,Prod.mk.injEq]
  have := G.loopless e
  have h : x - s e = j ↔ j + s e = x := by rw [sub_eq_iff_eq_add,eq_comm]
  constructor
  · rintro ⟨_,_,rfl,hj⟩
    split at hj <;> grind
  · intro h'
    exact ⟨e,by grind,rfl,by split <;> grind⟩

omit [DecidableEq E] in
theorem pullback (f : A →+ B)
    (h : (lift G (f ∘ s)).Colorable) : (lift G s).Colorable := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun z => c (z.1,f z.2), ?_⟩
  rintro ⟨v,x⟩ _
  refine ((star G s v x).symm.map _).trans ?_
  have hp := ((star G (f ∘ s) v (f x)).map c).trans (hc _ (Finset.mem_univ _))
  simpa only [List.map_map,Function.comp_def,port,apply_ite f,map_sub] using hp

/-- Count a boundary by the exceptional *ends*. In particular a nonzero
voltage within the selected sheet costs at most two exits. -/
theorem short (U : V → Prop) [DecidablePred U] (D : E → Prop)
    (nonempty : ∃ v, U v) (proper : (∃ v, ¬ U v) ∨ Nontrivial A)
    (X Y : Finset E) (small : X.card + Y.card ≤ 4)
    (left : ∀ e, U (G.src e) → e ∈ X ∨ U (G.dst e) ∧ D e)
    (right : ∀ e, U (G.dst e) → e ∈ Y ∨ U (G.src e) ∧ D e)
    (conn : (lift G s).Connected 5) : ¬ Flat G s D := by
  rintro ⟨w,hw⟩
  obtain ⟨u,hu⟩ := nonempty
  let T := Finset.univ.filter (fun z : V × A => U z.1 ∧ z.2 = w z.1)
  have ht (v : V) (i : A) : (v,i) ∈ T ↔ U v ∧ i = w v := by simp [T]
  have hp : T ≠ Finset.univ := by
    intro he
    have all (v : V) (i : A) := (ht v i).mp (he.symm ▸ Finset.mem_univ _)
    rcases proper with ⟨v,hv⟩ | hn
    · exact hv (all v 0).1
    · obtain ⟨a,ha⟩ := exists_ne (w u)
      exact ha (all u a).2
  have H := conn T ⟨(u,w u),(ht _ _).mpr ⟨hu,rfl⟩⟩ hp
  let l (e : E) := (e,w (G.src e))
  let r (e : E) := (e,w (G.dst e) - s e)
  have sub : (lift G s).cut T ⊆ X.image l ∪ Y.image r := by
    rintro ⟨e,i⟩ he
    rw [Graph.mem_cut] at he
    change ((G.src e,i) ∈ T ∧ (G.dst e,i + s e) ∉ T) ∨
      ((G.dst e,i + s e) ∈ T ∧ (G.src e,i) ∉ T) at he
    simp only [ht] at he
    rcases he with ⟨⟨a,b⟩,h⟩ | ⟨⟨a,b⟩,h⟩
    · rcases left e a with x | ⟨x,y⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,x,by simp [l,b]⟩)
      · exact (h ⟨x,by rw [b,hw e y]⟩).elim
    · rcases right e a with x | ⟨x,y⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨e,x,by simp [r,← b]⟩)
      · exact (h ⟨x,add_right_cancel (b.trans (hw e y).symm)⟩).elim
  have hh := (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  omega

end FiveRegular.Voltage
