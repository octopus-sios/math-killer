import Conjectures.FiveRegular.FivePairs

/-!
Symmetries of the distinct-matching test. Pull back both full
colorings and witnesses of flatness, tracking which edge copies
were deleted.
-/
namespace FiveRegular.Voltage.Quinary

open Cyclic (Vert Edge)

abbrev B := base false

def Lost (s : Edge → F) := distinctTest s ∧ ¬ Full false s

structure Tour where
  v : Vert → Vert
  e : Edge → Edge
  b : Edge → Edge

def rev (g : Tour) (e : Edge) : Bool := decide (g.v (B.src e) ≠ B.src (g.e e))

def Valid (g : Tour) :=
  (∀ v, ((row false v).map g.e).Perm (row false (g.v v))) ∧
  (∀ e, g.b (g.e e) = e ∧ (triple e ↔ triple (g.e e)) ∧ (core e ↔ core (g.e e)) ∧
    (if rev g e then (g.v (B.src e) = B.dst (g.e e) ∧ g.v (B.dst e) = B.src (g.e e))
     else (g.v (B.src e) = B.src (g.e e) ∧ g.v (B.dst e) = B.dst (g.e e)))) ∧
  (∀ e, g.e (g.b e) = e)

instance (g : Tour) : Decidable (Valid g) := by unfold Valid; infer_instance

def follow (g : Tour) (s : Edge → F) (e : Edge) :=
  if rev g (g.b e) then -s (g.b e) else s (g.b e)

theorem travel (s : Edge → F) (hs : Lost s) (g : Tour) (hg : Valid g) :
    Lost (follow g s) := by
  let t := follow g s
  have he (e) : t (g.e e) = if rev g e then -s e else s e := by
    unfold t follow
    rw [((hg.2.1 e).1)]
  have move (e) := (hg.2.1 e).2.2.2
  have flat (D U : Edge → Prop) (h : ∀ e, D e → U (g.e e)) (hu : Flat B t U) :
      Flat B s D := by
    obtain ⟨w,hw⟩ := hu
    refine ⟨w ∘ g.v,fun e hd => ?_⟩
    specialize hw _ (h e hd)
    rw [he] at hw
    have H := move e
    simp only [Function.comp_apply]
    split at H
    next r =>
      rw [H.1,H.2,← hw,ite_eq_left r]
      simp
    next r => rw [H.1,H.2,← hw,ite_eq_right r]
  refine ⟨⟨fun h => hs.1.1 (flat _ _ (fun e => (hg.2.1 e).2.1.mp) h),
    fun h => hs.1.2.1 (flat _ _ (fun e => (hg.2.1 e).2.2.1.mp) h),?_⟩,?_⟩
  · intro i j hi hj h
    have h₁ := (hg.2.1 (g.b i)).2.1
    have h₂ := (hg.2.1 (g.b j)).2.2.1
    rw [hg.2.2] at h₁ h₂
    apply hs.1.2.2 (g.b i) (g.b j) (h₁.mpr hi) (h₂.mpr hj)
    refine flat _ (except i j) ?_ h
    intro e he
    exact ⟨fun H => he.1 ((hg.2.1 e).1.symm.trans (congrArg g.b H)),
           fun H => he.2 ((hg.2.1 e).1.symm.trans (congrArg g.b H))⟩
  · rintro ⟨c,hc⟩
    apply hs.2
    refine ⟨fun e i => c (g.e e) (if rev g e then i + s e else i),fun v i => ?_⟩
    have H := (((hg.1 v).map (read false t c (g.v v) i))).trans (hc _ _)
    rw [List.map_map] at H
    apply List.Perm.trans _ H
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro e hm
    have hv := (order false v).mem_iff.mp hm
    rw [Finset.mem_toList,Graph.mem_star] at hv
    have M := move e
    have ne := B.loopless e
    have ne' := B.loopless (g.e e)
    change B.src e = v ∨ B.dst e = v at hv
    change c (g.e e) (if rev g e then (if B.src e = v then i else i - s e) + s e
      else if B.src e = v then i else i - s e) =
      c (g.e e) (if B.src (g.e e) = g.v v then i else i - t (g.e e))
    rw [he]
    split at M
    next r =>
      rcases hv with rfl|rfl <;> simp only [ M.1,M.2,r,ne,ne',
        ↓reduceIte,sub_neg_eq_add,sub_add_cancel]
    next r =>
      rcases hv with rfl|rfl <;> simp only [M.1,M.2,r,ne,ne',
        Bool.false_eq_true,↓reduceIte]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem multiply (s : Edge → F) (hs : Lost s) (a : F) (ha : a ≠ 0) :
    Lost (fun e => a * s e) := by
  have flat (D) (h : Flat B (fun e => a * s e) D) : Flat B s D := by
    obtain ⟨w,hw⟩ := h
    refine ⟨fun v => a⁻¹ * w v,fun e he => ?_⟩
    simp only [← hw e he, mul_add,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  refine ⟨⟨fun h => hs.1.1 (flat _ h), fun h => hs.1.2.1 (flat _ h),
    fun i j hi hj h => hs.1.2.2 i j hi hj (flat _ h)⟩,?_⟩
  rintro ⟨c,hc⟩
  apply hs.2
  refine ⟨fun e i => c e (a*i),fun v i => ?_⟩
  apply List.Perm.trans _ (hc v (a*i))
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro e _
  unfold read
  split <;> simp [mul_sub]

theorem changeOrigin (s : Edge → F) (hs : Lost s) (w : Vert → F) :
    Lost (fun e => w (B.src e) + s e - w (B.dst e)) := by
  have flat (D) (h : Flat B (fun e => w (B.src e) + s e - w (B.dst e)) D) : Flat B s D := by
    obtain ⟨v,hv⟩ := h
    refine ⟨fun u => v u + w u,fun e he => ?_⟩
    dsimp only
    rw [← hv e he,add_assoc,add_assoc,sub_add_cancel]
  exact ⟨⟨fun h => hs.1.1 (flat _ h),fun h => hs.1.2.1 (flat _ h),
    fun i j hi hj h => hs.1.2.2 i j hi hj (flat _ h)⟩,fun h => hs.2 (switch false s w _ (fun _ => rfl) h)⟩

end FiveRegular.Voltage.Quinary
