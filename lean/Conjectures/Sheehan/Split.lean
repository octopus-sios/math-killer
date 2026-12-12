import Conjectures.Sheehan.Prune

/-! # Independent checks for forget-stars and binary joins -/

namespace Sheehan
noncomputable section
open scoped Classical
open Finset

variable {V : Type} [DecidableEq V] {D : Library V} {B C : Finset V}
    {d r : V → ℕ} {p q : Profile V} {x : V} {K : Edges V}

/-- Only the surviving rows of the two operations need checking.
The forget-star check includes padding the output to B. -/
structure SplitClosed (D : Library V) : Prop where
  props : ∀ {B d p}, D B d p → (B : Finset V).card ≤ 5 ∧ (∀ x ∉ B, d x = 0) ∧
    Stable p ∧ Atomic p ∧ Supports Blue p
  start : ∀ B : Finset V, B.card ≤ 5 → Covered (D B 0) (table ∅ B)
  star : ∀ {B C : Finset V} {x : V} {r : V → ℕ} {K : Edges V} {q : Profile V},
    B.card ≤ 5 → C ⊆ B → x ∉ B → Simple K → (∀ e ∈ K, x ∈ e ∧ e ⊆ insert x C) →
    r x + deg K x = 4 → (∀ y, trim B (r + face K (insert x C)) y ≤ 4) →
    D (insert x C) r q →
    Covered (D B (trim B (r + face K (insert x C))))
      (screen B (rebag B (merge (r + face K (insert x C)) q (table K (insert x C)))))
  join : ∀ {B : Finset V} {d r : V → ℕ} {p q : Profile V},
    (∀ y, d y + r y ≤ 4) → (B.card = 5 → ∃ y ∈ B, r y = 0) →
    D B d p → D B r q → Covered (D B (d+r)) (screen B (merge (d+r) p q))
  final : ∀ e p, (e : Finset V).card = 2 → D e (rootDegree e) p →
      Gap (p (demand e 1)) ∧ Gap (p (demand e 2))

omit [DecidableEq V] in
private lemma transfer {A S : Profile V → Prop} (hp : Stable p) (atom : Atomic p)
    (hq : Covered A q) (close : ∀ a, A a → Covered S (merge d p a)) :
    Covered S (merge d p q) := by
  intro f hf
  let F (f : Sig V → ℕ) (u v : Sig V) :=
    if legal d (u.d + v.d) then f (fuse u v) else 0
  change SmallValue (p (fun u => q (F f u))) at hf
  obtain ⟨u,su,pu⟩ := atom _ hf
  obtain ⟨b,hb,_,_,pb,lb⟩ := hq (F f u) su
  refine (close b hb).trans (pu (fun u => b (F f u)) pb) ?_ hf
  exact fun g => hp (fun u => b (F g u)) (fun u => q (F g u)) (fun _ => lb _)

lemma SplitClosed.extProps (h : SplitClosed D) (a : extended D B d p) :
    B.card ≤ 5 ∧ Stable p ∧ Atomic p ∧ Supports Blue p := by
  rcases a with a | ⟨s,_,u,bu,_,rfl⟩
  · have := h.props a
    exact ⟨this.1,this.2.2⟩
  · exact ⟨s,fun _ _ h => h u,fun _ h => ⟨u,h,fun _ i => i⟩,
      fun _ i => ⟨u,bu,i,fun _ => le_rfl⟩⟩

lemma SplitClosed.valid (h : SplitClosed D) (a : extended D B d p) :
    B.card ≤ 5 ∧ ∀ x ∉ B, d x = 0 := by
  rcases a with a | ⟨s,z,_⟩
  · exact ⟨(h.props a).1,(h.props a).2.1⟩
  · exact ⟨s,z⟩

omit [DecidableEq V] in
private lemma dead_point {u : Sig V} (h : Dead B u) : Supports (Dead B) (point u) :=
  fun _ i => ⟨u,h,i,fun _ => le_rfl⟩

lemma SplitClosed.star_check (h : SplitClosed D)
    (s : B.card ≤ 5) (sc : C ⊆ B) (hx : x ∉ B) (simpK : Simple K)
    (shape : ∀ e ∈ K, x ∈ e ∧ e ⊆ insert x C)
    (full : r x + deg K x = 4) (lim : ∀ y, trim B (r + face K (insert x C)) y ≤ 4)
    (b : extended D (insert x C) r q) :
    Covered (extended D B (trim B (r + face K (insert x C))))
      (rebag B (merge (r + face K (insert x C)) q (table K (insert x C)))) := by
  obtain ⟨_,st,_,sp⟩ := h.extProps b
  have t := Supports.table_ok K (insert x C)
  refine screen_cover s (fun y hy => by simp [trim,hy]) (Supports.project_ok (sp.merge_ok t
    (fun _ _ a b _ => a.fuse_ok b)) (fun _ a => a.project_ok _))
    (stable_rebag (stable_merge st (stable_table _ _) _) _) ?_
  rcases b with b|⟨_,_,u,_,du,rfl⟩
  · exact h.star s sc hx simpK shape full lim b
  apply screen_dead
  intro f hf
  unfold rebag merge point at hf
  obtain ⟨v,hv,pv,lv⟩ := t _ hf
  split at pv
  · rename_i ok
    have ne : (fuse u v).d x ≠ 0 := by
      have hh := (ok x).2
      simp only [Pi.add_apply,face,ite_eq_left (mem_insert_self ..)] at hh
      change u.d x + v.d x ≠ 0
      omega
    refine ⟨_,(du.left hv).forget sc ne,pv,fun g => ?_⟩
    unfold rebag merge point
    apply le_trans _ (lv _)
    simp [ok,project]
  · omega

lemma SplitClosed.merge_check (h : SplitClosed D) (lim : ∀ y, d y + r y ≤ 4)
    (pad : B.card = 5 → ∃ y ∈ B, r y = 0)
    (a : extended D B d p) (b : extended D B r q) :
    Covered (extended D B (d+r)) (merge (d+r) p q) := by
  obtain ⟨s,st,_,sp⟩ := h.extProps a
  obtain ⟨_,st',_,sp'⟩ := h.extProps b
  refine screen_cover s (fun y hy => by simp [(h.valid a).2 y hy,(h.valid b).2 y hy])
    (sp.merge_ok sp' (fun _ _ a b _ => a.fuse_ok b))
    (stable_merge st st' _) ?_
  rcases a with a|⟨_,_,u,_,du,rfl⟩
  · rcases b with b|⟨_,_,v,_,dv,rfl⟩
    · exact h.join lim pad a b
    · exact screen_dead (sp.merge_ok (dead_point dv) (fun _ _ a b _ => b.right a)) _
  · exact screen_dead ((dead_point du).merge_ok sp' (fun _ _ a b _ => a.left b)) _

theorem SplitClosed.closed (h : SplitClosed D) : Closed (extended D) where
  start B hb := by
    intro f hf
    obtain ⟨u,hu,rest⟩ := h.start _ hb f hf
    exact ⟨u,.inl hu,rest⟩
  final e p he hp := by
    rcases hp with hp|⟨_,_,a,_,da,rfl⟩
    · exact h.final _ _ he hp
    · exact ⟨.inl (da.zero (by decide)),.inl (da.zero (by decide))⟩
  step := by
    intro B C x d r K sc hx simpK shape full lim p q a b
    obtain ⟨s,st,atom,sp⟩ := h.extProps a
    have mid := h.star_check s sc hx simpK shape full (fun y =>
      (Nat.le_add_left _ _).trans (lim y)) b
    refine transfer st atom mid ?_
    intro z hz
    refine h.merge_check lim ?_ a hz
    intro max
    have sz := (h.valid b).1
    rw [card_insert_of_notMem (fun cx => hx (sc cx))] at sz
    have ss : C ⊂ B := ⟨sc,fun sub => by have := card_le_card sub; omega⟩
    obtain ⟨y,yb,yc⟩ := (ssubset_iff_of_subset sc).mp ss
    have ny : y ∉ insert x C := by simp; grind
    exact ⟨y,yb,by simp [trim,face,ny,(h.valid b).2 y ny]⟩

end
end Sheehan
