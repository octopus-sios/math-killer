import Conjectures.Sheehan.Split

/-! # Transport of profiles along a partial injection

Only the bag needs distinct names. In particular no injection of
the entire original graph into the label type is involved.
-/

namespace Sheehan
open Finset
noncomputable section
open scoped Classical

variable {V W : Type} [DecidableEq V] [DecidableEq W] {B C : Finset V} {f g : V → W}
    {d a : V → ℕ} {d' a' : W → ℕ} {s t : Sig V} {s' t' : Sig W}
    {p q : Profile V} {p' q' : Profile W}

structure DRel (B : Finset V) (f : V → W) (d : V → ℕ) (d' : W → ℕ) : Prop where
  eq : ∀ x ∈ B, d x = d' (f x)
  left : ∀ x ∉ B, d x = 0
  right : ∀ y ∉ B.image f, d' y = 0

structure SRel (B : Finset V) (f : V → W) (s : Sig V) (t : Sig W) : Prop where
  deg : DRel B f s.d t.d
  tests : ∀ (c : V → Bool) (e : W → Bool), (∀ x ∈ B, s.d x = 1 → c x = e (f x)) →
    ∀ r b, s.tests c r b ↔ t.tests e r b

def PRel (B : Finset V) (f : V → W) (p : Profile V) (q : Profile W) : Prop :=
  ∀ F G, (∀ s t, SRel B f s t → F s = G t) → p F = q G

omit [DecidableEq V] in
lemma DRel.add (h : DRel B f d d') (k : DRel B f a a') : DRel B f (d+a) (d'+a') :=
  ⟨fun x hx => by simp [h.eq x hx,k.eq x hx],
    fun x hx => by simp [h.left x hx,k.left x hx],
    fun y hy => by simp [h.right y hy,k.right y hy]⟩

lemma DRel.all (h : DRel B f d d') (k : DRel B f a a') (P : ℕ → ℕ → Prop) (hz : P 0 0) :
    (∀ x, P (d x) (a x)) ↔ ∀ y, P (d' y) (a' y) := by
  constructor
  · intro l y
    by_cases hy : y ∈ B.image f
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [← h.eq x hx,← k.eq x hx]
      exact l x
    · rwa [h.right y hy,k.right y hy]
  · intro l x
    by_cases hx : x ∈ B
    · rw [h.eq x hx,k.eq x hx]; exact l _
    · rwa [h.left x hx,k.left x hx]

lemma DRel.legal_iff (h : DRel B f d d') (k : DRel B f a a') :
    legal d a ↔ legal d' a' :=
  h.all k (fun x y => y ≤ 2 ∧ x ≤ y+2) (by decide)

lemma DRel.end_iff (h : DRel B f d d') (c m : V → Bool) (e n : W → Bool)
    (u : ∀ x ∈ B, d x = 1 → c x = e (f x)) (v : ∀ x ∈ B, m x = n (f x)) :
    (∀ x, d x = 1 → c x = m x) ↔ ∀ y, d' y = 1 → e y = n y := by
  constructor
  · intro l y hy
    have mem : y ∈ B.image f := by
      by_contra neg
      rw [h.right _ neg] at hy; contradiction
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    rw [← h.eq x hx] at hy
    rw [← u x hx hy,← v x hx,l x hy]
  · intro l x hx
    have mem : x ∈ B := by
      by_contra neg
      rw [h.left _ neg] at hx; contradiction
    rw [u x mem hx,v x mem,l _ ((h.eq _ mem).symm.trans hx)]

omit [DecidableEq V] in
lemma extendBits (inj : Set.InjOn f ↑B) (c : V → Bool) :
    ∃ e : W → Bool, ∀ x ∈ B, c x = e (f x) := by
  let e := fun y => decide (∃ x ∈ B, f x = y ∧ c x = true)
  refine ⟨e,fun x hx => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [e,decide_eq_true_eq]
  exact ⟨fun h => ⟨x,hx,rfl,h⟩,by rintro ⟨y,hy,eq,cy⟩; rwa [← inj hy hx eq]⟩

lemma SRel.fuse_ok (h : SRel B f s s') (k : SRel B f t t') (inj : Set.InjOn f ↑B) :
    SRel B f (fuse s t) (fuse s' t') := by
  have hd := h.deg.add k.deg
  refine ⟨hd,?_⟩
  intro c e u r b
  constructor
  · rintro ⟨m,i,j,l,o,hs,ht,hm,hr,hb⟩
    obtain ⟨n,v⟩ := extendBits inj m
    exact ⟨n,i,j,l,o,(h.tests m n (fun x hx _ => v x hx) _ _).mp hs,
      (k.tests m n (fun x hx _ => v x hx) _ _).mp ht,(hd.end_iff c m e n u v).mp hm,hr,hb⟩
  · rintro ⟨n,i,j,l,o,hs,ht,hm,hr,hb⟩
    exact ⟨n ∘ f,i,j,l,o,(h.tests _ n (fun _ _ _ => rfl) _ _).mpr hs,
      (k.tests _ n (fun _ _ _ => rfl) _ _).mpr ht,
      (hd.end_iff c (n ∘ f) e n u (fun _ _ => rfl)).mpr hm,hr,hb⟩

lemma PRel.merge_ok (h : PRel B f p p') (k : PRel B f q q')
    (inj : Set.InjOn f ↑B) (hd : DRel B f d d') :
    PRel B f (merge d p q) (merge d' p' q') := by
  intro F G H
  unfold merge
  apply h
  intro s s' hs
  apply k
  intro t t' ht
  simp only [hd.legal_iff (hs.deg.add ht.deg),H _ _ (hs.fuse_ok ht inj)]

omit [DecidableEq V] in
lemma PRel.demand_eq (h : PRel B f p p') (inj : Set.InjOn f ↑B) (n : ℕ) :
    p (demand B n) = p' (demand (B.image f) n) := by
  apply h
  intro s t st
  have e : single s.tests ↔ single t.tests := by
    constructor
    · intro a c hc
      exact a (c ∘ f) ((st.tests _ c (fun _ _ _ => rfl) _ _).mpr hc)
    · intro a c hc
      obtain ⟨m,hm⟩ := extendBits inj c
      exact a m ((st.tests _ m (fun x hx _ => hm x hx) _ _).mp hc)
  have d : (∀ x ∈ B, s.d x = n) ↔ ∀ y ∈ B.image f, t.d y = n := by
    simp only [forall_mem_image]
    exact forall_congr' fun x => forall_congr' fun hx => by rw [st.deg.eq x hx]
  simp only [demand,e,d]

variable {x : V}

lemma DRel.trim_ok (h : DRel (insert x C) f d d') (sub : C ⊆ B)
    (inj : Set.InjOn f ↑(insert x B)) :
    DRel B f (trim B d) (trim (B.image f) d') := by
  refine ⟨?_,fun y hy => by simp [trim,hy],fun y hy => by simp [trim,hy]⟩
  intro y hy
  simp only [trim,ite_eq_left hy,ite_eq_left (mem_image_of_mem f hy)]
  by_cases hm : y ∈ insert x C
  · exact h.eq y hm
  have hn : f y ∉ (insert x C).image f := by
    intro hv
    obtain ⟨z,hz,eq⟩ := mem_image.mp hv
    exact hm ((inj (insert_subset_insert x sub hz) (mem_insert_of_mem hy) eq) ▸ hz)
  rw [h.left y hm,h.right _ hn]

lemma PRel.move (h : PRel (insert x C) f p p') (k : PRel (insert x C) f q q')
    (hd : DRel (insert x C) f d d') (sub : C ⊆ B)
    (inj : Set.InjOn f ↑(insert x B)) (full : d x = 4) :
    PRel B f (rebag B (merge d p q)) (rebag (B.image f) (merge d' p' q')) := by
  intro F G H
  unfold rebag merge
  apply h
  intro s s' hs
  apply k
  intro t t' ht
  have rel := hs.fuse_ok ht (inj.mono (show (↑(insert x C) : Set V) ⊆ ↑(insert x B)
    from insert_subset_insert x sub))
  simp only [← hd.legal_iff (hs.deg.add ht.deg)]
  split
  · rename_i ok
    apply H
    refine ⟨rel.deg.trim_ok sub inj,?_⟩
    intro c e u
    apply rel.tests
    intro y hy h1
    rcases mem_insert.mp hy with hxy|yc
    · subst y
      have h2 := (ok x).2
      change s.d x + t.d x = 1 at h1
      rw [Pi.add_apply,full,h1] at h2
      omega
    exact u y (sub yc) (by simpa only [trim,ite_eq_left (sub yc)] using h1)
  · rfl

end
end Sheehan
