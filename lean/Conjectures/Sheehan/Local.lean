import Conjectures.Sheehan.Rename

/-! # Transport of a star (or any edge set internal to the bag) -/

namespace Sheehan
open Finset
noncomputable section
open scoped Classical

variable {V W : Type} [DecidableEq V] [DecidableEq W] {B : Finset V}
    {f : V → W} {H K : Edges V}

def relabel (f : V → W) (K : Edges V) := K.image (Finset.image f)

def LocalTo (B : Finset V) (K : Edges V) := ∀ e ∈ K, e ⊆ B

omit [DecidableEq V] in
lemma LocalTo.sub (h : LocalTo B K) (hk : H ⊆ K) : LocalTo B H :=
  fun e he => h e (hk he)

private lemma same_image {A D : Type} [DecidableEq D] {S : Finset A} {u : A → D}
    (i : Set.InjOn u ↑S) {E F : Finset A} (a : E ⊆ S) (b : F ⊆ S)
    (e : E.image u = F.image u) : E = F := by
  ext x
  constructor
  · intro hx
    have := mem_image_of_mem u hx
    rw [e] at this
    obtain ⟨y,hy,eq⟩ := mem_image.mp this
    rwa [← i (b hy) (a hx) eq]
  · intro hx
    have := mem_image_of_mem u hx
    rw [← e] at this
    obtain ⟨y,hy,eq⟩ := mem_image.mp this
    rwa [← i (a hy) (b hx) eq]

omit [DecidableEq V] in
lemma LocalTo.inj (h : LocalTo B K) (i : Set.InjOn f ↑B) :
    Set.InjOn (Finset.image f) ↑K :=
  fun _ ha _ hb => same_image i (h _ ha) (h _ hb)

lemma LocalTo.degrees (h : LocalTo B K) (i : Set.InjOn f ↑B) :
    DRel B f (deg K) (deg (relabel f K)) := by
  constructor
  · intro x hx
    unfold deg relabel
    rw [filter_image,card_image_of_injOn (h.inj i |>.mono (by exact filter_subset _ _))]
    apply congrArg Finset.card
    ext e
    simp only [mem_filter,mem_image]
    exact ⟨fun ⟨hk,he⟩ => ⟨hk,x,he,rfl⟩,by
      rintro ⟨hk,y,ye,eq⟩
      exact ⟨hk,(i (h e hk ye) hx eq) ▸ ye⟩⟩
  · intro x hx
    exact deg_zero.mpr fun e he xe => hx (h e he xe)
  · intro y hy
    apply deg_zero.mpr
    intro e he ye
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact hy (image_subset_image (h a ha) ye)

lemma LocalTo.faces (h : LocalTo B K) (i : Set.InjOn f ↑B) :
    DRel B f (face K B) (face (relabel f K) (B.image f)) :=
  ⟨fun x hx => by simp [face,hx,mem_image_of_mem f hx,(h.degrees i).eq x hx],
    fun _ n => by simp [face,n],fun _ n => by simp [face,n]⟩

omit [DecidableEq V] in
private lemma mono_iff (h : LocalTo B K) {c : V → Bool} {d : W → Bool}
    (a : ∀ x ∈ B, c x = d (f x)) : MonoOn K c ↔ MonoOn (relabel f K) d := by
  constructor
  · intro m e he x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [← a v (h u hu hv),← a w (h u hu hw)]
    exact m u hu v hv w hw
  · intro m e he x hx y hy
    rw [a x (h e he hx),a y (h e he hy)]
    exact m _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)

private lemma seen_iff (h : LocalTo B K) (i : Set.InjOn f ↑B)
    {c : V → Bool} {d : W → Bool} (a : ∀ x ∈ B, c x = d (f x)) (b : Bool) :
    Seen K c b ↔ Seen (relabel f K) d b := by
  have hd := h.degrees i
  constructor
  · rintro ⟨x,hx,cx⟩
    have xb : x ∈ B := by by_contra n; rw [hd.left _ n] at hx; omega
    exact ⟨f x,by rwa [← hd.eq x xb],by rwa [← a x xb]⟩
  · rintro ⟨y,hy,dy⟩
    have yb : y ∈ B.image f := by by_contra n; rw [hd.right _ n] at hy; omega
    obtain ⟨x,hx,rfl⟩ := mem_image.mp yb
    exact ⟨x,by rwa [hd.eq x hx],by rwa [a x hx]⟩

lemma LocalTo.signatures (h : LocalTo B K) (i : Set.InjOn f ↑B) :
    SRel B f (sig K B) (sig (relabel f K) (B.image f)) := by
  refine ⟨h.faces i,?_⟩
  intro c d u r b
  have hd := h.degrees i
  have ends : ∀ x ∈ B, deg K x = 1 → c x = d (f x) :=
    fun x hx h1 => u x hx (by simp [sig,face,hx,h1])
  constructor
  · rintro ⟨m,hm,em,rm,bm⟩
    obtain ⟨n,v⟩ := extendBits i m
    exact ⟨n,(mono_iff h v).mp hm,(hd.end_iff c m d n ends v).mp em,
      rm.trans (seen_iff h i v _), bm.trans (seen_iff h i v _)⟩
  · rintro ⟨n,hn,en,rn,bn⟩
    have v : ∀ x ∈ B, (n ∘ f) x = n (f x) := fun _ _ => rfl
    exact ⟨n ∘ f,(mono_iff h v).mpr hn,(hd.end_iff c _ d n ends v).mpr en,
      rn.trans (seen_iff h i v _).symm,bn.trans (seen_iff h i v _).symm⟩

lemma LocalTo.profiles (h : LocalTo B K) (i : Set.InjOn f ↑B) :
    PRel B f (table K B) (table (relabel f K) (B.image f)) := by
  intro F G rel
  unfold table
  apply sum_bij (fun H _ => relabel f H)
  · intro H hh
    obtain ⟨s,t⟩ := mem_pieces.mp hh
    exact mem_pieces.mpr ⟨image_subset_image s,
      ((h.degrees i).legal_iff ((h.sub s).degrees i)).mp t⟩
  · intro X hx Y hy
    exact same_image (h.inj i) (mem_pieces.mp hx).1 (mem_pieces.mp hy).1
  · intro Y hy
    obtain ⟨s,t⟩ := mem_pieces.mp hy
    obtain ⟨X,hx,rfl⟩ := subset_image_iff.mp s
    exact ⟨X,mem_pieces.mpr ⟨hx,((h.degrees i).legal_iff ((h.sub hx).degrees i)).mpr t⟩,rfl⟩
  · exact fun H hH => rel _ _ ((h.sub (mem_pieces.mp hH).1).signatures i)

end
end Sheehan
