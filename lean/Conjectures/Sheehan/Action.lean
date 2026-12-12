import Conjectures.Sheehan.Sheet

/-! # Equivariance of the full closure test

The label permutation acts on a profile by push-forward. No hypothesis
of rigidity, canonical representative or unique orientation is needed.
-/

namespace Sheehan.Sheet
open Cube Finset
open scoped Classical

abbrev Rot := Equiv.Perm X
abbrev Deg := X → ℕ
abbrev Bag := Finset X
abbrev Prof := Profile X
variable (e f : Rot) (p q : Prof) (s t : Sig X) (d : Deg) (B : Bag)

def move (e : Rot) (d : Deg) : Deg := fun v => d (e.symm v)
def send (e : Rot) (s : Sig X) : Sig X :=
  ⟨move e s.d,fun c => s.tests (c ∘ e)⟩
def push (e : Rot) (p : Prof) : Prof := fun g => p (fun a => g (send e a))

@[simp] theorem move_id : move 1 d = d := rfl
@[simp] theorem send_id : send 1 s = s := rfl
@[simp] theorem push_id : push 1 p = p := rfl
theorem move_mul : move (e*f) d = move e (move f d) := rfl
theorem send_mul : send (e*f) s = send e (send f s) := rfl
theorem push_mul : push (e*f) p = push e (push f p) := rfl
theorem move_add (r : Deg) : move e (d+r) = move e d + move e r := rfl
@[simp] theorem move_at (x : X) : move e d (e x) = d x := by simp [move]
@[simp] theorem face_mem (x : X) : e x ∈ B.image e ↔ x ∈ B := by simp [mem_image]
@[simp] theorem send_at (x : X) : (send e s).d (e x) = s.d x := move_at ..

theorem move_trim : move e (trim B d) = trim (B.image e) (move e d) := by
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [trim]

theorem send_fuse : send e (fuse s t) = fuse (send e s) (send e t) := by
  unfold send fuse
  congr 1
  funext c r b
  apply propext
  constructor
  · rintro ⟨m,u,v,w,z,hm,hn,he,l,h⟩
    refine ⟨m ∘ e.symm,u,v,w,z,?_,?_,?_,l,h⟩
    · simpa [Function.comp_def] using hm
    · simpa [Function.comp_def] using hn
    · intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      simpa using he x
  · rintro ⟨m,u,v,w,z,hm,hn,he,l,h⟩
    exact ⟨m ∘ e,u,v,w,z,hm,hn,fun x => by simpa using he (e x),l,h⟩

theorem legal_move (r : Deg) : legal (move e d) (move e r) ↔ legal d r := by
  unfold legal
  exact ⟨fun h x => by simpa using h (e x),fun h x => h (e.symm x)⟩

theorem push_merge :
    push e (merge d p q) = merge (move e d) (push e p) (push e q) := by
  funext g
  unfold push merge
  apply congrArg p
  funext a
  apply congrArg q
  funext b
  have eq : legal (move e d) ((send e a).d + (send e b).d) ↔ legal d (a.d+b.d) :=
    legal_move e d (a.d+b.d)
  simp only [send_fuse,eq]

theorem push_rebag :
    push e (rebag B p) = rebag (B.image e) (push e p) := by
  funext g
  apply congrArg p
  funext a
  simp [send,move_trim]

theorem dead_move : Dead (B.image e) (send e s) ↔ Dead B s := by
  unfold Dead
  simp only [exists_mem_image,send_at]
  rfl

theorem blue_move : Blue (send e s) ↔ Blue s := by
  unfold Blue
  have eq : (∀ x, (send e s).d x = 0) ↔ ∀ x, s.d x = 0 :=
    ⟨fun h x => by simpa using h (e x),fun h y => h (e.symm y)⟩
  simp only [eq]
  rfl

theorem push_screen :
    push e (screen B p) = screen (B.image e) (push e p) := by
  funext g
  unfold push screen
  apply congrArg p
  funext a
  simp only [dead_move]

theorem stable_push {r : Prof} (h : Stable r) : Stable (push e r) :=
  fun _ _ ht => h _ _ (fun _ => ht _)

theorem atom_push {r : Prof} (h : Atomic r) : Atomic (push e r) := by
  intro g hg
  obtain ⟨a,ha,pa⟩ := h (fun a => g (send e a)) hg
  exact ⟨_,ha,fun k hk => pa (fun a => k (send e a)) hk⟩

theorem support_push {r : Prof} (h : Supports Blue r) : Supports Blue (push e r) := by
  intro g hg
  obtain ⟨a,ba,ha,pa⟩ := h (fun a => g (send e a)) hg
  exact ⟨_,(blue_move e a).mpr ba,ha,fun k => pa (fun a => k (send e a))⟩

theorem cover_push {S T : Prof → Prop} {r : Prof}
    (h : Covered S r) (incl : ∀ a, S a → T (push e a)) : Covered T (push e r) := by
  intro g hg
  obtain ⟨a,sa,ha,aa,pa,le⟩ := h (fun s => g (send e s)) hg
  exact ⟨_,incl a sa,stable_push e ha,atom_push e aa,pa,fun k => le (fun s => k (send e s))⟩

theorem send_of_related {a b} (r : SRel B e a b) : send e a = b := by
  cases b with
  | mk u v =>
    unfold send
    congr 1
    · funext y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [move_at]
      by_cases hx : x ∈ B
      · exact r.deg.eq x hx
      exact (r.deg.left x hx).trans (r.deg.right _ (by simpa using hx : e x ∉ B.image e)).symm
    · funext c i j
      exact propext (r.tests (c ∘ e) c (fun _ _ _ => rfl) i j)

theorem push_table {K : Edges X} (h : LocalTo B K) :
    push e (table K B) = table (relabel e K) (B.image e) := by
  funext g
  unfold push
  apply h.profiles (e.injective.injOn)
  intro a b r
  rw [send_of_related e B r]

theorem push_blank :
    push e (table ∅ B) = table ∅ (B.image e) := by
  simpa [relabel] using push_table e B (K := ∅) (by simp [LocalTo])

theorem move_face {K : Edges X} (h : LocalTo B K) :
    move e (face K B) = face (relabel e K) (B.image e) := by
  have r := h.faces e.injective.injOn
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [move_at]
  by_cases hx : x ∈ B
  · exact r.eq x hx
  exact (r.left x hx).trans (r.right _ (by simpa using hx : e x ∉ B.image e)).symm

end Sheehan.Sheet
