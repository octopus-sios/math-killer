import Conjectures.Sheehan.Expand
import Conjectures.Sheehan.Orbit
import Conjectures.Sheehan.Product

/-! # Factored stabilizer panels

At a point with k choices, permute the already assembled panel k
ways. The number of row permutations is additive over levels even
though the number of columns is multiplicative.
-/

namespace Sheehan.Sheet
open Cube Finset

def group (p : Panel) (c : Colouring) : ℕ → Panel
  | 0 => p
  | n+1 =>
      let i : X := ⟨n % 6,by omega⟩
      stack (group p c n) ((options c i).map (fun j => kick i j []))

lemma group_spec {p : Panel} {q : Prof} {n} {c : Colouring} :
    In (group p c n) q ↔ ∃ ps ∈ choices c n, ∃ r, In p r ∧ push (rotation ps) r = q := by
  induction n generalizing q with
  | zero => simp [group,choices,rotation]
  | succ n ih =>
    rw [group,in_stack,choices]
    constructor
    · rintro ⟨w,hw,u,hu,rfl⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      obtain ⟨ps,hps,r,hr,rfl⟩ := ih.mp hu
      refine ⟨_,List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨ps,hps,rfl⟩⟩,r,hr,?_⟩
      rw [kick_rot,kick_rot,rotation,mul_one,push_mul]
    · rintro ⟨ps,hps,r,hr,rfl⟩
      obtain ⟨j,hj,hps⟩ := List.mem_flatMap.mp hps
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hps
      refine ⟨_,List.mem_map.mpr ⟨j,hj,rfl⟩,_,ih.mpr ⟨u,hu,r,hr,rfl⟩,?_⟩
      rw [kick_rot,kick_rot,rotation,mul_one,push_mul]

/-- Colour 0 means absent; positive colours are the degree plus one. -/
def paint (B : Bag) (d : Deg) (x : X) := if x ∈ B then d x + 1 else 0

def Block.cloud (a : Block) : Panel := group a.main (paint a.boundary a.d) 6

lemma cloud_spec {a : Block} {q : Prof} :
    In a.cloud q ↔ ∃ g, fixes (paint a.boundary a.d) g ∧ ∃ p, In a.main p ∧ push g p = q := by
  rw [Block.cloud,group_spec,← in_stack]
  exact in_spread

lemma paint_move (B : Bag) (d : Deg) (e : Rot) :
    paint (B.image e) (move e d) = move e (paint B d) := by
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [move_at]
  simp [paint]

lemma fixes_of {B : Bag} {d : Deg} {e : Rot} (hb : B.image e = B) (hd : move e d = d) :
    fixes (paint B d) e := by
  intro i
  have eq := congrFun (paint_move B d e) (e i)
  rwa [hb,hd,move_at] at eq

lemma fixes_props {B : Bag} {d : Deg} {e : Rot} (off : ∀ i ∉ B, d i = 0)
    (h : fixes (paint B d) e) : B.image e = B ∧ move e d = d := by
  have mem (i : X) : e i ∈ B ↔ i ∈ B := by
    have := h i
    unfold paint at this
    split_ifs at this <;> tauto
  constructor
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [face_mem,mem]
  · funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [move_at]
    by_cases h' : x ∈ B
    · have eq := h x
      simp only [paint,ite_eq_left h',ite_eq_left ((mem x).mpr h')] at eq
      omega
    rw [off x h',off (e x) (mt (mem x).mp h')]

variable {L : Book} {a : Block} {B : Bag} {d : Deg} {p : Prof} {e : Rot}

/-- All orientations with the specified boundary and degree vector. -/
def place (a : Block) (r : Moves) : Panel := permutePanel a.cloud r

theorem in_place {r : Moves} (off : ∀ i ∉ a.boundary, a.d i = 0) :
    In (place a r) p ↔ ∃ g : Rot, a.boundary.image g = a.boundary.image (rotation r) ∧
      move g a.d = move (rotation r) a.d ∧ ∃ q, In a.main q ∧ push g q = p := by
  rw [place,in_turn]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨g,hg,q,hq,rfl⟩ := cloud_spec.mp hu
    obtain ⟨hb,hd⟩ := fixes_props off hg
    exact ⟨rotation r * g,by rw [← image_mul,hb],by rw [move_mul,hd],q,hq,rfl⟩
  · rintro ⟨g,hb,hd,q,hq,rfl⟩
    let u := (rotation r)⁻¹ * g
    have eq : fixes (paint a.boundary a.d) u := by
      apply fixes_of
      · unfold u; rw [← image_mul,hb,image_mul,inv_mul_cancel]; simp
      · unfold u; rw [move_mul,hd,← move_mul,inv_mul_cancel,move_id]
    refine ⟨_,cloud_spec.mpr ⟨u,eq,q,hq,rfl⟩,?_⟩
    rw [← push_mul]
    simp [u]

theorem place_book {r : Moves} (off : ∀ i ∉ a.boundary, a.d i = 0)
    (ha : L a) (hp : In (place a r) p) :
    library L (a.boundary.image (rotation r)) (move (rotation r) a.d) p := by
  obtain ⟨g,hg⟩ := (in_place off).mp hp
  exact ⟨a,ha,g,hg⟩

end Sheehan.Sheet
