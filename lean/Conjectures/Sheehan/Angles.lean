import Conjectures.Sheehan.Position
import Conjectures.Sheehan.Void

/-! # The finite list of relative positions
Sort the right degrees on equivalent positions of the left. The
histogram of degrees identifies which catalogue block can supply a
right input. All comparisons are relative to the common bag. -/

namespace Sheehan.Sheet
open Cube Finset

def slot (a : Block) (i : X) :=
  if a.bag.contains i then List.range (5 - a.d i) else [0]

def vec (x y z u v : ℕ) : Deg := fun i =>
  match i.val with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => u
  | 4 => v
  | _ => 0

def raw (a : Block) : List Deg :=
  (slot a 0).flatMap fun x => (slot a 1).flatMap fun y =>
  (slot a 2).flatMap fun z => (slot a 3).flatMap fun u =>
  (slot a 4).map fun v => vec x y z u v

lemma mem_raw {a : Block} {r : Deg} (ha : entries catalogue a)
    (lim : ∀ i, a.d i + r i ≤ 4) (z : ∀ i ∉ a.boundary, r i = 0) : r ∈ raw a := by
  have s (i) : r i ∈ slot a i := by
    unfold slot
    split
    · have := lim i; rw [List.mem_range]; omega
    · rename_i h; simp [z i (by simpa [Block.boundary] using h)]
  have l := (fits ha).1
  have sz : a.size ≤ 5 := by
    by_contra! h
    have eq : a.boundary = univ := by
      ext i
      simp only [Block.boundary,Block.bag,List.mem_toFinset,List.mem_filter,
        List.mem_finRange,decide_eq_true_eq,mem_univ,true_and,iff_true]
      exact i.isLt.trans_le h
    rw [eq,card_univ,Fintype.card_fin] at l
    omega
  have t : r 5 = 0 := z _ (by simp [Block.boundary,Block.bag]; omega)
  unfold raw
  refine List.mem_flatMap.mpr ⟨_,s 0,List.mem_flatMap.mpr ⟨_,s 1,List.mem_flatMap.mpr
    ⟨_,s 2,List.mem_flatMap.mpr ⟨_,s 3,List.mem_map.mpr ⟨_,s 4,?_⟩⟩⟩⟩⟩
  funext i; fin_cases i <;> first | rfl | exact t.symm

def canPad (a : Block) (d : Deg) : Bool :=
  a.bag.length != 5 || a.bag.any (fun i => d i == 0)

lemma pad_iff (a : Block) (d : Deg) : canPad a d ↔ pad a.boundary d := by
  unfold canPad pad
  rw [bsize]
  simp [Block.boundary,List.any_eq_true]
  tauto

def stepOK (c r : Deg) (x y : X) := c x != c y || decide (r x ≤ r y)

def sorted (a : Block) (r : Deg) :=
  let c := paint a.boundary a.d
  stepOK c r 0 1 && stepOK c r 1 2 && stepOK c r 2 3 && stepOK c r 3 4

def angles (a : Block) :=
  (raw a).filter fun r =>
    sorted a r && canPad a r &&
    let t := ticket a.bag.length r
    (!canPad a a.d || decide (t ≤ a.tag)) && (active.map Block.tag).contains t

lemma mem_angles {a b : Block} {r : Deg}
    (ha : entries catalogue a) (hb : b ∈ active)
    (lim : ∀ x, a.d x + r x ≤ 4) (z : ∀ i ∉ a.boundary, r i = 0)
    (p : pad a.boundary r) (s : Ordered (paint a.boundary a.d) r)
    (num : ticket a.bag.length r = b.tag)
    (top : Padded a → b.tag ≤ a.tag) : r ∈ angles a := by
  have so (x y : X) (lt : x < y) : stepOK (paint a.boundary a.d) r x y := by
    unfold stepOK
    by_cases h : paint a.boundary a.d x = paint a.boundary a.d y
    · simp [h,s x y lt h]
    simp [h]
  refine List.mem_filter.mpr ⟨mem_raw ha lim z,?_⟩
  have ord : sorted a r := by
    unfold sorted
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨so _ _ (by decide),so _ _ (by decide)⟩,
      so _ _ (by decide)⟩,so _ _ (by decide)⟩
  have mem : b.tag ∈ active.map Block.tag := List.mem_map.mpr ⟨b,hb,rfl⟩
  simp only [Bool.and_eq_true,ord,pad_iff,p,num,List.contains_iff_mem,mem,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  by_cases u : Padded a
  · simp [top u]
  have no : canPad a a.d = false := Bool.eq_false_iff.mpr (mt (pad_iff _ _).mp u)
  simp [no]

structure Route where
  right : ℕ
  way : Moves
  answer : Offer

def meet (a : Block) (r : Deg) (w : Route) :=
  let b := catalogue w.right
  CheckDeg a.bag r b w.way &&
    binary catalogue a.bag (a.d + r) a.cloud (place b w.way) w.answer

def Swept (a : Block) := ∀ r ∈ angles a, ∃ w, meet a r w

lemma tag_image {a b : Block} {e : Rot} (h : b.boundary.image e = a.boundary) :
    ticket a.bag.length (move e b.d) = b.tag := by
  rw [ticket_move,← bsize,← h,card_image_of_injective _ e.injective,bsize]
  rfl

lemma meet_ok {a b : Block} {p q : Prof} {e : Rot} {w : Route}
    (hs : meet a (move e b.d) w) (hb : entries catalogue b)
    (eq : b.boundary.image e = a.boundary) (hp : In a.cloud p) (hq : In b.main q) :
    Covered (chosen catalogue a.boundary (a.d + move e b.d))
      (screen a.boundary (merge (a.d + move e b.d) p (push e q))) := by
  obtain ⟨tag,ok⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hB,hD⟩ := checkDeg_ok tag
  have same : b = catalogue w.right := tag_inj hb ⟨w.right,rfl⟩ (by
    rw [← tag_image eq,hD]; exact tag_image hB.symm)
  refine binary_ok ok hp ((in_place (off _)).mpr ?_)
  exact ⟨e,by rw [← same,eq]; rwa [← same] at hB,by rw [← same]; rwa [← same] at hD,
    q,by rwa [← same],rfl⟩

end Sheehan.Sheet
