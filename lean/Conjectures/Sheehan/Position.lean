import Conjectures.Sheehan.Book

/-! # Joint degree order and catalogue identification -/

namespace Sheehan.Sheet
open Cube Finset Equiv

def ticket (n : ℕ) (d : Deg) :=
  n * 100000 + ((List.finRange 6).map (fun i => 7 ^ d i)).sum

def Block.tag (a : Block) := ticket a.bag.length a.d

def active : List Block := classes.drop 6

lemma tags_unique : (classes.map Block.tag).Nodup := by decide +kernel

lemma tag_inj {a b : Block} (ha : entries catalogue a) (hb : entries catalogue b)
    (e : a.tag = b.tag) : a = b :=
  List.inj_on_of_nodup_map tags_unique ((listed a).mp ha) ((listed b).mp hb) e

lemma from_active {a : Block} (ha : a ∈ active) : entries catalogue a :=
  (listed _).mpr (List.mem_of_mem_drop ha)

lemma ticket_move (n : ℕ) (d : Deg) (e : Rot) : ticket n (move e d) = ticket n d := by
  have eq (g : X → ℕ) : ((List.finRange 6).map g).sum = ∑ i, g i := by
    have hu : (List.finRange 6).toFinset = univ := by ext; simp
    rw [← hu,List.sum_toFinset _ (List.nodup_finRange _)]
  simp only [ticket,eq]
  exact congrArg (_ + ·) (e.symm.sum_comp (fun i => 7 ^ d i))

def Ordered (c r : Deg) :=
  ∀ i j, i < j → c i = c j → r i ≤ r j

private def score (r : Deg) := ∑ x : X, x.val * r x

private lemma improve (r : Deg) (i j : X) (h : i < j) (u : r j < r i) :
    score r < score (move (swap i j) r) := by
  have ne := h.ne
  let a := fun x : X => x.val * r x
  let b := fun x : X => x.val * move (swap i j) r x
  have eq : ∑ x ∈ (univ.erase i).erase j, a x = ∑ x ∈ (univ.erase i).erase j, b x := by
    apply sum_congr rfl
    intro x hx
    simp only [mem_erase] at hx
    simp [a,b,move,swap_apply_of_ne_of_ne hx.2.1 hx.1]
  change ∑ x, a x < ∑ x, b x
  have hj : j ∈ univ.erase i := by simp [ne.symm]
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ b (mem_univ i),
    ← add_sum_erase _ a hj,← add_sum_erase _ b hj,eq]
  have lt : i.val * r i + j.val * r j < i.val * r j + j.val * r i := by
    have dl := Nat.mul_lt_mul_of_pos_left u (show 0 < j.val - i.val from Nat.sub_pos_of_lt h)
    rw [Nat.sub_mul,Nat.sub_mul] at dl
    have h1 := Nat.mul_le_mul_right (r i) (show i.val ≤ j.val from h.le)
    have h2 := Nat.mul_le_mul_right (r j) (show i.val ≤ j.val from h.le)
    omega
  rw [← add_assoc,← add_assoc]
  apply Nat.add_lt_add_right
  simpa [a,b,move] using lt

/-- An orbit has a member whose second degree is sorted in every
colour class of the first input. -/
theorem order_exists (c r : Deg) :
    ∃ g, fixes c g ∧ Ordered c (move g r) := by
  classical
  let U := ((choices c 6).map rotation).toFinset
  have hh (g : Rot) : g ∈ U ↔ fixes c g := by
    simp only [U,List.mem_toFinset,List.mem_map]
    exact ⟨by rintro ⟨p,hp,rfl⟩; exact choices_fix hp,
      fun h => choices_complete (le_refl 6) h (by intro i hi; exact (Nat.not_le_of_lt i.isLt hi).elim)⟩
  have hn : U.Nonempty := ⟨1,(hh _).mpr (fun _ => rfl)⟩
  obtain ⟨g,hg,h⟩ := exists_max_image U (fun e => score (move e r)) hn
  have f := (hh _).mp hg
  refine ⟨g,f,?_⟩
  intro i j ij e
  by_contra! n
  have hs : swap i j * g ∈ U := (hh _).mpr
    (fun x => (fix_swap e.symm (g x)).trans (f x))
  exact (h _ hs).not_gt (improve (move g r) i j ij n)

def pad (B : Bag) (d : Deg) := B.card = 5 → ∃ i ∈ B, d i = 0

def Padded (a : Block) := pad a.boundary a.d

lemma pad_move (B : Bag) (d : Deg) (e : Rot) :
    pad (B.image e) (move e d) ↔ pad B d := by
  simp only [pad,card_image_of_injective B e.injective,exists_mem_image,move_at]

lemma rep_comm {p q : Prof} {a b : Block} {e : Rot} (hp : In a.main p) (hq : In b.main q)
    (d : Deg) : merge d p (push e q) = merge d (push e q) p := by
  obtain ⟨i,hi,rfl⟩ := hp
  obtain ⟨j,hj,rfl⟩ := hq
  obtain ⟨m,_,rfl⟩ := choices_complete (c := fun _ => 0) (g := e) (le_refl 6)
    (fun _ => rfl) (by intro i hi; exact (Nat.not_le_of_lt i.isLt hi).elim)
  rw [Panel.atCol,Panel.atCol,← turn_eval]
  exact merge_comm ..

end Sheehan.Sheet
