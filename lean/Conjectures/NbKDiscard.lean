import Conjectures.NbKRouting

/-! Removing marks from the two-terminal routing problem. Each marked
vertex has at most one incoming and one outgoing s-to-t bridge.
The proof intersects cuts; it needs no path API. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]
variable {G : Net V} {r : G.Regions ι}


variable {s t a b d : V}

theorem Bridge.reverse (h : G.Bridge s t a b) : G.Bridge t s b a := by
  obtain ⟨he,p,ps,pt,pa,pb,hv,hh⟩ := h
  refine ⟨G.sym he,fun x => 1-p x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pt]
  · simp [ps]
  · simp [pb]
  · simp [pa]
  · intro x
    rcases hv x with h|h <;> simp [h]
  · intro x y he hn
    exact (hh x y he (fun eq => hn (by simp [eq]))).symm

theorem Bridge.incoming (h : G.Bridge s t a b) (k : G.Bridge s t d b) : a = d := by
  by_contra hn
  obtain ⟨he,p,ps,pt,pa,pb,_,hp⟩ := h
  obtain ⟨hf,q,qs,qt,qd,qb,_,hq⟩ := k
  have ha : q a = 0 := by
    by_contra hz
    rcases hq _ _ he (by rwa [qb]) with ⟨h1,_⟩|⟨h1,_⟩
    · exact hn h1
    · exact G.simple a (h1.symm ▸ he)
  have hd : p d = 0 := by
    by_contra hz
    rcases hp _ _ hf (by rwa [pb]) with ⟨h1,_⟩|⟨h1,_⟩
    · exact hn h1.symm
    · exact G.simple d (h1.symm ▸ hf)
  have ht := G.conn (fun x => p x = 1 ∧ q x = 1) s ⟨ps,qs⟩ (by
    rintro x y ⟨hx,hx'⟩ hy
    constructor
    · by_contra hh
      rcases hp x y hy (by rwa [hx,ne_comm]) with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> linarith
    · by_contra hh
      rcases hq x y hy (by rwa [hx',ne_comm]) with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> linarith) t
  linarith [ht.1]

theorem Bridge.outgoing (h : G.Bridge s t a b) (k : G.Bridge s t a d) : b = d :=
  h.reverse.incoming k.reverse

private theorem hit_card {κ : Type*} [Fintype κ] {Z : Finset V}
    (f : κ → V) (hf : Function.Injective f) :
    (univ.filter (fun i => f i ∈ Z)).card ≤ Z.card := by
  classical
  rw [← card_image_of_injective _ hf]
  exact card_le_card (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2)

structure Packing {κ : Type*} (G : Net V) (s t : V) (P : κ → Tile V) : Prop where
  good : ∀ i, G.Good s t (P i)
  apart : ∀ i j, i ≠ j → Disjoint (P i).body (P j).body

namespace Packing
variable {κ : Type*} [Fintype κ] {P : κ → Tile V}

theorem coord (p : G.Packing s t P) (f : κ → V) (hf : ∀ i, f i ∈ (P i).body) :
    Function.Injective f := by
  intro i j he
  exact Classical.byContradiction fun h => disjoint_left.mp (p.apart i j h)
    (hf i) (he.symm ▸ hf j)

theorem l_inj (p : G.Packing s t P) : Function.Injective (fun i => (P i).l) := by
  intro i j he
  have hj := (p.good j).left
  change (P i).l = (P j).l at he
  rw [← he] at hj
  exact p.coord (fun i => (P i).a) (by intro; simp [Tile.body]) ((p.good i).left.outgoing hj)

theorem r_inj (p : G.Packing s t P) : Function.Injective (fun i => (P i).r) := by
  intro i j he
  have hj := (p.good j).right
  change (P i).r = (P j).r at he
  rw [← he] at hj
  exact p.coord (fun i => (P i).b) (by intro; simp [Tile.body]) ((p.good i).right.incoming hj)

theorem discard (p : G.Packing s t P) (Z : Finset V) :
    ∃ (m : ℕ) (Q : Fin m → Tile V), G.Packing s t Q ∧
      (∀ i, (Q i).Avoid Z) ∧ Fintype.card κ ≤ m + 6*Z.card := by
  classical
  let hit (f : κ → V) := univ.filter (fun i => f i ∈ Z)
  let A := hit (fun i => (P i).a)
  let B := hit (fun i => (P i).b)
  let U := hit (fun i => (P i).u)
  let D := hit (fun i => (P i).v)
  let L := hit (fun i => (P i).l)
  let R := hit (fun i => (P i).r)
  let bad := A ∪ B ∪ U ∪ D ∪ L ∪ R
  let rest := univ \ bad
  let e := (Fintype.equivFin ↥rest).symm
  let f (i : Fin (Fintype.card ↥rest)) := (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨_,fun i => P (f i),⟨fun i => p.good _,fun i j ne => p.apart _ _ (hf.ne ne)⟩,?_,?_⟩
  · intro i
    have hn : f i ∉ bad := (mem_sdiff.mp (e i).property).2
    simp only [bad,A,B,U,D,L,R,hit,mem_union,mem_filter,mem_univ,true_and,not_or] at hn
    simp only [Tile.Avoid,Tile.body,disjoint_insert_left,disjoint_singleton_left]
    tauto
  · have hA : A.card ≤ Z.card := hit_card _ (p.coord _ (by intro; simp [Tile.body]))
    have hB : B.card ≤ Z.card := hit_card _ (p.coord _ (by intro; simp [Tile.body]))
    have hU : U.card ≤ Z.card := hit_card _ (p.coord _ (by intro; simp [Tile.body]))
    have hD : D.card ≤ Z.card := hit_card _ (p.coord _ (by intro; simp [Tile.body]))
    have hL : L.card ≤ Z.card := hit_card _ p.l_inj
    have hR : R.card ≤ Z.card := hit_card _ p.r_inj
    have hc : bad.card ≤ 6*Z.card := by
      unfold bad
      linarith [card_union_le A B, card_union_le (A ∪ B) U, card_union_le (A ∪ B ∪ U) D,
        card_union_le (A ∪ B ∪ U ∪ D) L, card_union_le (A ∪ B ∪ U ∪ D ∪ L) R]
    rw [Fintype.card_coe, show rest = univ \ bad from rfl, card_sdiff_of_subset (subset_univ _),
      card_univ]
    omega

end Packing

def Unmarked (V : Type*) [Fintype V] [DecidableEq V] (c : ℝ) :=
  ∀ (G : Net V) (s t : V), s ≠ t →
  ∃ (ℓ : ℕ) (P : Fin ℓ → Tile V) (J : V → V → ℝ),
    G.Packing s t P ∧ G.Skew J ∧ (∀ a, G.div J a = unitSupply s t a) ∧
    G.budget J ≤ 2*order V - c*(order V-4*ℓ)

theorem routing_of_unmarked {c : ℝ} (hc : 0 ≤ c) (hu : Unmarked V c) :
    Routing V c (24*c) := by
  intro Q s t Z _ _ ne
  obtain ⟨ℓ,P,J,hp,sk,hd,cost⟩ := hu Q s t ne
  obtain ⟨m,R,hr,avoid,le⟩ := hp.discard Z
  rw [Fintype.card_fin] at le
  have le' : (ℓ : ℝ) ≤ m + 6*(Z.card : ℝ) := by exact_mod_cast le
  refine ⟨m,R,J,hr.good,avoid,hr.apart,sk,hd,?_⟩
  linarith only [cost,mul_le_mul_of_nonneg_left le' hc]

end Net
end NbK
