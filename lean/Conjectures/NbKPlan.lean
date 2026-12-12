import Conjectures.NbKFlow

/-! A recursive reduction. It suffices to route in zones having no
single interior vertex separating their poles. The recursive steps
retain actual separating tiles, not just numerical savings. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block

def Fits (G : Net V) (S : Finset V) (p : Tile V) :=
  p.body ⊆ S ∧ ∀ z ∈ p.body, 3 ≤ deg G S z

theorem Fits.mono {p : Tile V} (h : Fits G X p) (sub : X ⊆ S) : Fits G S p := by
  refine ⟨h.1.trans sub,fun z hz => (h.2 z hz).trans (card_le_card ?_)⟩
  intro w hw
  exact mem_inter.mpr ⟨(mem_inter.mp hw).1,sub (mem_inter.mp hw).2⟩

/-- Count a tile only when its two global bridge cuts have been obtained. -/
def Plan (G : Net V) (s t : V) (S : Finset V) (a b : V) :=
  ∃ (k : ℕ) (P : Fin k → Tile V) (F : V → V → ℝ),
    Flow G S a b F ∧ G.Packing s t P ∧ (∀ i, Fits G S (P i)) ∧
    expense G S a b F + toll*((S.card : ℝ)-4*k) ≤ 2*S.card

theorem empty_plan {F : V → V → ℝ} (f : Flow G S a b F)
    (bound : expense G S a b F + toll*S.card ≤ 2*S.card) : Plan G s t S a b := by
  refine ⟨0, Fin.elim0,F,f,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i,?_⟩
  simpa using bound

theorem Plan.join (d : Split G S a b x X Y) (h : Zone G s t S a b)
    (p : Plan G s t X a x) (q : Plan G s t Y x b) : Plan G s t S a b := by
  obtain ⟨k,P,F,f,hp,fp,hf⟩ := p
  obtain ⟨m,Q,J,g,hq,fq,hg⟩ := q
  have hd (i : Fin k) (j : Fin m) : Disjoint (P i).body (Q j).body := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    have he := d.only ((fp i).1 hz) ((fq j).1 hz')
    subst z
    have hu := (hp.good i).degree hz
    unfold Net.d at hu
    have hu' : (G.N x).card ≤ 4 := by exact_mod_cast hu
    have h1 := (fp i).2 x hz
    have h2 := (fq j).2 x hz'
    have h3 := degree_sum d h
    omega
  let R : Fin k ⊕ Fin m → Tile V := Sum.elim P Q
  have good (i : Fin k ⊕ Fin m) : G.Good s t (R i) := by
    cases i with
    | inl i => exact hp.good i
    | inr i => exact hq.good i
  have fit (i : Fin k ⊕ Fin m) : Fits G S (R i) := by
    cases i with
    | inl i => exact (fp i).mono d.sub
    | inr i => exact (fq i).mono d.flip.sub
  have apart (i j : Fin k ⊕ Fin m) (hne : i ≠ j) : Disjoint (R i).body (R j).body := by
    rcases i with i|i <;> rcases j with j|j
    · exact hp.apart i j (fun he => hne (he ▸ rfl))
    · exact hd i j
    · exact (hd j i).symm
    · exact hq.apart i j (fun he => hne (he ▸ rfl))
  let e : Fin (k+m) ≃ Fin k ⊕ Fin m := finSumFinEquiv.symm
  refine ⟨k+m,fun i => R (e i), F+J,f.add g d,⟨fun _ => good _,
    fun _ _ hn => apart _ _ (e.injective.ne hn)⟩,fun _ => fit _,?_⟩
  have hs := card_union_add_card_inter X Y
  rw [d.union,d.inter,card_singleton] at hs
  have hh : (S.card : ℝ)+1 = X.card + (Y.card : ℝ) := by exact_mod_cast hs
  have hl := splice d h f g
  rw [Nat.cast_add]
  unfold toll at hf hg hl ⊢
  linarith only [hf,hg,hh,hl]

def Atomic (G : Net V) (S : Finset V) (a b : V) :=
  ∀ x ∈ S, x ≠ a → x ≠ b → G.walkIn (S.erase x) a b

theorem split_of_not_atomic (h : Zone G s t S a b) (ha : ¬Atomic G S a b) :
    ∃ x X Y, Split G S a b x X Y := by
  unfold Atomic at ha
  push Not at ha
  obtain ⟨x,hx,xa,xb,hn⟩ := ha
  let U := S.erase x
  let L := G.part U a
  have hm : a ∈ U := mem_erase.mpr ⟨Ne.symm xa,h.start⟩
  have hl : L ⊆ U := G.part_sub hm
  have hs : L ⊆ S := hl.trans (erase_subset _ _)
  have nx : x ∉ L := fun e => notMem_erase x S (hl e)
  have nb : b ∉ L := fun e => hn (G.mem_part.mp e)
  refine ⟨x,insert x L,S \ L,mem_insert_of_mem (G.part_self _ _),
    mem_sdiff.mpr ⟨h.stop,nb⟩,Ne.symm xa,Ne.symm xb,?_,?_,?_⟩
  · ext z
    simp only [mem_union,mem_insert,mem_sdiff]
    by_cases hz : z ∈ L
    · simp [hz,hs hz]
    by_cases he : z = x
    · subst z; simp [hx]
    simp [he,hz]
  · ext z
    simp only [mem_inter,mem_insert,mem_sdiff,mem_singleton]
    by_cases he : z = x
    · subst z; simp [hx,nx]
    tauto
  intro u hu v hv e
  rcases mem_insert.mp hu with he|hu
  · exact Or.inl he
  right
  by_contra hvx
  have hv' : v ∈ U := mem_erase.mpr ⟨hvx,(mem_sdiff.mp hv).1⟩
  have he : L = G.part U v :=
    (G.part_eq hu).trans (G.part_adj (hl hu) hv' e)
  exact (mem_sdiff.mp hv).2 (he.symm ▸ G.part_self _ _)

theorem reduceZone (base : ∀ (D : Finset V) (u v : V), Zone G s t D u v →
    Atomic G D u v → Plan G s t D u v) (h : Zone G s t S a b) : Plan G s t S a b := by
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    by_cases ha : Atomic G S a b
    · exact base S a b h ha
    obtain ⟨x,X,Y,d⟩ := split_of_not_atomic h ha
    exact Plan.join d h
      (ih X ⟨d.sub,fun h => d.out (h (d.flip.sub d.by'))⟩ (d.zone h))
      (ih Y ⟨d.flip.sub,fun h => d.flip.out (h (d.sub d.ax))⟩ (d.flip.zone h.flip).flip)

/-- The only remaining obligation is local: a zone with no interior
one-vertex separation. -/
def Local (V : Type*) [Fintype V] [DecidableEq V] :=
  ∀ (G : Net V) (s t : V) (S : Finset V) (a b : V), Zone G s t S a b →
    Atomic G S a b → Plan G s t S a b

theorem unmarked_of_local (base : Local V) : Unmarked V toll := by
  intro G s t h
  obtain ⟨k,P,F,hf,hp,_,cost⟩ := reduceZone (base G s t) (root_zone h)
  refine ⟨k,P,F,hp,hf.skew,hf.bal,?_⟩
  rw [card_univ] at cost
  unfold order
  linarith only [cost,root_budget h hf]

end Block
end Net
end NbK
