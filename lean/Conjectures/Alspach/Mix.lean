import Conjectures.Alspach.Geometry

/-! Two families of tests on the incidences of a partial matching.
Testing only seed-generated rectangles is sufficient for switching. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

lemma mem_nbr {X C : Type*} {R : X → X → C → Prop} {W : Finset X} {x y : X} :
    y ∈ nbr R W x ↔ y ∈ W ∧ ∃ c, R x y c := mem_filter
variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop}
    {W U : Finset V} {p : V → I} {t a b f : ℕ}


def hits (W : Finset V) (p : V → I) (X : Finset V) (Y : Finset I) :=
  W.filter fun x => x ∈ X ∧ p x ∈ Y

def Rich (e : I → V → V → Prop) (W : Finset V) (p : V → I) (t a b h : ℕ) :=
  ∀ (U : Finset V), #U = t →
  ∀ (P : Finset I) (Q : Finset V), #P ≤ b → #Q ≤ b →
  let X := P.biUnion (cols e U)
  let Y := Q.biUnion (rows e U)
  t*a*(t*b) ≤ 256 * (#X * #Y) → h < #(hits W p X Y)

lemma Rich.delete {W' : Finset V} {h h' : ℕ} (mix : Rich e W p t a b h)
    (budget : h' + #(W \ W') ≤ h) : Rich e W' p t a b h' := by
  intro U cu P Q cp cq X Y xy
  have sub : hits W p X Y ⊆ hits W' p X Y ∪ (W \ W') := by
    intro x hx
    by_cases hw : x ∈ W'
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,(mem_filter.mp hx).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hw⟩)
  have := (mix U cu P Q cp cq xy).trans_le ((card_le_card sub).trans (card_union_le _ _))
  omega

lemma seed_hit (h : Rich e W p (#U) a b (64*a*f))
    {P Q : Finset V} (wp : P ⊆ W) (wq : Q ⊆ W) (cp : #P ≤ b) (cq : #Q ≤ b)
    {i j : ℕ} (eq : i*j = a*b)
    (cx : #U*i ≤ 16 * #(P.biUnion fun x => cols e U (p x)))
    (cy : #U*j ≤ 16 * #(Q.biUnion (rows e U))) :
    64*a*f < #(P.biUnion (nbr (arc e W p U) W) ∩ Q.biUnion (nbr (flip (arc e W p U)) W)) := by
  let X := (P.image p).biUnion (cols e U)
  let Y := Q.biUnion (rows e U)
  have sub : (P.biUnion fun x => cols e U (p x)) ⊆ X := by
    intro v hv
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem p hx,hv⟩
  have prod : #U*a*(#U*b) ≤ 256*(#X*#Y) := calc
    _ = #U*i*(#U*j) := by
      rw [mul_mul_mul_comm,← eq,mul_mul_mul_comm]
    _ ≤ 16*#X*(16*#Y) := Nat.mul_le_mul (cx.trans (Nat.mul_le_mul_left _ (card_le_card sub))) cy
    _ = _ := by ring
  refine (h U rfl _ _ (card_image_le.trans cp) cq prod).trans_le (card_le_card ?_)
  intro x hx
  obtain ⟨hw,hX,hY⟩ := mem_filter.mp hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hX
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  obtain ⟨_,u,hu,ey⟩ := mem_filter.mp hx
  obtain ⟨z,hz,hz'⟩ := mem_biUnion.mp hY
  obtain ⟨_,v,hv,ez⟩ := mem_filter.mp hz'
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨y,hy,mem_nbr.mpr ⟨hw,u,wp hy,hw,hu,ey⟩⟩,
    mem_biUnion.mpr ⟨z,hz,mem_nbr.mpr ⟨hw,v,hw,wq hz,hv,ez⟩⟩⟩

lemma arcFans (h : Factors e) (m : Active e W p) (ht : 0 < #U)
    (hn : Fintype.card V ≤ 2 * Fintype.card I + #U*a)
    (ha : a ≤ b) (hb : 0 < b) (hf : 0 < f)
    (mix : Rich e W p (#U) a b (64*a*f)) :
    Fans (arc e W p U) W (256*#U*a) (512*#U*b) f ∧
    Fans (flip (arc e W p U)) W (256*#U*a) (512*#U*b) f := by
  have ff := wideF h m U
  have rr := wideR h hn U W
  constructor
  · refine Bridges.fans ?_ hb hf ?_ ?_
    · intro A hA cA
      obtain ⟨P,hP,cP,gP⟩ := ff.seeds ht (Nat.zero_le _) hA cA
      refine ⟨P,hP,cP,fun B hB cB => ?_⟩
      obtain ⟨Q,hQ,cQ,gQ⟩ := rr.seeds ht (Nat.mul_le_mul_left _ ha) hB cB
      exact ⟨Q,hQ,cQ,seed_hit mix (hP.trans hA) (hQ.trans hB) (cP.trans ha) cQ rfl gP gQ⟩
    · intro x c
      refine le_trans (card_le_card (t := univ.filter (e (p x) c)) ?_) ((h.deg ..).le.trans (by decide))
      exact fun _ hy => mem_filter.mpr ⟨mem_univ _,h.sym (mem_filter.mp hy).2.2.2.2⟩
    · intro x
      apply le_trans _ ((h.c_col U (p x)).trans (show #U * 2 ≤ 4 * #U by omega))
      apply card_le_card
      intro y hy
      obtain ⟨_,u,_,_,hu,ey⟩ := mem_nbr.mp hy
      exact mem_filter.mpr ⟨mem_univ _,u,hu,ey⟩
  · refine Bridges.fans ?_ hb hf ?_ ?_
    · intro A hA cA
      obtain ⟨P,hP,cP,gP⟩ := rr.seeds ht le_rfl hA cA
      refine ⟨P,hP,cP,fun B hB cB => ?_⟩
      obtain ⟨Q,hQ,cQ,gQ⟩ := ff.seeds ht (Nat.zero_le _) hB cB
      refine ⟨Q,hQ,cQ,?_⟩
      rw [inter_comm]
      exact seed_hit mix (hQ.trans hB) (hP.trans hA) cQ (cP.trans ha) (mul_comm b a) gQ gP
    · intro x c
      have sub : (W.filter fun y => flip (arc e W p U) x y c) ⊆
          area W p (univ.filter fun i => e i x c) := by
        intro y hy
        exact mem_filter.mpr ⟨(mem_filter.mp hy).1,mem_filter.mpr
          ⟨mem_univ _,(mem_filter.mp hy).2.2.2.2⟩⟩
      exact (card_le_card sub).trans ((fiber_le m.fiber).trans (by have := h.unique_card x c; omega))
    · intro x
      have sub : nbr (flip (arc e W p U)) W x ⊆ area W p (rows e U x) := by
        intro y hy
        obtain ⟨hw,u,_,_,hu,ey⟩ := mem_nbr.mp hy
        exact mem_filter.mpr ⟨hw,mem_filter.mpr ⟨mem_univ _,u,hu,ey⟩⟩
      exact (card_le_card sub).trans ((fiber_le m.fiber).trans (by have := h.c_row U x; omega))

end Alspach
