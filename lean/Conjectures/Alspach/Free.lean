import Conjectures.Alspach.Mix

/-! Turning two fans into the ability to expose an endpoint,
even while keeping a short list of other factors intact. -/

open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} {e : I → V → V → Prop} {W U D : Finset V}
    {p : V → I} {n E f : ℕ}

lemma Trail.pos {R : V → V → V → Prop} {x y : V} {s : Finset V}
    (h : Trail R x y s) (ne : y ≠ x) : s.Nonempty := by
  cases h with
  | nil => exact False.elim (ne rfl)
  | cons => exact insert_nonempty ..

def Loose (e : I → V → V → Prop) (W : Finset V) (p : V → I)
    (U : Finset V) (n : ℕ) (y : V) :=
  ∀ T : Finset I, p y ∉ T → #T ≤ n →
  ∃ S ⊆ W.image p, #S ≤ n ∧ p y ∈ S ∧ Disjoint S T ∧
    Pack e S ((U ∪ area W p S).erase y)

lemma expose (m : Active e W p) (hsize : 2*E+1 < #W) (hf : 4*n ≤ f)
    (dis : Disjoint U D) (dw : Disjoint (U ∪ D) W)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (ne : x ≠ y) (py : p y = p x)
    (forward : good (arc e W p U) W E f n x)
    (backward : good (flip (arc e W p D)) W E f n x) :
    Loose e W p (U ∪ D) (2*n) y := by
  intro T ny ct
  let g := area W p T
  have cg : #g ≤ f := (fiber_le m.fiber).trans (by omega)
  have nx : x ∉ g := by simp [g,area,← py,ny]
  obtain ⟨A,aw,ca,fw⟩ := forward g cg
  obtain ⟨B,bw,cb,bw'⟩ := backward g cg
  have ci : 1 < #(A ∩ B) := by
    have := card_le_card (union_subset aw bw)
    have := card_union_add_card_inter A B
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #((A ∩ B).erase x) by
    have := card_le_card (show A ∩ B ⊆ insert x ((A ∩ B).erase x) from by simp)
    have := this.trans (card_insert_le _ _)
    omega)
  obtain ⟨nz,hz⟩ := mem_erase.mp hz
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  obtain ⟨s,ps,cs⟩ := fw z za
  obtain ⟨t,pt,ct'⟩ := bw' z zb
  have su : s ⊆ U := ps.labels fun _ _ _ l => l.1.2.2.1
  have td : t ⊆ D := pt.labels fun _ _ _ l => l.1.2.2.1
  have walk : Trail (avoid (arc e W p (U ∪ D)) g) x x (s ∪ t) := by
    refine Trail.append (y := z) (ps.mono ?_) ((pt.reverse nx).mono ?_) (dis.mono su td)
    · rintro a b c ⟨⟨a',b',c',e'⟩,bg⟩
      exact ⟨⟨a',b',mem_union_left _ c',e'⟩,bg⟩
    · rintro a b c ⟨⟨a',b',c',e'⟩,bg⟩
      exact ⟨⟨a',b',mem_union_right _ c',e'⟩,bg⟩
  obtain ⟨S,hS,cS,hp,pack⟩ :=
    release dw hx nx hy ne py walk ((ps.pos nz).mono subset_union_left)
  refine ⟨S,hS.trans (image_mono p sdiff_subset),cS.trans ((card_union_le _ _).trans
    (by omega)),py.symm ▸ hp,disjoint_left.mpr ?_,pack⟩
  intro i hi ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (hS hi)
  exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,ht⟩)

variable [Fintype I] [Fintype V] {t a b : ℕ}
lemma loose_many {L i : ℕ} (h : Factors e) (m : Active e W p)
    (ht : 0 < t) (ha : 0 < a) (hl : 0 < L) (hb : b = L*a)
    (hf : 4*(2+2*i) ≤ f)
    (hs : 100000*t*b ≤ #W) (grow : #W ≤ L^i)
    (hn : Fintype.card V ≤ 2 * Fintype.card I + t*a)
    (mix : Rich e W p t a b (64*a*f))
    {U D : Finset V} (cu : #U = t) (cd : #D = t)
    (dis : Disjoint U D) (dw : Disjoint (U ∪ D) W) :
    ∃ B ⊆ W, #W ≤ #B + 1024*t*a ∧ ∀ y ∈ B, Loose e W p (U ∪ D) (2*(2+2*i)) y := by
  have ab : a ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ hl
  have aux {M : Finset V} (cm : #M = t) :
      Fans (arc e W p M) W (256*t*a) (512*t*b) f ∧
      Fans (flip (arc e W p M)) W (256*t*a) (512*t*b) f := by
    rw [← cm] at ht hn mix ⊢
    exact arcFans (U := M) h m ht hn ab (by omega) (by omega) mix
  let F := good (arc e W p U) W (512*t*b) f (2+2*i)
  let R := good (flip (arc e W p D)) W (512*t*b) f (2+2*i)
  have pos : 0 < 256*t*a := by positivity
  have size : L * (256*t*a) + 512*t*b ≤ #W := by
    apply le_trans _ hs
    rw [hb]
    nlinarith
  have badF : #(W.filter fun x => ¬ F x) < 256*t*a :=
    (aux cu).1.few_bad hl size pos (by omega) grow
  have badR : #(W.filter fun x => ¬ R x) < 256*t*a :=
    (aux cd).2.few_bad hl size pos (by omega) grow
  let J := (W.filter fun x => ¬ F x) ∪ (W.filter fun x => ¬ R x)
  let K := area W p (J.image p)
  have cj : #J ≤ 512*t*a := (card_union_le _ _).trans (by linarith)
  have ck : #K ≤ 1024*t*a := (fiber_le m.fiber).trans (by
    have : #(J.image p) ≤ 512*t*a := card_image_le.trans cj
    linarith)
  refine ⟨W \ K,sdiff_subset,card_le_card_sdiff_add_card.trans (Nat.add_le_add_left ck _),
    fun y hy => ?_⟩
  obtain ⟨yw,ny⟩ := mem_sdiff.mp hy
  obtain ⟨x,xw,px,ex⟩ := m.pair y yw
  have nx : x ∉ J := fun h' => ny (mem_filter.mpr ⟨yw,mem_image.mpr ⟨x,h',px⟩⟩)
  have ns : 2*(512*t*b)+1 < #W := by
    have pos' : 0 < t*b := Nat.mul_pos ht (ha.trans_le ab)
    linarith
  exact expose m ns hf dis dw xw yw (by rintro rfl; exact h.loop _ _ ex) px.symm
    (by by_contra nf; exact nx (mem_union_left _ (mem_filter.mpr ⟨xw,nf⟩)))
    (by by_contra nr; exact nx (mem_union_right _ (mem_filter.mpr ⟨xw,nr⟩)))

end Alspach
