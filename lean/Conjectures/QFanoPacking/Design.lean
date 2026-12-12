import Conjectures.QFanoPacking.Basic

/-! All statements in this file concern an actual design. The transfer
takes a universal section bound as input; the final module discharges it. -/

noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]

/-- A binary q-Fano design on a seven-space V. -/
structure Design (V : Space E) (D : Finset (Space E)) : Prop where
  seven : d V = 7
  sub : ∀ ⦃B⦄, B ∈ D → B ≤ V
  dim : ∀ ⦃B⦄, B ∈ D → d B = 3
  lines : ∀ ⦃L : Space E⦄, L ≤ V → d L = 2 → ∃! B, B ∈ D ∧ L ≤ B

/-- Geometric derived spread: in the quotient by p, any two distinct
spread lines span a solid containing five spread lines. We count upstairs
in its inverse image B ⊔ C. -/
def Alpha (D : Finset (Space E)) (p : E) :=
  ∀ B ∈ through D p, ∀ C ∈ through D p, B ≠ C →
    #(inside (through D p) (B ⊔ C)) = 5

variable {V H : Space E} {D : Finset (Space E)} {p : E}
lemma Design.pack (a : Design V D) : Packing V D := by
  refine ⟨a.sub,a.dim,?_⟩
  intro B b C c n
  by_contra! h
  obtain ⟨x,m,y,r,g⟩ := (one_lt_card (s := pts (B ⊓ C))).mp (by
    rw [cp]; have := Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ d (B ⊓ C) by omega)
    omega)
  obtain ⟨x0,xb,xc⟩ := mp.mp m
  obtain ⟨y0,yb,yc⟩ := mp.mp r
  have l := sup_le (ptl xb) (ptl yb)
  have f : y ∉ pt x := fun hy => g (unique_pt (dp x0).le (mp.mpr ⟨x0,self x⟩) (mp.mpr ⟨y0,hy⟩))
  exact n ((a.lines (l.trans (a.sub b)) (by rw [plus f,dp x0])).unique ⟨b,l⟩
    ⟨c,sup_le (ptl xc) (ptl yc)⟩)

lemma Design.pencil (a : Design V D) (hp : p ∈ pts V) {q : E} (hq : q ∈ pts V) (n : q ≠ p) :
    cnt (through D p) (q ∈ ·) = 1 := by
  obtain ⟨p0,pv⟩ := mp.mp hp
  obtain ⟨q0,qv⟩ := mp.mp hq
  have f : q ∉ pt p := fun h => n (unique_pt (dp p0).le (mp.mpr ⟨q0,h⟩) (mp.mpr ⟨p0,self p⟩))
  obtain ⟨B,⟨b,l⟩,_⟩ := a.lines (sup_le (ptl pv) (ptl qv)) (by rw [plus f,dp p0])
  refine le_antisymm (cle.mpr ?_) (cpos.mpr
    ⟨B,mt.mpr ⟨b,(le_sup_left.trans l : pt p ≤ B) (self p)⟩,
      (le_sup_right.trans l : pt q ≤ B) (self q)⟩)
  intro C c x G g y
  exact a.pack.same (mt.mp c).1 (mt.mp g).1 (mp.mpr ⟨q0,x,y⟩)
    (mp.mpr ⟨p0,(mt.mp c).2,(mt.mp g).2⟩) n

lemma Design.sec (a : Design V D) (h : H ≤ V) (e : d H = 6) :
    Section H (inside D H) := by
  refine ⟨⟨fun _ b => (mi.mp b).2,fun _ b => a.dim (mi.mp b).1,
    fun _ b _ c => a.pack.meet (mi.mp b).1 (mi.mp c).1⟩,e,?_⟩
  intro p hp
  have pv := pm h hp
  let T := through D p
  have c : ∀ U : Space E, U ≤ V → p ∈ pts U →
      ∑ B ∈ T, (2 ^ d (U ⊓ B) - 1 - 1) = 2 ^ d U - 1 - 1 := by
    intro U u v
    have r := flip ((pts U).erase p) T (fun q B => q ∈ B)
    have l : ∀ q ∈ (pts U).erase p, cnt T (q ∈ ·) = 1 := fun q w =>
      a.pencil pv (pm u (mem_erase.mp w).2) (mem_erase.mp w).1
    have m : ∀ B ∈ T, cnt ((pts U).erase p) (· ∈ B) = 2 ^ d (U ⊓ B) - 1 - 1 := by
      intro B b
      have j : ((pts U).erase p).filter (· ∈ B) = (pts (U ⊓ B)).erase p := by
        ext; simp; tauto
      rw [cnt,j,card_erase_of_mem (s:=pts (U ⊓ B)) (mp.mpr ⟨(mp.mp v).1,(mp.mp v).2,(mt.mp b).2⟩),cp]
    rw [se l,card_erase_of_mem v,cp,mul_one,sum_congr rfl m] at r
    exact r.symm
  have t := c V le_rfl pv
  rw [se (s:=T) (f:=fun B => 2 ^ d (V ⊓ B) - 1 - 1) (n:=6) (fun B b => by
    rw [inf_eq_right.mpr (a.sub (mt.mp b).1), a.dim (mt.mp b).1]; decide),a.seven] at t
  have r := c H h hp
  have m : ∀ B ∈ T, 2 ^ d (H ⊓ B) - 1 - 1 = 2 + (if B ≤ H then 1 else 0)*4 := by
    intro B b
    have w := (mt.mp b).1
    rw [inf_comm]; split
    · next f => rw [inf_eq_left.mpr f,a.dim w]; decide
    · next f =>
        have j := cut (a.sub w) h (by rw [a.seven,e]) f
        rw [a.dim w] at j
        rw [show d (B ⊓ H) = 2 by omega]; decide
  rw [sum_congr rfl m,sum_add_distrib,← sum_mul,ind T (· ≤ H),sum_const,smul_eq_mul,e] at r
  rw [show through (inside D H) p = T.filter (· ≤ H) by ext; simp [T]; tauto]
  change cnt T (· ≤ H) = 5
  omega

lemma Design.alpha_focal (a : Design V D) (h : H ≤ V) (e : d H = 6)
    (hp : p ∈ pts H) (g : Alpha D p) : p ∈ foc H (inside D H) := by
  have k := a.sec h e
  obtain ⟨B,b,C,c,n⟩ := one_lt_card.mp (show 1 < #(through (inside D H) p) by
    rw [k.five hp]; decide)
  obtain ⟨m,u⟩ := mt.mp b
  obtain ⟨j,v⟩ := mt.mp c
  have f := sup_le (k.sub m) (k.sub j)
  have i := low (mp.mpr ⟨(mp.mp hp).1,u,v⟩ : p ∈ pts (B ⊓ C))
  have r : d (B ⊔ C) = 5 := by
    have := k.meet m j n; have := df B C; rw [k.dim m,k.dim j] at this; omega
  have z : inside (through D p) (B ⊔ C) = inside (inside D H) (B ⊔ C) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro L w
      exact mi.mpr ⟨mi.mpr ⟨(mt.mp (mi.mp w).1).1,(mi.mp w).2.trans f⟩,(mi.mp w).2⟩
    · rw [k.inner f r, g B (mt.mpr ⟨(mi.mp m).1,u⟩) C (mt.mpr ⟨(mi.mp j).1,v⟩) n]
  refine mem_filter.mpr ⟨hp,B ⊔ C,f,r,(mp.mp hp).1,?_⟩
  intro L l q
  exact (mt.mp (mi.mp (z.symm ▸ (mi.mpr ⟨l,q⟩ : L ∈ inside (inside D H) (B ⊔ C)) :
    L ∈ inside (through D p) (B ⊔ C))).1).2

/-- Greedy subspace extension (dual Griesmer argument). -/
lemma step {A : Finset E} (s : A ⊆ pts V) (big : 36 ≤ #A) (e : d V = 7)
    {i a b : ℕ} (u : H ≤ V) (h : d H = i) (l : a ≤ cnt A (· ∈ H))
    (ok : 2^i < 128 ∧ 2^i ≤ 128 - 2^i ∧
      (b-1)*(128-2^i) < a*(128-2^i-2^i) + 36*2^i) :
    ∃ U : Space E, U ≤ V ∧ d U = i+1 ∧ b ≤ cnt A (· ∈ U) := by
  let T := vs V \ vs H
  have sub : ∀ {W : Space E}, H ≤ W → vs H ⊆ vs W :=
    fun w _ hx => mv.mpr (w (mv.mp hx))
  have ct : #T = 128 - 2^i := by rw [card_sdiff_of_subset (sub u),cv,cv,e,h]; rfl
  by_contra! no
  have m : ∀ x ∈ T, cnt A (· ∈ H ⊔ pt x) ≤ b-1 := by
    intro x hx
    obtain ⟨v,n⟩ := mem_sdiff.mp hx
    have := no (H ⊔ pt x) (sup_le u (ptl (mv.mp v))) (by rw [plus (show x ∉ H from fun v => n (mv.mpr v)),h])
    omega
  have r := sl m
  rw [flip T A (fun x y => y ∈ H ⊔ pt x),sum_const,smul_eq_mul,ct] at r
  have g : ∀ y ∈ A, (if y ∈ H then 1 else 0)*(128-2^i-2^i) + 2^i ≤
      cnt T (fun x => y ∈ H ⊔ pt x) := by
    intro y hy
    by_cases w : y ∈ H
    · have eq : T.filter (fun x => y ∈ H ⊔ pt x) = T :=
        filter_true_of_mem fun x _ => (le_sup_left : H ≤ H ⊔ pt x) w
      rw [cnt,eq,ct,ite_eq_left w]; omega
    · rw [ite_eq_right w,zero_mul,zero_add]
      let W := H ⊔ pt y
      have j : W ≤ V := sup_le u (ptl (mp.mp (s hy)).2)
      have z : #(vs W \ vs H) = 2^i := by
        rw [card_sdiff_of_subset (sub le_sup_left),cv,cv,plus w,h,pow_succ]; omega
      rw [← z]
      apply card_le_card
      intro x hx
      obtain ⟨v,n⟩ := mem_sdiff.mp hx
      have eq : H ⊔ pt x = W := de (sup_le le_sup_left (ptl (mv.mp v)))
        (by rw [plus (show x ∉ H from fun v => n (mv.mpr v)),show d W = _ from plus w])
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mv.mpr (j (mv.mp v)),n⟩,eq.symm ▸
        ((le_sup_right : pt y ≤ W) (self y))⟩
  have rr := (sl g).trans r
  rw [sum_add_distrib,← sum_mul,ind A (· ∈ H),sum_const,smul_eq_mul] at rr
  exact ok.2.2.not_ge ((add_le_add (Nat.mul_le_mul_right _ l) (Nat.mul_le_mul_right _ big)).trans
    (rr.trans_eq (mul_comm _ _)))

lemma griesmer {A : Finset E} (s : A ⊆ pts V) (e : d V = 7)
    (bound : ∀ H : Space E, H ≤ V → d H = 6 → cnt A (· ∈ H) ≤ 19) : #A ≤ 35 := by
  by_contra! big
  obtain ⟨_,u,h,l⟩ := step (b:=1) s big e bot_le ((dz _).mpr rfl) (Nat.zero_le _) (by decide)
  obtain ⟨_,u,h,l⟩ := step (b:=2) s big e u h l (by decide)
  obtain ⟨_,u,h,l⟩ := step (b:=4) s big e u h l (by decide)
  obtain ⟨_,u,h,l⟩ := step (b:=7) s big e u h l (by decide)
  obtain ⟨_,u,h,l⟩ := step (b:=12) s big e u h l (by decide)
  obtain ⟨U,u,h,l⟩ := step (b:=20) s big e u h l (by decide)
  exact (bound U u h).not_gt l

def alphas (V : Space E) (D : Finset (Space E)) := (pts V).filter (Alpha D)

theorem Design.transfer (a : Design V D)
    (bound : ∀ H : Space E, ∀ K, Section H K → #(foc H K) ≤ 19) :
    (#(alphas V D) ≤ 35 ∧ 92 ≤ #(pts V \ alphas V D)) ∧
    ∀ H : Space E, H ≤ V → d H = 6 → cnt (alphas V D) (· ∈ H) ≤ 19 := by
  have s : alphas V D ⊆ pts V := filter_subset _ _
  have g : ∀ H : Space E, H ≤ V → d H = 6 → cnt (alphas V D) (· ∈ H) ≤ 19 := by
    intro U u h
    refine le_trans (card_le_card ?_) (bound _ _ (a.sec u h))
    intro p hp
    obtain ⟨v,w⟩ := mem_filter.mp hp
    exact a.alpha_focal u h (mp.mpr ⟨(mp.mp (s v)).1,w⟩) (mem_filter.mp v).2
  have b := griesmer s a.seven g
  exact ⟨⟨b,by rw [card_sdiff_of_subset s,cp,a.seven]; omega⟩,g⟩
end QFanoPacking
