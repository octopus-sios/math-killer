import Conjectures.QFanoPacking.Spanning

/-! If at least twenty foci span only a five-space, the radical R has dimension one.
At least four of the five inner blocks are totally isotropic. Their images modulo R
extend uniquely to an isotropic spread. -/

noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]

/-- Focal span of codimension one. -/
structure Flat (H : Space E) (K : Finset (Space E)) (F R : Space E) (b : Form E) : Prop
    extends Polar H K F b where
  rad : orth b F F = R
  dimF : d F = d R + 4
  rd : d R = 1
  big : 20 ≤ #(foc H K)

variable {H F R B C P L : Space E} {K : Finset (Space E)} {b : Form E} {x y : E}

lemma avoid (_u : R ≤ F) (e : d R = 1) (n : ¬R ≤ B) :
    d (R ⊓ B) = 0 := by
  have := strict (inf_le_left : R ⊓ B ≤ R) (fun h => n (inf_eq_left.mp h)); omega

lemma lift_dim (e : d R = 1) (n : ¬R ≤ B) :
    d (R ⊔ B) = d B + 1 := by
  have := avoid le_rfl e n; have := df R B; omega

lemma point_in (e : d R = 1) (h : x ∈ pts R) : pt x = R :=
  de (ptl (mp.mp h).2) (by rw [dp (mp.mp h).1,e])

lemma Packing.equal_under (k : Packing H K) (i : B ∈ K) (j : C ∈ K)
    (u : B ≤ L) (v : C ≤ L) (e : d L ≤ 4) : B = C := by
  have r := di u v
  rw [k.dim i,k.dim j] at r
  exact k.eq i j inf_le_left inf_le_right (by omega)

lemma two_points (p : P ∈ points R F) (e : d R = 1) (h : x ∈ pts R) (u : y ∈ fiber R P) :
    fiber R P = {y,y+x} := by
  obtain ⟨v,n⟩ := mf.mp u
  have m := (mq.mp p).1 (mp.mp h).2
  have w : y+x ∉ R := fun t => n (by simpa using R.sub_mem t (mp.mp h).2)
  symm
  apply eq_of_subset_of_card_le
  · rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨u,mf.mpr ⟨P.add_mem v m,w⟩⟩
  · have j : y ≠ y+x := fun l => (mp.mp h).1 (add_left_cancel (l.symm.trans (add_zero y).symm))
    rw [fiber_ct p,e,card_insert_of_notMem (by simpa using j),card_singleton]; decide

namespace Flat
variable (g : Flat H K F R b)
include g
lemma toQuad : Quad b R F := ⟨g.alt,g.rad,g.dimF⟩
lemma fiveF : d F = 5 := by rw [g.toQuad.dim,g.rd]
lemma inner : #(inside K F) = 5 := g.toSection.inner g.subF g.fiveF
lemma inner_meet (i : B ∈ inside K F) (j : C ∈ inside K F) :
    1 ≤ d (B ⊓ C) := by
  have w := di (mi.mp i).2 (mi.mp j).2
  rw [g.fiveF,g.toPacking.dim (mi.mp i).1,g.toPacking.dim (mi.mp j).1] at w
  omega

lemma central (p : x ∈ foc H K) : x ∈ R ↔ FocalAt H K x F := by
  obtain ⟨G,h⟩ := (mem_filter.mp p).2
  constructor
  · intro r
    have l : F ≤ G := fun _ m => (g.flat h m).mp (g.toQuad.vanish r _ m)
    rwa [de l (by rw [h.2.1,g.fiveF])]
  · intro h'
    rw [← g.rad]
    exact mo.mpr ⟨(mp.mp (g.incl p)).2,fun _ m => (g.flat h' m).mpr m⟩

lemma one (p : x ∈ foc H K) (n : x ∉ R) :
    cnt (inside K F) (x ∈ ·) = 1 := by
  obtain ⟨G,h⟩ := (mem_filter.mp p).2
  have i : ¬G ≤ F := fun l => n ((g.central p).mpr (de l (by rw [h.2.1,g.fiveF]) ▸ h))
  have e := cut h.1 g.subF (by rw [g.six,g.fiveF]) i
  rw [h.2.1] at e
  have d' : d (G ⊓ F) = 4 := by omega
  have xf := (mp.mp (g.incl p)).2
  obtain ⟨B,j,r,l⟩ := g.toSection.one_inner h inf_le_left d'
    ⟨(g.flat h xf).mp (g.alt xf),xf⟩
  apply uniq.mpr
  refine ⟨B,⟨mi.mpr ⟨j,l.trans inf_le_right⟩,r⟩,?_⟩
  rintro C ⟨c,m⟩
  exact g.toPacking.equal_under (mi.mp c).1 j
    (le_inf ((h.iff g.toSection (mi.mp c).1).mpr m) (mi.mp c).2) l d'.le

def innerTI (K : Finset (Space E)) (F : Space E) (b : Form E) :=
  (inside K F).filter (TI b)
lemma in_nd (h : B ∈ innerTI K F b) : node b R F B := by
  obtain ⟨i,t⟩ := mem_filter.mp h
  exact g.toQuad.of_ti t (mi.mp i).2 (by rw [g.toPacking.dim (mi.mp i).1,g.rd])
lemma in_dis (i : B ∈ innerTI K F b) (j : C ∈ innerTI K F b) (n : B ≠ C) :
    B ⊓ C = R :=
  de (le_inf (g.in_nd i).1 (g.in_nd j).1) (by
    rw [g.rd]; exact g.meet (mi.mp (mem_filter.mp i).1).1 (mi.mp (mem_filter.mp j).1).1 n)
    |>.symm

lemma four : 4 ≤ #(innerTI K F b) := by
  let T := innerTI K F b
  let I := inside K F
  have ct : cnt I (TI b) = #T := rfl
  have e : #I = 5 := g.inner
  by_contra! no
  change #T < 4 at no
  have non : ∃ C ∈ I, ¬ TI b C := cpos.mp (by
    have := spl I (TI b); omega)
  obtain ⟨C,c,n⟩ := non
  let A := (foc H K).filter (· ∉ R)
  have f : ∀ B ∈ I, cnt A (· ∈ B) ≤ 1 + (if TI b B then 1 else 0)*5 := by
    intro B i
    split
    · next t =>
      have u := (g.in_nd (mem_filter.mpr ⟨i,t⟩)).1
      have l : cnt A (· ∈ B) ≤ #(fiber R B) := card_le_card (fun _ m =>
        mf.mpr ⟨(mem_filter.mp m).2,(mem_filter.mp (mem_filter.mp m).1).2⟩)
      rw [cf u,g.rd,g.toPacking.dim (mi.mp i).1] at l; omega
    · next t =>
      exact le_of_not_gt fun h => t (g.multi (mi.mp i).1 (mi.mp i).2
        (by obtain ⟨x,m,u,y,j,v,d'⟩ := ctwo.mp h
            exact ctwo.mpr ⟨x,(mem_filter.mp m).1,u,y,(mem_filter.mp j).1,v,d'⟩))
  have a : ∀ x ∈ A, cnt I (x ∈ ·) = 1 := fun _ h => g.one (mem_filter.mp h).1 (mem_filter.mp h).2
  have w := sl f
  rw [← flip A I (fun x B => x ∈ B),se a,sum_add_distrib,← sum_mul,ind,ct,
    sum_const,smul_eq_mul] at w
  have z : cnt (foc H K) (· ∈ R) ≤ 1 := cle.mpr fun _ m u _ j v =>
    unique_pt g.rd.le (mp.mpr ⟨(mp.mp (g.incl m)).1,u⟩) (mp.mpr ⟨(mp.mp (g.incl j)).1,v⟩)
  have y : cnt (foc H K) (· ∈ R) + #A = #(foc H K) := by
    have := spl (foc H K) (· ∈ R)
    rwa [cnt_filter (foc H K) (fun x => x ∉ R)] at this
  have big := g.big
  have sole := card_pos.mp (show 0 < #T by omega)
  obtain ⟨B,i⟩ := sole
  -- With a central focus, the incidence deficit is sharper for non-TI blocks.
  by_cases q : ∃ x ∈ foc H K, x ∈ R
  · obtain ⟨x,p,m⟩ := q
    have l := (g.central p).mp m
    have bound : ∀ U ∈ I, cnt A (· ∈ U) ≤ (if TI b U then 1 else 0)*6 := by
      intro U j
      have h := f U j
      split
      · next t => rw [ite_eq_left t] at h; omega
      · next t =>
        by_contra! v
        obtain ⟨z,o,u⟩ := cpos.mp (show 0 < cnt A (· ∈ U) by omega)
        exact t (g.multi (mi.mp j).1 (mi.mp j).2 (ctwo.mpr ⟨x,p,l.2.2.2 U (mi.mp j).1
          (mi.mp j).2,z,(mem_filter.mp o).1,u,by rintro rfl; exact (mem_filter.mp o).2 m⟩))
    have v := sl bound
    rw [← flip A I (fun x B => x ∈ B),se a,← sum_mul,ind,ct] at v; omega
  · have cr : cnt (foc H K) (· ∈ R) = 0 := Nat.eq_zero_of_not_pos (fun h => q (cpos.mp h))
    have sat : ∀ U ∈ I, cnt A (· ∈ U) = 1 + (if TI b U then 1 else 0)*5 := by
      apply (sum_eq_sum_iff_of_le f).mp
      rw [← flip A I (fun x B => x ∈ B),se a,sum_add_distrib,← sum_mul,ind,ct,
        sum_const,smul_eq_mul]; omega
    -- All three TI blocks would have all six noncentral points focal.
    have bi := mem_filter.mp i
    have eq : A.filter (· ∈ B) = fiber R B := by
      refine eq_of_subset_of_card_le (fun _ m => mf.mpr
        ⟨(mem_filter.mp m).2,(mem_filter.mp (mem_filter.mp m).1).2⟩) ?_
      rw [cf (g.in_nd i).1,g.rd,g.toPacking.dim (mi.mp bi.1).1]
      change _ ≤ cnt A (· ∈ B)
      rw [sat B bi.1,ite_eq_left bi.2]; decide
    have ne : B ≠ C := by rintro rfl; exact n bi.2
    have le : R ≤ C := by
      have j : B ⊓ C ≤ R := by
        intro x m
        by_contra h
        have v : x ∈ fiber R B := mf.mpr ⟨m.1,h⟩
        rw [← eq] at v
        exact ne (cle.mp (a x (mem_filter.mp v).1).le B bi.1 m.1 C c m.2)
      rw [← de j (by rw [g.rd]; exact g.inner_meet bi.1 c)]; exact inf_le_right
    -- Saturation would now give the non-TI block a focal point off R.
    have satC := sat C c
    rw [ite_eq_right n] at satC
    obtain ⟨x,m,u⟩ := cpos.mp (show 0 < cnt A (· ∈ C) by omega)
    have pt' := g.foot (mem_filter.mp m).1 (mi.mp c).1 (mi.mp c).2 u
    have eq' : R = orth b C C := de
      (fun _ h => mo.mpr ⟨le h,fun _ j => g.toQuad.vanish h _ ((mi.mp c).2 j)⟩)
      (by rw [g.rd,g.alt.nonTI (mi.mp c).2 (g.toPacking.dim (mi.mp c).1) n])
    exact (mem_filter.mp m).2 (eq'.symm ▸ (mp.mp pt').2)

lemma partial_deg (T : Finset (Space E)) (s : T ⊆ innerTI K F b) (p : P ∈ points R F) :
    cnt T (P ≤ ·) ≤ 1 := by
  apply cle.mpr
  intro B i u C j v
  by_contra n
  have r := dm (le_inf u v)
  rw [g.in_dis (s i) (s j) n,(mq.mp p).2.1] at r; omega

lemma spread_of_five (e : #(innerTI K F b) = 5) : spread b R F (inside K F) := by
  have l : innerTI K F b = inside K F :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [g.inner,e])
  rw [← l]
  refine ⟨fun _ h => g.in_nd h,?_⟩
  have m := total_nodes (fun _ h => g.in_nd h)
  rw [e] at m
  have x : ∀ U ∈ points R F, cnt (innerTI K F b) (U ≤ ·) ≤ 1 :=
    fun _ p => g.partial_deg _ (Subset.refl _) p
  exact (sum_eq_sum_iff_of_le (fun _ p => x _ p)).mp (by
    rw [m,sum_const,smul_eq_mul,cq g.toQuad.sub g.dimF]; decide)

omit g in
lemma indicator {α : Type*} (T : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ T, if P x then 1 else 0) = cnt T P := by rw [cnt_filter,card_filter]
lemma complete (T : Finset (Space E)) (s : T ⊆ innerTI K F b) (h : #T = 4) :
    ∃ L, L ∉ T ∧ spread b R F (insert L T) := by
  let X := (points R F).filter (fun P => cnt T (P ≤ ·) = 0)
  have size : #X = 3 := by
    have m := total_nodes (fun _ i => g.in_nd (s i))
    have v : ∀ P ∈ points R F, cnt T (P ≤ ·) + (if cnt T (P ≤ ·) = 0 then 1 else 0) = 1 := by
      intro P p
      have := g.partial_deg _ s p; split <;> omega
    have w := se v
    rw [sum_add_distrib,m,h,cq g.toQuad.sub g.dimF,indicator,cnt_filter] at w
    change 4*3 + #X = _ at w; omega
  have no : ∀ P ∈ X, ∀ B ∈ T, ¬ P ≤ B := by
    intro P p B i u
    have := cpos.mpr (show ∃ L ∈ T, P ≤ L from ⟨B,i,u⟩)
    rw [(mem_filter.mp p).2] at this; omega
  have pair : ∀ P ∈ X, ∀ Q ∈ X, Q ≤ orth b F P := by
    intro P p Q q
    let M := orth b F P
    have r := (mem_filter.mp p).1
    have rm : R ≤ M := fun _ h => mo.mpr ⟨g.toQuad.sub h,fun _ hy =>
      g.toQuad.vanish h _ ((mq.mp r).2.2 hy)⟩
    have w : ∀ B ∈ T, cnt (points R M) (· ≤ B) = 1 := by
      intro B i
      have a := g.in_nd (s i)
      have n : ¬B ≤ M := by
        intro v
        apply no P p B i
        rw [← g.toQuad.self_perp a.2.2.2 a.2.1 a.2.2.1]
        intro x j
        have l := (mq.mp r).2.2 j
        exact mo.mpr ⟨l,fun _ k => (g.alt.sym l (a.2.1 k)).trans ((mo.mp (v k)).2 _ j)⟩
      have d' := cut a.2.1 (show M ≤ F from inf_le_left) (by
        rw [g.dimF,show d M = _ from g.toQuad.perp r]) n
      rw [a.2.2.1] at d'
      have eq : cnt (points R M) (· ≤ B) = #(points R (B ⊓ M)) := by
        unfold cnt; congr 1; ext; simp [le_inf_iff]; tauto
      rw [eq,cq (le_inf a.1 rm) (show d (B ⊓ M) = d R + 1 by omega)]; decide
    have t := flip (points R M) T (· ≤ ·)
    rw [se w,h] at t
    have mm : M ≤ F := inf_le_left
    have l : ∀ U ∈ points R M, cnt T (U ≤ ·) + (if U ∈ X then 1 else 0) = 1 := by
      intro U u
      have j := qmono mm u
      have v : U ∈ X ↔ cnt T (U ≤ ·) = 0 := (mem_filter.trans (and_iff_right j))
      have := g.partial_deg _ s j
      simp only [v]; split <;> omega
    have k := se l
    rw [sum_add_distrib,t,indicator,cq rm (show d M = _ from g.toQuad.perp r)] at k
    have d : cnt (points R M) (· ∈ X) = #(points R M ∩ X) := by
      unfold cnt; congr 1; ext; simp
    rw [d] at k
    have eq := eq_of_subset_of_card_le (show points R M ∩ X ⊆ X from inter_subset_right) (by omega)
    exact (mq.mp (mem_inter.mp (eq.symm ▸ q : Q ∈ points R M ∩ X)).1).2.2
  obtain ⟨P,p,Q,q,n⟩ := one_lt_card.mp (show 1 < #X by omega)
  have a := (mem_filter.mp p).1
  have c := (mem_filter.mp q).1
  let L := P ⊔ Q
  have f := (mq.mp a).2.2
  have j := (mq.mp c).2.2
  have l : L ≤ F := sup_le f j
  have per : ∀ U ∈ X, U ≤ orth b F L := by
    intro U u x m
    have h : L ≤ (b x).ker := sup_le (fun _ w => (mo.mp (pair P p U u m)).2 _ w)
      (fun _ w => (mo.mp (pair Q q U u m)).2 _ w)
    exact mo.mpr ⟨(mq.mp (mem_filter.mp u).1).2.2 m,fun _ w => h w⟩
  have ti : TI b L := fun _ z _ w => (mo.mp ((show L ≤ orth b F L from sup_le (per _ p) (per _ q)) z)).2 _ w
  have o := g.toQuad.of_ti ti l (join2 a c n)
  have eq : X = points R L := by
    apply eq_of_subset_of_card_le _ (by rw [size,o.three])
    intro U u
    exact o.transfer (mem_filter.mp u).1 (by
      have r := per U u
      rwa [g.toQuad.self_perp ti l o.2.2.1] at r)
  have nt : L ∉ T := fun i => no P p L i le_sup_left
  refine ⟨L,nt,fun B i => ?_,?_⟩
  · rcases mem_insert.mp i with rfl|v
    · exact o
    · exact g.in_nd (s v)
  · intro U u
    have w : U ≤ L ↔ cnt T (U ≤ ·) = 0 := by
      have v : U ∈ X ↔ cnt T (U ≤ ·) = 0 := mem_filter.trans (and_iff_right u)
      rw [eq,mq,and_iff_right (mq.mp u).1,and_iff_right (mq.mp u).2.1] at v; exact v
    have z := g.partial_deg T s u
    rw [cnt,filter_insert]
    unfold cnt at z w
    split
    · next a =>
      rw [card_insert_of_notMem (by simp [nt]),w.mp a]
    · next n => have := w.not.mp n; omega

end Flat
end QFanoPacking
