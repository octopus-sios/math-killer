import Conjectures.QFanoPacking.Girth
import Conjectures.QFanoPacking.Missing

/-! The case of five isotropic inner blocks. A node has deficit four minus
its number of lifts. Each positive-deficit node touches three fibers missing
at least one focal point. Summing the trace counts on the six lifts of these
three fibers bounds three times its deficit plus its neighbors' deficits by
the total deficit. The support and shadow bounds are then incompatible. -/

noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]
variable {H F R B C P Q L A : Space E} {K S D : Finset (Space E)} {b : Form E} {a x y r : E}

namespace Flat

def deficit (K : Finset (Space E)) (R F L : Space E) := 4 - #(lifts K R F L)
def changed (K : Finset (Space E)) (R F : Space E) (D : Finset (Space E)) :=
  D.filter fun L => 0 < deficit K R F L

variable (g : Flat H K F R b) (q : Grid b R F (inside K F) D)
include g q
lemma noncentral (i : B ∈ outer K F) : ¬R ≤ B := by
  obtain ⟨r,h⟩ := card_pos.mp (show 0 < #(pts R) by rw [cp,g.rd]; decide)
  have f : FocalAt H K r F := ⟨g.subF,g.fiveF,(mp.mp h).1,
    fun A j a => (q.sp.1 _ (mi.mpr ⟨j,a⟩)).1 (mp.mp h).2⟩
  exact fun v => (om.mp i).2 ((f.iff g.toSection (om.mp i).1).mpr (v (mp.mp h).2))

lemma four_outer (u : x ∈ fiber R F) : cnt (outer K F) (x ∈ ·) = 4 := by
  have w := q.sp.2 _ (proj q.sub x u)
  have t : cnt (inside K F) (x ∈ ·) = 1 := by
    refine (ce ?_).trans w
    intro A a
    exact ⟨fun h => sup_le (q.sp.1 _ a).1 (ptl h),
      fun h => (le_sup_right.trans h : pt x ≤ A) (self x)⟩
  have eq := cnt_add K (x ∈ ·) (· ≤ F)
  have b' : cnt K (fun C => x ∈ C ∧ C ≤ F) = cnt (inside K F) (x ∈ ·) := by
    unfold cnt inside; congr 1; ext; simp; tauto
  have c' : cnt K (fun C => x ∈ C ∧ ¬ C ≤ F) = cnt (outer K F) (x ∈ ·) := by
    unfold cnt outer; congr 1; ext; simp; tauto
  rw [b',c',t,show cnt K (x ∈ ·) = 5 from g.five (pm g.subF (in_pts u))] at eq
  omega

lemma trace_bound (l : L ∈ D) (i : B ∈ outer K F) :
    cnt (fiber R L) (· ∈ B) ≤ if dir R F B = L then 3 else 1 := by
  have o := q.nd l
  obtain ⟨v,n⟩ := om.mp i
  have a : ∀ x ∈ fiber R L, x ∈ B → x ∈ pts (tr F B) :=
    fun _ h w => mp.mpr ⟨neq0 h,w,o.2.1 (mf.mp h).1⟩
  split
  · have s : cnt (fiber R L) (· ∈ B) ≤ #(pts (tr F B)) :=
      card_le_card fun _ m => a _ (mem_filter.mp m).1 (mem_filter.mp m).2
    rw [cp,g.trace v n] at s
    exact s
  · next e =>
    apply cle.mpr
    intro x h w y j k
    by_contra r
    have d' := two (mp.mpr ⟨neq0 h,(mp.mp (a x h w)).2,(mf.mp h).1⟩ : x ∈ pts (tr F B ⊓ L))
      (mp.mpr ⟨neq0 j,(mp.mp (a y j k)).2,(mf.mp j).1⟩) r
    have eq := de (inf_le_left : tr F B ⊓ L ≤ tr F B) (by rw [g.trace v n]; omega)
    exact e (de (sup_le o.1 (inf_eq_left.mp eq)) (by
      rw [dir,o.2.2.1, lift_dim g.rd (show ¬R ≤ tr F B from fun z =>
        g.noncentral q i (z.trans inf_le_left)),g.trace v n,g.rd]))

lemma clean_inter (l : L ∈ D) (i : B ∈ outer K F) (_h : dir R F B ∈ D) :
    cnt (fiber R L) (· ∈ B) ≤ (if dir R F B = L then 1 else 0)*3 +
      (if adj R L (dir R F B) then 1 else 0) := by
  have m := g.trace_bound q l i
  by_cases e : dir R F B = L
  · rw [ite_eq_left e] at m ⊢; omega
  by_cases v : adj R L (dir R F B)
  · rw [ite_eq_right e] at m ⊢; rw [ite_eq_left v]; omega
  refine (miss ?_).le.trans (Nat.zero_le _)
  intro x w k
  have a := q.nd l
  have xl := (mf.mp w).1
  exact v ⟨Ne.symm e,_,proj a.1 x w,sup_le_sup le_rfl (ptl ⟨k,a.2.1 xl⟩)⟩

lemma constraint (l : L ∈ D) :
    3 * deficit K R F L + weight R (changed K R F D) (deficit K R F) L ≤
      cnt (outer K F) (fun B => dir R F B ∉ D) := by
  let c := fun B : Space E => cnt (fiber R L) (· ∈ B)
  let f := fun A : Space E => (if A = L then 1 else 0)*3 + (if adj R L A then 1 else 0)
  let O := outer K F
  let v := fun A => #(lifts K R F A)
  let w := deficit K R F
  have total : ∑ B ∈ O, c B = 24 := by
    have r := (q.nd l)
    have h : ∀ x ∈ fiber R L, cnt O (x ∈ ·) = 4 :=
      fun x t => g.four_outer q (mf.mpr ⟨r.2.1 (mf.mp t).1,(mf.mp t).2⟩)
    have u := flip (fiber R L) O (fun x B => x ∈ B)
    rw [se h,cf r.1,r.2.2.1,g.rd] at u
    exact u.symm
  have a : ∀ B ∈ O, c B ≤ (if dir R F B ∈ D then f (dir R F B) else 0) +
      (if dir R F B ∉ D then 1 else 0) := by
    intro B i
    by_cases h : dir R F B ∈ D
    · simp only [h,ite_true,not_true_eq_false,ite_false,add_zero]
      exact g.clean_inter q l i h
    · have n : dir R F B ≠ L := fun e => h (e.symm ▸ l)
      have t := g.trace_bound q l i
      rw [ite_eq_right n] at t
      simp only [h,ite_false,not_false_eq_true,ite_true,zero_add]; exact t
  have t := sl a
  rw [total,sum_add_distrib,← sum_filter,← sum_fiberwise_eq_sum_filter' O D (dir R F) f,
    indicator] at t
  have h : ∀ A ∈ D, ∑ _B ∈ O with dir R F _B = A, f A = v A * f A := by
    intro A _
    rw [sum_const,smul_eq_mul]; rfl
  rw [sum_congr rfl h] at t
  have fs : ∑ A ∈ D, f A = 6 := by
    have e : cnt D (· = L) = 1 := uniq.mpr ⟨L,⟨l,rfl⟩,fun _ j => j.2⟩
    unfold f
    rw [sum_add_distrib,← sum_mul,indicator D (· = L),ind,e,q.cubic l]; decide
  have z : ∀ A ∈ D, v A * f A + w A * f A = 4 * f A := by
    intro A i
    rw [← add_mul]
    have r : v A + w A = 4 := Nat.add_sub_of_le (g.capacity (q.nd i))
    rw [r]
  have u := sum_congr rfl z
  rw [sum_add_distrib,← mul_sum,fs] at u
  have expr : ∑ A ∈ D, w A * f A =
      3 * w L + weight R (changed K R F D) w L := by
    have r : ∀ A ∈ D, w A * f A =
        (if A = L then 3*w L else 0) +
          (if 0 < w A then (if adj R L A then w A else 0) else 0) := by
      intro A _
      unfold f
      by_cases e : A = L
      · subst A; simp [adj]; omega
      by_cases k : adj R L A <;> simp [e,k]
    rw [sum_congr rfl r,sum_add_distrib,← sum_filter,← sum_filter,
      show D.filter (· = L) = {L} by ext; simp; grind,sum_singleton]; rfl
  rw [expr] at u
  change 3*w L + weight R (changed K R F D) w L ≤ cnt O _
  omega

lemma mark_of (p : P ∈ points R F) (v : x ∈ fiber R P) (h : x ∈ foc H K) :
    Mark H F R K b (inside K F) P x := by
  obtain ⟨B,m,w⟩ := cpos.mp (show 0 < cnt (inside K F) (P ≤ ·) by
    rw [q.sp.2 _ p]; decide)
  exact ⟨v,h,B,m,g.rigid.symm ▸ m,w⟩

lemma budget :
    #(support R F (changed K R F D)) + #(holes H F R K b (inside K F)) ≤ 11 := by
  let T := changed K R F D
  let X := support R F T
  let Y := holes H F R K b (inside K F)
  let Z := fiber R F \ foc H K
  have bound : #Z ≤ 11 := by
    have h : Z ⊆ pts F \ foc H K := fun _ h => mem_sdiff.mpr
      ⟨in_pts (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    have j := card_le_card h
    rw [card_sdiff_of_subset g.incl,cp,g.fiveF] at j
    have := g.big; omega
  have h : ∀ P ∈ points R F, (if P ∈ X then 1 else 0) +
      (if P ∈ Y then 1 else 0) ≤ cnt Z (· ∈ P) := by
    intro P p
    have t : ∀ x ∈ fiber R P, ¬Mark H F R K b (inside K F) P x → x ∈ Z := by
      intro x i j
      exact mem_sdiff.mpr ⟨mf.mpr ⟨(mq.mp p).2.2 (mf.mp i).1,(mf.mp i).2⟩,
        fun v => j (g.mark_of q p i v)⟩
    by_cases v : P ∈ Y
    · have l : #(fiber R P) ≤ cnt Z (· ∈ P) := card_le_card fun x i =>
        mem_filter.mpr ⟨t x i (fun j => (mem_filter.mp v).2 ⟨x,j⟩),(mf.mp i).1⟩
      rw [p2 p g.rd] at l; split_ifs <;> omega
    rw [ite_eq_right v,add_zero]
    split
    · next a =>
      apply cpos.mpr
      obtain ⟨L,l,r⟩ := cpos.mp (mem_filter.mp a).2
      obtain ⟨i,z⟩ := mem_filter.mp l
      by_contra! no
      have u := g.full q i ((q.nd i).transfer p r) (by
        intro x j
        by_contra m
        exact no x (t x j m) (mf.mp j).1)
      unfold deficit at z; omega
    · omega
  have t := sl h
  have s : X ⊆ points R F := filter_subset _ _
  have u : Y ⊆ points R F := filter_subset _ _
  rw [sum_add_distrib,← card_filter,← card_filter,
    show (points R F).filter (· ∈ X) = X by ext; simp only [mem_filter]; exact ⟨fun h => h.2,fun h => ⟨s h,h⟩⟩,
    show (points R F).filter (· ∈ Y) = Y by ext; simp only [mem_filter]; exact ⟨fun h => h.2,fun h => ⟨u h,h⟩⟩,
    fiber_sum q.sub Z sdiff_subset] at t
  exact t.trans bound

lemma at_least_two (l : L ∈ D) (o : 2 ≤ deficit K R F L) :
    2 ≤ cnt (holes H F R K b (inside K F)) (· ≤ L) := by
  let Y := holes H F R K b (inside K F)
  have m : cnt (points R L) (marked H F R K b (inside K F)) ≤ 1 := by
    apply cle.mpr
    rintro P p ⟨x,h⟩ Q k ⟨y,j⟩
    by_contra n
    have := g.almost q l p h k j n
    unfold deficit at o; omega
  have h := spl (points R L) (marked H F R K b (inside K F))
  rw [(q.nd l).three] at h
  refine le_trans (show 2 ≤ cnt (points R L) (fun P =>
    ¬marked H F R K b (inside K F) P) by omega) ?_
  rw [cnt_filter,cnt_filter]; apply card_le_card
  intro P p
  have t := (mem_filter.mp p).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(q.nd l).left t,(mem_filter.mp p).2⟩,(mq.mp t).2.2⟩

lemma trade_absurd : False := by
  let T := changed K R F D
  let w := deficit K R F
  let Y := holes H F R K b (inside K F)
  let X := support R F T
  let n := cnt (outer K F) (fun B => dir R F B ∉ D)
  have s : T ⊆ D := filter_subset _ _
  have sub : X ⊆ points R F := filter_subset _ _
  have low : 8 ≤ n + #Y := g.shadow_bound q
  have high : #X + #Y ≤ 11 := g.budget q
  have bound : ∀ L ∈ T, 3 * w L + weight R T w L ≤ n := fun _ h => g.constraint q (s h)
  have z : ∀ L ∈ T, 1 ≤ w L := fun _ h => (mem_filter.mp h).2
  have total : ∑ L ∈ T, w L = n := by
    have e : ∀ L ∈ D, #(lifts K R F L) + w L = 4 := fun _ i =>
      Nat.add_sub_of_le (g.capacity (q.nd i))
    have r := se e
    rw [sum_add_distrib,q.sizes.2] at r
    have t : ∑ L ∈ D, #(lifts K R F L) + n = 40 := g.sum_lifts q
    rw [show T = D.filter (fun L => 0 < w L) from rfl,sum_filter]
    have v : ∀ L ∈ D, (if 0 < w L then w L else 0) = w L := by
      intro L _; split <;> omega
    rw [sum_congr rfl v]
    exact Nat.add_left_cancel (r.trans t.symm)
  have incidence : ∀ Z : Finset (Space E), Z ⊆ points R F →
      (∑ L ∈ T, cnt Z (· ≤ L)) ≤ #Z * 2 := by
    intro Z h
    have e : ∀ P ∈ Z, cnt T (P ≤ ·) ≤ 2 :=
      fun _ p => (cnt_sub s _).trans (q.deg (h p)).le
    have u := sl e
    rw [flip Z T (· ≤ ·),sum_const,smul_eq_mul] at u; exact u
  have inc : 3 * #T ≤ 2 * #X := by
    have t := incidence X sub
    have h : ∀ L ∈ T, cnt X (· ≤ L) = 3 := by
      intro L j
      have e : X.filter (· ≤ L) = points R L := by
        ext P
        exact ⟨fun p => (q.nd (s j)).transfer (sub (mem_filter.mp p).1) (mem_filter.mp p).2,
          fun p => mem_filter.mpr ⟨mem_filter.mpr ⟨(q.nd (s j)).left p,
          cpos.mpr ⟨L,j,(mq.mp p).2.2⟩⟩,(mq.mp p).2.2⟩⟩
      rw [cnt_filter,e,(q.nd (s j)).three]
    rw [se h] at t; omega
  have k2 : 2 ≤ #Y := by
    by_contra! h
    have o : ∀ L ∈ T, w L ≤ 1 := by
      intro L i
      by_contra! e
      have t : 2 ≤ #Y := (g.at_least_two q (s i) e).trans (cnt_tot _ _)
      omega
    have a := sl o
    rw [total,sum_const,smul_eq_mul] at a
    omega
  have t3 : #T = 3 ∧ #X = 9 := by
    have k5 : #Y ≤ 5 := by
      have u : ∀ P ∈ Y, 2 ≤ cnt (fiber R F \ foc H K) (· ∈ P) := by
        intro P p
        obtain ⟨r,h⟩ := mem_filter.mp p
        refine (p2 r g.rd).symm.le.trans ?_
        exact card_le_card fun x m => mem_filter.mpr ⟨mem_sdiff.mpr
          ⟨mf.mpr ⟨(mq.mp r).2.2 (mf.mp m).1,(mf.mp m).2⟩,fun f =>
            h ⟨x,g.mark_of q r m f⟩⟩,(mf.mp m).1⟩
      have a := sl u
      rw [sum_const,smul_eq_mul] at a
      have v := a.trans (sum_le_sum_of_subset_of_nonneg
        (show Y ⊆ points R F from filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
      rw [fiber_sum q.sub _ sdiff_subset] at v
      have t := card_le_card (show fiber R F \ foc H K ⊆ pts F \ foc H K from
        fun _ h => mem_sdiff.mpr ⟨in_pts (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
      rw [card_sdiff_of_subset g.incl,cp,g.fiveF] at t
      have := g.big; omega
    exact q.limitations s w n (by omega) z total bound (show #X ≤ 9 by omega)
  have k := incidence Y (filter_subset _ _)
  have w2 : ∀ L ∈ T, 2 ≤ w L := by
    intro L h
    by_contra! o
    have t : ∀ A ∈ T.erase L, 3*w A ≤ n := fun _ j =>
      le_trans (Nat.le_add_right _ _) (bound _ (mem_erase.mp j).2)
    have r := sl t
    rw [← mul_sum,sum_const,smul_eq_mul,card_erase_of_mem h,t3.1] at r
    rw [← add_sum_erase T w h] at total
    have u := t3.2
    omega
  have v : ∀ L ∈ T, 2 ≤ cnt Y (· ≤ L) := fun _ i => g.at_least_two q (s i) (w2 _ i)
  have j := (sl v).trans k
  rw [sum_const,smul_eq_mul,t3.1] at j
  have := t3.2; omega

omit q in
theorem impossible : False := by
  have five : #(innerTI K F b) = 5 := by rw [g.rigid,g.inner]
  obtain ⟨D,q⟩ := grid_of g.toQuad (g.spread_of_five five)
  exact g.trade_absurd q
end Flat
end QFanoPacking
