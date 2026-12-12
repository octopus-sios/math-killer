import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Binary section geometry and incidence counts. Dimensions are vector dimensions. -/
noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false

abbrev 𝔽 := ZMod 2
abbrev Space (E : Type*) [AddCommGroup E] [Module 𝔽 E] := Submodule 𝔽 E

section Counts
variable {α β : Type*}
def cnt (s : Finset α) (P : α → Prop) : ℕ := #(s.filter P)
lemma cm {s : Finset α} {P Q : α → Prop} (h : ∀ i ∈ s, P i → Q i) :
    cnt s P ≤ cnt s Q := card_le_card (monotone_filter_right _ h)
lemma ce {s : Finset α} {P Q : α → Prop} (h : ∀ i ∈ s, P i ↔ Q i) :
    cnt s P = cnt s Q := congrArg card (filter_congr h)
lemma flip (s : Finset α) (t : Finset β) (P : α → β → Prop) :
    ∑ i ∈ s, cnt t (P i) = ∑ j ∈ t, cnt s (fun i => P i j) := by
  simp only [cnt, card_filter]
  exact sum_comm
lemma spl (s : Finset α) (P : α → Prop) :
    cnt s P + cnt s (fun i => ¬P i) = #s := by
    simp only [cnt, card_filter]; rw [← sum_add_distrib];
    trans ∑ _i ∈ s, (1 : ℕ)
    · apply sum_congr rfl; intro i _; by_cases h : P i <;> simp [h]
    · simp
lemma se {s : Finset α} {f : α → ℕ} {n : ℕ} (h : ∀ i ∈ s, f i = n) :
    ∑ i ∈ s, f i = #s * n := by rw [sum_congr rfl h]; simp
lemma sl {s : Finset α} {f g : α → ℕ} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := sum_le_sum h
lemma cpos {s : Finset α} {P : α → Prop} : 0 < cnt s P ↔ ∃ x ∈ s, P x := by
  simp [cnt, card_pos, Finset.Nonempty]
lemma cle {s : Finset α} {P : α → Prop} :
    cnt s P ≤ 1 ↔ ∀ x ∈ s, P x → ∀ y ∈ s, P y → x = y := by
  simp [cnt, card_le_one]
lemma ctwo {s : Finset α} {P : α → Prop} :
    1 < cnt s P ↔ ∃ x ∈ s, P x ∧ ∃ y ∈ s, P y ∧ x ≠ y := by
  simp [cnt, one_lt_card, and_assoc]
lemma ind (s : Finset α) (P : α → Prop) :
    (∑ x ∈ s, if P x then 1 else 0) = cnt s P := (card_filter _ _).symm
end Counts
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]

abbrev d (U : Space E) := Module.finrank 𝔽 U
def vs (U : Space E) : Finset E := Set.toFinset (U : Set E)
def pts (U : Space E) := (vs U).erase 0
@[simp] lemma mv {U : Space E} {x : E} : x ∈ vs U ↔ x ∈ U := by simp [vs]
@[simp] lemma mp {U : Space E} {x : E} : x ∈ pts U ↔ x ≠ 0 ∧ x ∈ U := by simp [pts]
lemma cv (U : Space E) : #(vs U) = 2 ^ d U := by

  simpa [vs, d, ZMod.card] using Module.card_eq_pow_finrank (K := 𝔽) (V := U)
lemma cp (U : Space E) : #(pts U) = 2 ^ d U - 1 := by
  rw [pts, card_erase_of_mem (by simp), cv]
variable {A B C H : Space E} {x y : E}
lemma dm (h : A ≤ B) : d A ≤ d B := finrank_mono h
lemma de (h : A ≤ B) (e : d B ≤ d A) : A = B := eq_of_le_of_finrank_le h e
lemma df (A B : Space E) : d (A ⊔ B) + d (A ⊓ B) = d A + d B :=
  finrank_sup_add_finrank_inf_eq _ _
lemma di (h : A ≤ H) (g : B ≤ H) : d A + d B ≤ d H + d (A ⊓ B) := by
  have := dm (sup_le h g); have := df A B; omega
lemma strict (h : A ≤ B) (n : A ≠ B) : d A < d B :=
  lt_of_not_ge (fun e => n (de h e))
lemma cut (a : A ≤ H) (b : B ≤ H) (h : d H = d B + 1) (n : ¬A ≤ B) :
    d A = d (A ⊓ B) + 1 := by
  have := di a b
  have := strict (inf_le_left : A ⊓ B ≤ A) (by exact fun e => n (inf_eq_left.mp e))
  omega
lemma dz (U : Space E) : d U = 0 ↔ U = ⊥ := by simp [d]
lemma pm (h : A ≤ B) : pts A ⊆ pts B := by
  simp only [subset_iff, mp]; exact fun _ ⟨n,m⟩ => ⟨n,h m⟩
lemma pin (A B : Space E) : pts A ∩ pts B = pts (A ⊓ B) := by
  ext; simp; tauto
lemma inc (A B : Space E) : cnt (pts A) (· ∈ B) = 2 ^ d (A ⊓ B) - 1 := by
  rw [← cp, ← pin]; simp only [cnt]; congr 1; ext; simp; tauto
lemma low (hx : x ∈ pts A) : 1 ≤ d A := Nat.one_le_iff_ne_zero.mpr fun h =>
  (mp.mp hx).1 (by simpa [(dz A).mp h] using (mp.mp hx).2)
lemma unique_pt (h : d A ≤ 1) (hx : x ∈ pts A) (hy : y ∈ pts A) : x = y :=
  card_le_one.mp (by rw [cp]; interval_cases _ : d A <;> decide) x hx y hy
lemma two (hx : x ∈ pts A) (hy : y ∈ pts A) (n : x ≠ y) : 2 ≤ d A :=
  lt_of_not_ge fun h => n (unique_pt h hx hy)
abbrev pt (x : E) := 𝔽 ∙ x
lemma self (x : E) : x ∈ pt x := mem_span_singleton_self x
lemma dp (h : x ≠ 0) : d (pt x) = 1 := finrank_span_singleton h
lemma addself (x : E) : x + x = 0 := by
  rw [← two_smul 𝔽, show (2 : 𝔽) = 0 by decide, zero_smul]
lemma plus (h : x ∉ A) : d (A ⊔ pt x) = d A + 1 := by
  have hx : x ≠ 0 := fun e => h (e.symm ▸ A.zero_mem)
  have := df A (pt x)
  have := strict (le_sup_left : A ≤ A ⊔ pt x) fun e =>
    h ((show pt x ≤ A from sup_eq_left.mp e.symm) (self x))
  have := dp hx; omega
lemma plus_le (A : Space E) (x : E) : d (A ⊔ pt x) ≤ d A + 1 := by
  by_cases h : x ∈ A
  · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]; omega
  · exact (plus h).le

def through (K : Finset (Space E)) (p : E) := K.filter (p ∈ ·)
def inside (K : Finset (Space E)) (F : Space E) := K.filter (· ≤ F)
@[simp] lemma mt {K : Finset (Space E)} : A ∈ through K x ↔ A ∈ K ∧ x ∈ A := mem_filter
@[simp] lemma mi {K : Finset (Space E)} : A ∈ inside K B ↔ A ∈ K ∧ A ≤ B := mem_filter

/-- Two distinct blocks share no line (intersection has dimension at most one). -/
structure Packing (H : Space E) (K : Finset (Space E)) : Prop where
  sub : ∀ ⦃B⦄, B ∈ K → B ≤ H
  dim : ∀ ⦃B⦄, B ∈ K → d B = 3
  meet : ∀ ⦃B⦄, B ∈ K → ∀ ⦃C⦄, C ∈ K → B ≠ C → d (B ⊓ C) ≤ 1
/-- Kurz, Section 3: abstract hyperplane section. -/
structure Section (H : Space E) (K : Finset (Space E)) : Prop extends Packing H K where
  six : d H = 6
  five : ∀ ⦃p⦄, p ∈ pts H → #(through K p) = 5

def FocalAt (H : Space E) (K : Finset (Space E)) (p : E) (F : Space E) :=
  F ≤ H ∧ d F = 5 ∧ p ≠ 0 ∧ ∀ B ∈ K, B ≤ F → p ∈ B

def foc (H : Space E) (K : Finset (Space E)) :=
  (pts H).filter fun p => ∃ F, FocalAt H K p F

def beta (H : Space E) (K : Finset (Space E)) :=
  Finset.univ.filter fun F => ∃ p, FocalAt H K p F

variable {K : Finset (Space E)} {F G : Space E}
lemma ptl (h : x ∈ A) : pt x ≤ A := (span_singleton_le_iff_mem _ _).mpr h

lemma Packing.eq (k : Packing H K) (a : A ∈ K) (b : B ∈ K) (r : C ≤ A)
    (s : C ≤ B) (e : 2 ≤ d C) : A = B := by
  by_contra n
  exact (not_lt.mpr (k.meet a b n)) (e.trans (dm (le_inf r s)))

lemma Packing.same (k : Packing H K) (a : A ∈ K) (b : B ∈ K)
    (hx : x ∈ pts (A ⊓ B)) (hy : y ∈ pts (A ⊓ B)) (n : x ≠ y) : A = B :=
  k.eq a b inf_le_left inf_le_right (two hx hy n)

lemma Section.blocks (k : Section H K) : #K = 45 := by
  have t := flip (pts H) K (fun p B => p ∈ B)
  rw [se (f:=fun i => cnt K (i ∈ ·)) (n := 5) (fun _ hp => k.five hp), cp, k.six,
    se (s:=K) (f:=fun j => cnt (pts H) (· ∈ j)) (n := 7) (fun B hB => by rw [inc, inf_eq_right.mpr (k.sub hB), k.dim hB]; decide)] at t
  omega

lemma Section.inner (k : Section H K) (f : F ≤ H) (e : d F = 5) :
    #(inside K F) = 5 := by
  have t := flip (pts F) K (fun p B => p ∈ B)
  rw [se (f:=fun i => cnt K (i ∈ ·)) (n := 5) (fun _ hp => k.five (pm f hp)), cp, e] at t
  have a : ∀ B ∈ K, cnt (pts F) (· ∈ B) = 3 + (if B ≤ F then 1 else 0) * 4 := by
    intro B hB
    rw [inc, inf_comm]
    split
    · next h => rw [inf_eq_left.mpr h, k.dim hB]; decide
    · next h =>
        have u := cut (k.sub hB) f (by rw [k.six,e] : d H = d F + 1) h
        rw [k.dim hB] at u; rw [show d (B ⊓ F) = 2 by omega]; decide
  rw [sum_congr rfl a, sum_add_distrib, ← sum_mul, ind K (· ≤ F), sum_const,
    smul_eq_mul, k.blocks] at t
  change cnt K (· ≤ F) = 5
  omega

lemma FocalAt.all (a : FocalAt H K x F) (k : Section H K) :
    inside K F = through K x := by
  have h := k.inner a.1 a.2.1
  have s : inside K F ⊆ through K x := by
    intro B hb
    obtain ⟨b,e⟩ := mi.mp hb
    exact mt.mpr ⟨b,a.2.2.2 B b e⟩
  obtain ⟨B,hb⟩ := card_pos.mp (by omega : 0 < #(inside K F))
  have b := mt.mp (s hb)
  exact eq_of_subset_of_card_le s (by
    rw [k.five (mp.mpr ⟨a.2.2.1, k.sub b.1 b.2⟩), h])

lemma FocalAt.iff (a : FocalAt H K x F) (k : Section H K) (b : B ∈ K) :
    B ≤ F ↔ x ∈ B := by
  simpa [mi, mt, b] using (show B ∈ inside K F ↔ B ∈ through K x by rw [a.all k])

lemma FocalAt.cover (a : FocalAt H K x F) (k : Section H K) :
    ∀ y ∈ F, ∃ B ∈ K, x ∈ B ∧ y ∈ B := by
  let T := through K x
  have e : #T = 5 := by rw [show T = _ from (a.all k).symm, k.inner a.1 a.2.1]
  have p := a.2.2.1
  have xt : ∀ B ∈ T, B ≤ F := fun _ h => (a.iff k (mt.mp h).1).mpr (mt.mp h).2
  obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0 < #T)
  have xa := (mt.mp hA).2
  have xf := xt A hA xa
  have c := flip ((pts F).erase x) T (fun y B => y ∈ B)
  have right : ∀ B ∈ T, cnt ((pts F).erase x) (· ∈ B) = 6 := by
    intro B b
    have u : ((pts F).erase x).filter (· ∈ B) = (pts B).erase x := by
      ext z; simp; exact ⟨fun ⟨⟨n,m,_⟩,h⟩ => ⟨n,m,h⟩,
        fun ⟨n,m,h⟩ => ⟨⟨n,m,xt B b h⟩,h⟩⟩
    rw [cnt, u, card_erase_of_mem (mp.mpr ⟨p,(mt.mp b).2⟩), cp, k.dim (mt.mp b).1]; decide
  rw [se right,e] at c
  have h : ∀ y ∈ (pts F).erase x, cnt T (y ∈ ·) ≤ 1 := by
    intro y hy
    obtain ⟨n,m⟩ := mem_erase.mp hy
    exact cle.mpr fun _ b yb _ g yg => k.toPacking.same (mt.mp b).1 (mt.mp g).1
      (mp.mpr ⟨(mp.mp m).1,yb,yg⟩) (mp.mpr ⟨p,(mt.mp b).2,(mt.mp g).2⟩) n
  have hh := (sum_eq_sum_iff_of_le h).mp (by
    rw [c, sum_const, card_erase_of_mem (mp.mpr ⟨p,xf⟩), cp, a.2.1]; rfl)
  intro y hy
  by_cases z : y = 0
  · exact ⟨A,(mt.mp hA).1,xa,z.symm ▸ A.zero_mem⟩
  by_cases r : y = x
  · exact ⟨A,(mt.mp hA).1,xa,r.symm ▸ xa⟩
  obtain ⟨B,b,m⟩ := cpos.mp (show 0 < cnt T (y ∈ ·) by
    rw [hh y (mem_erase.mpr ⟨r,mp.mpr ⟨z,hy⟩⟩)]; decide)
  exact ⟨B,(mt.mp b).1,(mt.mp b).2,m⟩

lemma FocalAt.unique (a : FocalAt H K x F) (b : FocalAt H K y F) (k : Section H K) :
    x = y := by
  obtain ⟨A,u,B,v,n⟩ := one_lt_card.mp (show 1 < #(inside K F) by
    rw [k.inner a.1 a.2.1]; decide)
  obtain ⟨i,j⟩ := mi.mp u
  obtain ⟨l,m⟩ := mi.mp v
  exact unique_pt (k.meet i l n) (mp.mpr ⟨a.2.2.1,a.2.2.2 _ i j,a.2.2.2 _ l m⟩)
    (mp.mpr ⟨b.2.2.1,b.2.2.2 _ i j,b.2.2.2 _ l m⟩)

lemma FocalAt.flat (a : FocalAt H K x F) (b : FocalAt H K x G) (k : Section H K) :
    F = G := by
  apply de _ (by rw [a.2.1,b.2.1])
  intro y h
  obtain ⟨B,hB,p,q⟩ := a.cover k y h
  exact (b.iff k hB).mpr p q

lemma FocalAt.focus (a : FocalAt H K x F) (k : Section H K) : x ∈ foc H K := by
  obtain ⟨B,h,p,_⟩ := a.cover k 0 F.zero_mem
  exact mem_filter.mpr ⟨mp.mpr ⟨a.2.2.1,k.sub h p⟩,F,a⟩

lemma Section.count (k : Section H K) : #(foc H K) = #(beta H K) := by
  have t := flip (foc H K) (beta H K) (FocalAt H K)
  have a : ∀ i ∈ foc H K, cnt (beta H K) (FocalAt H K i) = 1 := by
    intro i hi
    obtain ⟨F,u⟩ := (mem_filter.mp hi).2
    exact le_antisymm (cle.mpr fun _ _ g _ _ h => g.flat h k)
      (cpos.mpr ⟨F,mem_filter.mpr ⟨mem_univ _,i,u⟩,u⟩)
  have b : ∀ j ∈ beta H K, cnt (foc H K) (fun i => FocalAt H K i j) = 1 := by
    intro j hj
    obtain ⟨p,u⟩ := (mem_filter.mp hj).2
    exact le_antisymm (cle.mpr fun _ _ g _ _ h => g.unique h k) (cpos.mpr ⟨p,u.focus k,u⟩)
  rw [se a,se b,mul_one,mul_one] at t
  exact t

end QFanoPacking
