import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto

/-!
# Hamidoune's two-products problem (Kourovka 19.26)

See the accompanying PROOF.md. All rectangles below are ordinary finite
multiplication tables; the ambient group need not be finite.
-/

open Finset

namespace Kourovka1926

variable {G : Type*} [Group G] [DecidableEq G]

/-- The product set. -/
def products (A B : Finset G) : Finset G :=
  (A ×ˢ B).image fun t => t.1 * t.2

/-- All ordered representations in the multiplication table. -/
def reps (A B : Finset G) (z : G) : Finset (G × G) :=
  (A ×ˢ B).filter fun t => t.1 * t.2 = z

/-- Products admitting at least two distinct ordered representations. -/
def twice (A B : Finset G) : Finset G :=
  (products A B).filter fun z => 2 ≤ #(reps A B z)

private def singles (A B : Finset G) := products A B \ twice A B

variable {A B X Y : Finset G} {u v z : G}

private lemma memP : z ∈ products A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = z := by
  simp only [products, mem_image, Prod.exists, mem_product]
  grind

private lemma mulP (ha : u ∈ A) (hb : v ∈ B) : u * v ∈ products A B :=
  memP.mpr ⟨u, ha, v, hb, rfl⟩

private lemma memR {t : G × G} :
    t ∈ reps A B z ↔ (t.1 ∈ A ∧ t.2 ∈ B) ∧ t.1 * t.2 = z := by
  simp only [reps, mem_filter, mem_product]

private lemma posR (hz : z ∈ products A B) : 1 ≤ #(reps A B z) := by
  obtain ⟨a, ha, b, hb, hab⟩ := memP.mp hz
  exact card_pos.mpr ⟨(a,b), memR.mpr ⟨⟨ha,hb⟩,hab⟩⟩

private lemma memS : z ∈ singles A B ↔ z ∈ products A B ∧ z ∉ twice A B :=
  mem_sdiff

private lemma low (hz : z ∈ products A B) (hn : z ∉ twice A B) :
    #(reps A B z) ≤ 1 := by
  by_contra! h
  exact hn (mem_filter.mpr ⟨hz,h⟩)

private lemma same (hz : z ∉ twice A B)
    {a b c d : G} (ha : a ∈ A) (hb : b ∈ B) (hab : a*b = z)
    (hc : c ∈ A) (hd : d ∈ B) (hcd : c*d = z) : a = c ∧ b = d := by
  have h := low (memP.mpr ⟨a, ha, b, hb, hab⟩) hz
  have he : (a,b) = (c,d) :=
    card_le_one.mp h (a,b) (memR.mpr ⟨⟨ha,hb⟩,hab⟩)
      (c,d) (memR.mpr ⟨⟨hc,hd⟩,hcd⟩)
  exact Prod.mk.inj he

private lemma monoP (hx : X ⊆ A) (hy : Y ⊆ B) : products X Y ⊆ products A B := by
  intro t ht
  obtain ⟨a, ha, b, hb, hab⟩ := memP.mp ht
  exact memP.mpr ⟨a, hx ha, b, hy hb, hab⟩

private lemma monoT (hx : X ⊆ A) (hy : Y ⊆ B) : twice X Y ⊆ twice A B := by
  intro t ht
  obtain ⟨hp,hr⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨monoP hx hy hp, hr.trans (card_le_card ?_)⟩
  intro r h
  obtain ⟨⟨ha,hb⟩,he⟩ := memR.mp h
  exact memR.mpr ⟨⟨hx ha,hy hb⟩,he⟩

private def row (u : G) (B : Finset G) := B.image (u * ·)
private def col (A : Finset G) (v : G) := A.image (· * v)

private lemma rowMem : z ∈ row u B ↔ ∃ b ∈ B, u*b = z := mem_image
private lemma colMem : z ∈ col A v ↔ ∃ a ∈ A, a*v = z := mem_image

private lemma rowCard (u : G) (B : Finset G) : #(row u B) = #B :=
  card_image_of_injective _ (fun _ _ h => mul_left_cancel h)

private lemma colCard (A : Finset G) (v : G) : #(col A v) = #A :=
  card_image_of_injective _ (fun _ _ h => mul_right_cancel h)

private lemma rowP (hu : u ∈ A) (B : Finset G) : row u B ⊆ products A B := by
  intro t ht
  obtain ⟨b,hb,rfl⟩ := rowMem.mp ht
  exact mulP hu hb

private lemma colP (A : Finset G) (hv : v ∈ B) : col A v ⊆ products A B := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := colMem.mp ht
  exact mulP ha hv

private lemma sizes (hp : (products A B).Nonempty) :
    #A ≤ #(products A B) ∧ #B ≤ #(products A B) := by
  obtain ⟨t,ht⟩ := hp
  obtain ⟨a,ha,b,hb,_⟩ := memP.mp ht
  have hc := card_le_card (colP A hb)
  have hr := card_le_card (rowP ha B)
  rw [rowCard] at hr
  rw [colCard] at hc
  exact ⟨hc,hr⟩

private lemma count {α : Type*} [DecidableEq α] {I J R S : Finset α}
    (hi : I ⊆ R) (hj : J ⊆ R) (hs : I ∩ J ⊆ S) : #I + #J ≤ #R + #S := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset hi hj)) (card_le_card hs)

omit [Group G] [DecidableEq G] in
private lemma best (F : Finset G → Finset G → Prop)
    (w : Finset G → Finset G → ℕ) (h : ∃ A B, F A B) :
    ∃ A B, F A B ∧ ∀ X Y, F X Y →
      w A B ≤ w X Y ∧ (w X Y ≤ w A B → #B ≤ #Y) := by
  classical
  have h₁ : ∃ n : ℕ, ∃ A B, F A B ∧ w A B = n := by
    obtain ⟨A,B,hAB⟩ := h
    exact ⟨_,A,B,hAB,rfl⟩
  have h₂ : ∃ m : ℕ, ∃ A B, F A B ∧ w A B = Nat.find h₁ ∧ #B = m := by
    obtain ⟨A,B,hAB,hw⟩ := Nat.find_spec h₁
    exact ⟨_,A,B,hAB,hw,rfl⟩
  obtain ⟨A,B,hAB,hw,hb⟩ := Nat.find_spec h₂
  refine ⟨A,B,hAB,?_⟩
  intro X Y hXY
  rw [hw,hb]
  have hw' : Nat.find h₁ ≤ w X Y := Nat.find_min' h₁ ⟨X,Y,hXY,rfl⟩
  exact ⟨hw', fun e => Nat.find_min' h₂ ⟨X,Y,hXY,le_antisymm e hw',rfl⟩⟩

/-! ## The two Kemperman transforms -/

private def ap (A : Finset G) (x : G) := A ∪ col A x
private def am (A : Finset G) (x : G) := A ∩ col A x
private def bp (B : Finset G) (x : G) := B ∩ row x⁻¹ B
private def bm (B : Finset G) (x : G) := B ∪ row x⁻¹ B

private lemma balance (A B : Finset G) (x : G) :
    #(ap A x) + #(bp B x) + (#(am A x) + #(bm B x)) = 2*(#A+#B) := by
  have e := card_union_add_card_inter A (col A x)
  have f := card_union_add_card_inter B (row x⁻¹ B)
  rw [colCard] at e
  rw [rowCard] at f
  unfold ap am bp bm
  omega

private lemma coverP {x : G}
    (h : z ∈ products (ap A x) (bp B x) ∨ z ∈ products (am A x) (bm B x)) :
    z ∈ products A B := by
  have aux {a b : G} (hab : a*b = z)
      (hp : (a ∈ A ∧ b ∈ B) ∨ (a ∈ col A x ∧ b ∈ row x⁻¹ B)) :
      z ∈ products A B := by
    rcases hp with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact memP.mpr ⟨a,ha,b,hb,hab⟩
    obtain ⟨c,hc,rfl⟩ := colMem.mp ha
    obtain ⟨d,hd,rfl⟩ := rowMem.mp hb
    exact memP.mpr ⟨c,hc,d,hd,by simpa [mul_assoc] using hab⟩
  rcases h with h|h
  · obtain ⟨a,ha,b,hb,hab⟩ := memP.mp h
    exact aux hab (by simp only [ap,bp,mem_inter,mem_union] at *; tauto)
  · obtain ⟨a,ha,b,hb,hab⟩ := memP.mp h
    exact aux hab (by simp only [am,bm,mem_inter,mem_union] at *; tauto)

private lemma plusP (A B : Finset G) (x : G) :
    products (ap A x) (bp B x) ⊆ products A B :=
  fun _ h => coverP (.inl h)

private lemma minusP (A B : Finset G) (x : G) :
    products (am A x) (bm B x) ⊆ products A B :=
  fun _ h => coverP (.inr h)

private lemma repsSum (A B : Finset G) (x z : G) :
    #(reps (ap A x) (bp B x) z) + #(reps (am A x) (bm B x) z) ≤
      2 * #(reps A B z) := by
  let f : G × G → G × G := fun p => (p.1 * x, x⁻¹ * p.2)
  have hs : reps (col A x) (row x⁻¹ B) z ⊆ (reps A B z).image f := by
    rintro ⟨a,b⟩ h
    obtain ⟨⟨ha,hb⟩,he⟩ := memR.mp h
    change a*b = z at he
    change a ∈ col A x at ha
    change b ∈ row x⁻¹ B at hb
    obtain ⟨c,hc,rfl⟩ := colMem.mp ha
    obtain ⟨d,hd,rfl⟩ := rowMem.mp hb
    exact mem_image.mpr ⟨(c,d), memR.mpr ⟨⟨hc,hd⟩,by simpa [mul_assoc] using he⟩,rfl⟩
  have hu : reps (ap A x) (bp B x) z ∪ reps (am A x) (bm B x) z ⊆
      reps A B z ∪ reps (col A x) (row x⁻¹ B) z := by
    intro p
    simp only [mem_union,memR,ap,bp,am,bm,mem_inter]
    tauto
  have hi : reps (ap A x) (bp B x) z ∩ reps (am A x) (bm B x) z ⊆
      reps A B z ∩ reps (col A x) (row x⁻¹ B) z := by
    intro p
    simp only [mem_union,memR,ap,bp,am,bm,mem_inter]
    tauto
  have ec := Nat.add_le_add (card_le_card hu) (card_le_card hi)
  rw [card_union_add_card_inter,card_union_add_card_inter] at ec
  have es := (card_le_card hs).trans card_image_le
  omega

private lemma common {x : G}
    (hp : z ∈ products (ap A x) (bp B x)) (hm : z ∈ products (am A x) (bm B x))
    (hn : z ∉ twice A B) :
    z ∉ twice (ap A x) (bp B x) ∧ z ∉ twice (am A x) (bm B x) := by
  have h := low (plusP A B x hp) hn
  have e := repsSum A B x z
  have ep := posR hp
  have em := posR hm
  simp only [twice,mem_filter]
  omega

private lemma truncSum (A B : Finset G) (x : G) :
    #(products (ap A x) (bp B x)) + #(twice (ap A x) (bp B x)) +
    (#(products (am A x) (bm B x)) + #(twice (am A x) (bm B x))) ≤
    2 * (#(products A B) + #(twice A B)) := by
  have h₁ : products (ap A x) (bp B x) ∩ twice (am A x) (bm B x) ⊆ twice A B := by
    intro t ht
    obtain ⟨hp,hm⟩ := mem_inter.mp ht
    by_contra hn
    exact (common hp (mem_filter.mp hm).1 hn).2 hm
  have h₂ : products (am A x) (bm B x) ∩ twice (ap A x) (bp B x) ⊆ twice A B := by
    intro t ht
    obtain ⟨hm,hp⟩ := mem_inter.mp ht
    by_contra hn
    exact (common (mem_filter.mp hp).1 hm hn).1 hp
  have e := count (J := twice (am A x) (bm B x)) (plusP A B x) (fun _ h => minusP A B x (mem_filter.mp h).1) h₁
  have f := count (J := twice (ap A x) (bp B x)) (minusP A B x) (fun _ h => plusP A B x (mem_filter.mp h).1) h₂
  omega

/-! ## The crossing and the unique-product bound -/

private lemma crossing {R : Finset G} (hc : col A v ⊆ R) (hr : row u B ⊆ R)
    (hs : #R+1 < #A+#B) : ∃ x : G, x ≠ 1 ∧ u*x ∈ A ∧ x*v ∈ B := by
  have ec := count hc hr (Subset.refl (col A v ∩ row u B))
  rw [rowCard,colCard] at ec
  have e : ¬ (col A v ∩ row u B) ⊆ {u*v} := by
    intro he
    have h := card_le_card he
    rw [card_singleton] at h
    omega
  obtain ⟨y,hy,hn⟩ := not_subset.mp e
  obtain ⟨hc',hr'⟩ := mem_inter.mp hy
  obtain ⟨w,hw,ew⟩ := colMem.mp hc'
  obtain ⟨t,ht,et⟩ := rowMem.mp hr'
  refine ⟨u⁻¹*w, ?_, by simpa using hw, ?_⟩
  · intro h
    have he : u * (u⁻¹*w) = u * 1 := congrArg (u * ·) h
    have eq : w = u := by simpa using he
    exact hn (mem_singleton.mpr (by rw [← ew,eq]))
  · rw [mul_assoc,ew,← et,inv_mul_cancel_left]
    exact ht

private lemma persists {x : G} (hu : u ∈ A) (hv : v ∈ B) (ha : u*x ∈ A)
    (hb : x*v ∈ B) :
    u*v ∈ products (ap A x) (bp B x) ∧ u*v ∈ products (am A x) (bm B x) := by
  constructor
  · exact mulP (mem_union_left _ hu)
      (mem_inter.mpr ⟨hv,rowMem.mpr ⟨x*v,hb,inv_mul_cancel_left _ _⟩⟩)
  · have h₁ : u*x ∈ am A x := mem_inter.mpr ⟨ha,colMem.mpr ⟨u,hu,rfl⟩⟩
    have h₂ : x⁻¹*v ∈ bm B x := mem_union_right _ (rowMem.mpr ⟨v,hv,rfl⟩)
    simpa [mul_assoc] using mulP h₁ h₂

private lemma shrinks {x : G} (hu : u ∈ A) (hv : v ∈ B)
    (hn : u*v ∉ twice A B) (hnx : x ≠ 1) (ha : u*x ∈ A) :
    #(bp B x) < #B := by
  have hs : bp B x ⊆ B := inter_subset_left
  by_contra! h
  have he := eq_of_subset_of_card_le hs h
  have hs' : B ⊆ row x⁻¹ B := by
    intro t ht
    have hm : t ∈ bp B x := by rw [he]; exact ht
    exact (mem_inter.mp hm).2
  have he' := eq_of_subset_of_card_le hs' (rowCard _ _).le
  have hb : x⁻¹*v ∈ B := he'.symm ▸ (show x⁻¹*v ∈ row x⁻¹ B from rowMem.mpr ⟨v,hv,rfl⟩)
  have hc := (same hn ha hb (by simp [mul_assoc]) hu hv rfl).1
  exact hnx (mul_left_cancel (hc.trans (mul_one u).symm))

private theorem scherk (hs : (singles A B).Nonempty) :
    #A + #B ≤ #(products A B) + 1 := by
  by_contra! e
  let F : Finset G → Finset G → Prop :=
    fun X Y => (singles X Y).Nonempty ∧ #(products X Y)+1 < #X+#Y
  let w : Finset G → Finset G → ℕ := fun X Y => 2 * #(products X Y) - (#X+#Y)
  obtain ⟨X,Y,⟨⟨t,ht⟩,hsize⟩,hmin⟩ := best F w ⟨A,B,hs,e⟩
  obtain ⟨hp,hn⟩ := memS.mp ht
  obtain ⟨a,ha,b,hb,rfl⟩ := memP.mp hp
  obtain ⟨x,hx,hax,hxb⟩ := crossing (colP X hb) (rowP ha Y) hsize
  obtain ⟨h₁,h₂⟩ := persists ha hb hax hxb
  obtain ⟨n₁,n₂⟩ := common h₁ h₂ hn
  have e₁ := card_le_card (plusP X Y x)
  have e₂ := card_le_card (minusP X Y x)
  have eb := balance X Y x
  have ed := shrinks ha hb hn hx hax
  obtain ⟨sa,sb⟩ := sizes ⟨_,hp⟩
  by_cases h : #X+#Y ≤ #(ap X x)+#(bp Y x)
  · have hm := (hmin (ap X x) (bp Y x) ⟨⟨_,memS.mpr ⟨h₁,n₁⟩⟩,by omega⟩).2
    unfold w at hm
    omega
  · have hm := (hmin (am X x) (bm Y x) ⟨⟨_,memS.mpr ⟨h₂,n₂⟩⟩,by omega⟩).1
    obtain ⟨sa',sb'⟩ := sizes ⟨_,h₂⟩
    unfold w at hm
    omega

/-! ## The coset bound -/

private def rightStab (C : Finset G) : Subgroup G where
  carrier := {g | ∀ t : G, t ∈ C ↔ t*g ∈ C}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh t
    rw [← mul_assoc]
    exact (hg t).trans (hh _)
  inv_mem' := by
    intro g hg t
    simpa using (hg (t*g⁻¹)).symm

private lemma stab_of_cross (X : Finset G) (v x : G) (he : col X x = X) :
    v⁻¹ * (x*v) ∈ rightStab (col X v) := by
  intro t
  constructor
  · intro ht
    obtain ⟨a,ha,rfl⟩ := colMem.mp ht
    have hx : a*x ∈ col X x := colMem.mpr ⟨a,ha,rfl⟩
    rw [he] at hx
    exact colMem.mpr ⟨a*x,hx,by simp [mul_assoc]⟩
  · intro ht
    obtain ⟨a,ha,ea⟩ := colMem.mp ht
    rw [← he] at ha
    obtain ⟨c,hc,rfl⟩ := colMem.mp ha
    refine colMem.mpr ⟨c,hc,?_⟩
    refine mul_right_cancel (show (c*v)*(v⁻¹ * (x*v)) = t*(v⁻¹ * (x*v)) from ?_)
    rw [← ea]
    simp [mul_assoc]

private theorem coset (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ (g : G) (H : Subgroup G) (C : Finset G),
      (∀ t, t ∈ C ↔ ∃ h ∈ H, g*h = t) ∧ C ⊆ products A B ∧
      #A+#B ≤ #(products A B)+#C := by
  classical
  let P := products A B
  let F : Finset G → Finset G → Prop :=
    fun X Y => (products X Y).Nonempty ∧ products X Y ⊆ P
  let w : Finset G → Finset G → ℕ := fun X Y => 2 * #P - (#X+#Y)
  obtain ⟨a,h₁⟩ := ha
  obtain ⟨b,h₂⟩ := hb
  obtain ⟨X,Y,⟨hxy,hs⟩,hm⟩ := best F w
    ⟨A,B,⟨_,mulP h₁ h₂⟩,Subset.refl P⟩
  have hbound : ∀ I J, F I J → #I+#J ≤ #X+#Y ∧ (#X+#Y ≤ #I+#J → #Y ≤ #J) := by
    intro I J hf
    obtain ⟨hi,hj⟩ := sizes hf.1
    have hp := card_le_card hf.2
    obtain ⟨hw,hw'⟩ := hm I J hf
    unfold w at hw hw'
    change #(products I J) ≤ #P at hp
    omega
  have hmax := (hbound A B ⟨⟨_,mulP h₁ h₂⟩,Subset.refl P⟩).1
  obtain ⟨t,ht⟩ := hxy
  obtain ⟨u,hu,v,hv,_⟩ := memP.mp ht
  let H := rightStab (col X v)
  let C := (col X v).filter fun z => (u*v)⁻¹ * z ∈ H
  have he : ∀ z, z ∈ C ↔ ∃ h ∈ H, (u*v)*h = z := by
    intro z
    constructor
    · intro hz
      exact ⟨_,(mem_filter.mp hz).2,mul_inv_cancel_left _ _⟩
    · rintro ⟨h,hh,rfl⟩
      have hh' : u*v ∈ col X v ↔ u*v*h ∈ col X v := hh _
      exact mem_filter.mpr ⟨hh'.mp (colMem.mpr ⟨u,hu,rfl⟩),by simpa only [inv_mul_cancel_left] using hh⟩
  have hc := (colP X hv).trans hs
  have hr := (rowP hu Y).trans hs
  refine ⟨u*v,H,C,he,(filter_subset _ _).trans hc,?_⟩
  have hsub : col X v ∩ row u Y ⊆ C := by
    intro z hz
    obtain ⟨hcol,hrow⟩ := mem_inter.mp hz
    obtain ⟨r,hro,er⟩ := colMem.mp hcol
    obtain ⟨s,hso,es⟩ := rowMem.mp hrow
    let x := u⁻¹*r
    have hax : u*x ∈ X := by simpa [x] using hro
    have hxb : x*v ∈ Y := by
      unfold x
      rw [mul_assoc,er,← es,inv_mul_cancel_left]
      exact hso
    obtain ⟨h₃,h₄⟩ := persists hu hv hax hxb
    have hplus := hbound (ap X x) (bp Y x) ⟨⟨_,h₃⟩,(plusP X Y x).trans hs⟩
    have hminus := (hbound (am X x) (bm Y x) ⟨⟨_,h₄⟩,(minusP X Y x).trans hs⟩).1
    have eb := balance X Y x
    have hh : col X x = X := by
      have e : X = ap X x := eq_of_subset_of_card_le subset_union_left (by omega)
      have h : col X x ⊆ ap X x := subset_union_right
      rw [← e] at h
      exact eq_of_subset_of_card_le h (colCard _ _).ge
    apply (he z).mpr
    refine ⟨_,stab_of_cross X v x hh,?_⟩
    simp [x,mul_assoc,er]
  have e := count hc hr hsub
  rw [colCard,rowCard] at e
  change #A+#B ≤ #P+#C
  omega

/-! ## Step 1: a minimal counterexample has matching unique entries -/

private def NoLine (A B : Finset G) : Prop :=
  (∀ a, ¬ products (A.erase a) B ⊆ twice A B) ∧
  (∀ b, ¬ products A (B.erase b) ⊆ twice A B)

private def Bad (A B : Finset G) : Prop :=
  #(products A B) + #(twice A B) + 4 < 2*(#A+#B) ∧ NoLine A B

private def weight (A B : Finset G) : ℕ :=
  4 * #(products A B) + #(products A B) + #(twice A B) - 2*(#A+#B)

private def Optimal (A B : Finset G) : Prop :=
  ∀ X Y : Finset G, Bad X Y → weight A B ≤ weight X Y ∧
    (weight X Y ≤ weight A B → #B ≤ #Y)

private lemma single_exists (h : NoLine A B) : (singles A B).Nonempty := by
  obtain ⟨z,hz,hn⟩ := not_subset.mp (h.1 1)
  exact ⟨z,memS.mpr ⟨monoP (erase_subset _ _) (Subset.refl B) hz,hn⟩⟩

private lemma survives {I J : Finset G} (hi : I ⊆ A) (hj : J ⊆ B)
    (hn : ¬ products I J ⊆ twice A B) :
    #I+#J ≤ #(products I J)+1 := by
  obtain ⟨z,hz,h⟩ := not_subset.mp hn
  exact scherk ⟨z,memS.mpr ⟨hz,fun he => h (monoT hi hj he)⟩⟩

omit [Group G] in
private lemma eraseSize (A : Finset G) (a : G) : #A ≤ #(A.erase a)+1 := by
  by_cases h : a ∈ A
  · rw [card_erase_of_mem h]
    omega
  · rw [erase_eq_of_notMem h]
    omega

private lemma thin (hbad : Bad A B) (ho : Optimal A B)
    (hx : X ⊆ A) (hy : Y ⊆ B) (hsize : #A+#B ≤ #X+#Y+1)
    (hn : ¬ products X Y ⊆ twice A B) :
    #(products A B) ≤ #(products X Y)+1 := by
  by_contra! hdrop
  have hw := hbad.1
  have ht := card_le_card (monoT hx hy)
  have hc : ¬ NoLine X Y := by
    intro hl
    have h' := (ho X Y ⟨by omega,hl⟩).1
    obtain ⟨t,mt⟩ := single_exists hl
    obtain ⟨sa,sb⟩ := sizes ⟨_,(memS.mp mt).1⟩
    unfold weight at h'
    omega
  have hp := monoP hx hy
  have hsch := survives hx hy hn
  have aux : ∀ I J, I ⊆ A → J ⊆ B → #A+#B ≤ #I+#J+1 →
      (¬ products I J ⊆ twice A B) →
      products (X ∩ I) (Y ∩ J) ⊆ twice X Y → False := by
    intro I J hi hj hs hn' hsub
    have he : products X Y ∩ products I J ⊆ twice A B := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
      obtain ⟨a,ha,b,hb,ab⟩ := memP.mp h₁
      obtain ⟨c,hc',d,hd,cd⟩ := memP.mp h₂
      by_contra hnz
      obtain ⟨rfl,rfl⟩ := same hnz (hx ha) (hy hb) ab (hi hc') (hj hd) cd
      exact hnz (monoT hx hy (hsub (memP.mpr
        ⟨_,mem_inter.mpr ⟨ha,hc'⟩,_,mem_inter.mpr ⟨hb,hd⟩,ab⟩)))
    have e := count hp (monoP hi hj) he
    have hs' := survives hi hj hn'
    omega
  unfold NoLine at hc
  rcases not_and_or.mp hc with he|he
  · obtain ⟨a,ha⟩ := not_forall.mp he
    refine aux (A.erase a) B (erase_subset _ _) (Subset.refl _) ?_ (hbad.2.1 a) ?_
    · have h := eraseSize A a
      omega
    · refine (monoP ?_ inter_subset_left).trans (not_not.mp ha)
      intro t ht'
      obtain ⟨htx,hta⟩ := mem_inter.mp ht'
      exact mem_erase.mpr ⟨(mem_erase.mp hta).1,htx⟩
  · obtain ⟨b,hb⟩ := not_forall.mp he
    refine aux A (B.erase b) (Subset.refl _) (erase_subset _ _) ?_ (hbad.2.2 b) ?_
    · have h := eraseSize B b
      omega
    · refine (monoP inter_subset_left ?_).trans (not_not.mp hb)
      intro t ht'
      obtain ⟨hty,htb⟩ := mem_inter.mp ht'
      exact mem_erase.mpr ⟨(mem_erase.mp htb).1,hty⟩

private def Matching (A B : Finset G) : Prop :=
  (∀ a ∈ A, #(row a B ∩ singles A B) ≤ 1) ∧
  (∀ b ∈ B, #(col A b ∩ singles A B) ≤ 1)

private lemma matching (hbad : Bad A B) (ho : Optimal A B) : Matching A B := by
  have aux : ∀ X Y R, X ⊆ A → Y ⊆ B → #A+#B ≤ #X+#Y+1 →
      (¬ products X Y ⊆ twice A B) →
      (R ∩ singles A B) ∩ products X Y ⊆ (∅ : Finset G) →
      #(R ∩ singles A B) ≤ 1 := by
    intro X Y R hx hy hs hn he
    have h := thin hbad ho hx hy hs hn
    have hr : R ∩ singles A B ⊆ products A B :=
      fun _ ht => (memS.mp (mem_inter.mp ht).2).1
    have e := count hr (monoP hx hy) he
    rw [card_empty] at e
    omega
  constructor
  · intro a ha
    refine aux (A.erase a) B (row a B) (erase_subset _ _) (Subset.refl _) ?_
      (hbad.2.1 a) ?_
    · have e := eraseSize A a
      omega
    intro z hz
    obtain ⟨hr,hp⟩ := mem_inter.mp hz
    obtain ⟨hrow,hz'⟩ := mem_inter.mp hr
    obtain ⟨b,hb,ab⟩ := rowMem.mp hrow
    obtain ⟨c,hc,d,hd,cd⟩ := memP.mp hp
    obtain ⟨hne,hc'⟩ := mem_erase.mp hc
    exact (hne (same (memS.mp hz').2 hc' hd cd ha hb ab).1).elim
  · intro b hb
    refine aux A (B.erase b) (col A b) (Subset.refl _) (erase_subset _ _) ?_
      (hbad.2.2 b) ?_
    · have e := eraseSize B b
      omega
    intro z hz
    obtain ⟨hr,hp⟩ := mem_inter.mp hz
    obtain ⟨hcol,hz'⟩ := mem_inter.mp hr
    obtain ⟨a,ha,ab⟩ := colMem.mp hcol
    obtain ⟨c,hc,d,hd,cd⟩ := memP.mp hp
    obtain ⟨hne,hd'⟩ := mem_erase.mp hd
    exact (hne (same (memS.mp hz').2 hc hd' cd ha hb ab).2).elim

private lemma cross_unique (hbad : Bad A B) (hm : Matching A B)
    (hu : u ∈ A) (hv : v ∈ B) (hs : u*v ∈ singles A B) :
    ∃ x : G, x ≠ 1 ∧ u*x ∈ A ∧ x*v ∈ B := by
  let R := insert (u*v) (twice A B)
  have aux : ∀ I : Finset G, u*v ∈ I → I ⊆ products A B →
      #(I ∩ singles A B) ≤ 1 → I ⊆ R := by
    intro I hI hi hc t ht
    by_cases h : t ∈ twice A B
    · exact mem_insert.mpr (.inr h)
    have he := card_le_one.mp hc t (mem_inter.mpr ⟨ht,memS.mpr ⟨hi ht,h⟩⟩)
      (u*v) (mem_inter.mpr ⟨hI,hs⟩)
    exact mem_insert.mpr (.inl he)
  refine crossing (aux (col A v) (colMem.mpr ⟨u,hu,rfl⟩) (colP A hv) (hm.2 v hv))
    (aux (row u B) (rowMem.mpr ⟨v,hv,rfl⟩) (rowP hu B) (hm.1 u hu)) ?_
  have h := hbad.1
  have e := card_le_card (show twice A B ⊆ products A B from filter_subset _ _)
  have f : #R = #(twice A B)+1 := card_insert_of_notMem (memS.mp hs).2
  omega

/-! ## Step 2: common old unique products cannot fit on a transformed line -/

private lemma pull {a b x : G}
    (h : (a ∈ ap A x ∧ b ∈ bp B x) ∨ (a ∈ am A x ∧ b ∈ bm B x)) :
    (a ∈ A ∧ b ∈ B) ∨ (a*x⁻¹ ∈ A ∧ x*b ∈ B) := by
  have he : (a ∈ A ∧ b ∈ B) ∨ (a ∈ col A x ∧ b ∈ row x⁻¹ B) := by
    simp only [ap,bp,am,bm,mem_union,mem_inter] at h
    tauto
  rcases he with h₁|⟨hc,hr⟩
  · exact .inl h₁
  obtain ⟨c,hc',rfl⟩ := colMem.mp hc
  obtain ⟨d,hd',rfl⟩ := rowMem.mp hr
  right
  simpa using And.intro hc' hd'

private lemma no_line_of_common {x : G} {U : Finset G}
    (hm : Matching A B) (hU : 3 ≤ #U)
    (hs : U ⊆ singles A B) (hs' : U ⊆ singles X Y)
    (hxy : ∀ a ∈ X, ∀ b ∈ Y,
      (a ∈ ap A x ∧ b ∈ bp B x) ∨ (a ∈ am A x ∧ b ∈ bm B x)) :
    NoLine X Y := by
  have small : ∀ I J : Finset G, #I ≤ 1 → #J ≤ 1 → U ⊆ I ∪ J → False := by
    intro I J hi hj hu
    have e := (card_le_card hu).trans (card_union_le I J)
    omega
  constructor
  · intro r hh
    let L := fun a => if a ∈ A then row a B ∩ singles A B else ∅
    have lowL : ∀ a, #(L a) ≤ 1 := by
      intro a
      unfold L
      split
      · exact hm.1 a (by assumption)
      · simp
    refine small _ _ (lowL r) (lowL (r*x⁻¹)) ?_
    intro z hz
    obtain ⟨hp,hn⟩ := memS.mp (hs' hz)
    obtain ⟨a,ha,b,hb,e⟩ := memP.mp hp
    have er : a = r := by
      by_contra h
      exact hn (hh (memP.mpr ⟨a,mem_erase.mpr ⟨h,ha⟩,b,hb,e⟩))
    subst a
    rcases pull (hxy r ha b hb) with ⟨hr,ht⟩|⟨hr,ht⟩
    · apply mem_union_left
      rw [show L r = row r B ∩ singles A B from ite_eq_left hr]
      exact mem_inter.mpr ⟨rowMem.mpr ⟨b,ht,e⟩,hs hz⟩
    · apply mem_union_right
      rw [show L (r*x⁻¹) = row (r*x⁻¹) B ∩ singles A B from ite_eq_left hr]
      exact mem_inter.mpr ⟨rowMem.mpr ⟨x*b,ht,by simp [mul_assoc,e]⟩,hs hz⟩
  · intro c hh
    let L := fun b => if b ∈ B then col A b ∩ singles A B else ∅
    have lowL : ∀ b, #(L b) ≤ 1 := by
      intro b
      unfold L
      split
      · exact hm.2 b (by assumption)
      · simp
    refine small _ _ (lowL c) (lowL (x*c)) ?_
    intro z hz
    obtain ⟨hp,hn⟩ := memS.mp (hs' hz)
    obtain ⟨a,ha,b,hb,e⟩ := memP.mp hp
    have ec : b = c := by
      by_contra h
      exact hn (hh (memP.mpr ⟨a,ha,b,mem_erase.mpr ⟨h,hb⟩,e⟩))
    subst b
    rcases pull (hxy a ha c hb) with ⟨hr,ht⟩|⟨hr,ht⟩
    · apply mem_union_left
      rw [show L c = col A c ∩ singles A B from ite_eq_left ht]
      exact mem_inter.mpr ⟨colMem.mpr ⟨a,hr,e⟩,hs hz⟩
    · apply mem_union_right
      rw [show L (x*c) = col A (x*c) ∩ singles A B from ite_eq_left ht]
      exact mem_inter.mpr ⟨colMem.mpr ⟨a*x⁻¹,hr,by simp [mul_assoc,e]⟩,hs hz⟩

private lemma many_common (hbad : Bad A B) {x z : G} (hn : z ∉ twice A B)
    (hp : z ∈ products (ap A x) (bp B x)) (hm : z ∈ products (am A x) (bm B x)) :
    ∃ U : Finset G, 3 ≤ #U ∧ U ⊆ singles A B ∧
      U ⊆ singles (ap A x) (bp B x) ∧ U ⊆ singles (am A x) (bm B x) := by
  let I := products (ap A x) (bp B x)
  let J := products (am A x) (bm B x)
  let U := (I ∩ J) \ twice A B
  have aux : ∀ t ∈ U, t ∈ singles A B ∧
      t ∈ singles (ap A x) (bp B x) ∧ t ∈ singles (am A x) (bm B x) := by
    intro t ht
    obtain ⟨h,h'⟩ := mem_sdiff.mp ht
    obtain ⟨hi,hj⟩ := mem_inter.mp h
    obtain ⟨ni,nj⟩ := common hi hj h'
    exact ⟨memS.mpr ⟨plusP A B x hi,h'⟩,memS.mpr ⟨hi,ni⟩,memS.mpr ⟨hj,nj⟩⟩
  refine ⟨U,?_,fun t ht => (aux t ht).1,
    fun t ht => (aux t ht).2.1,fun t ht => (aux t ht).2.2⟩
  have hs : I ∩ J ⊆ twice A B ∪ U := by
    intro t ht
    by_cases h : t ∈ twice A B
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,h⟩)
  have he := (count (plusP A B x) (minusP A B x) hs).trans
    (Nat.add_le_add (le_refl _) (card_union_le (twice A B) U))
  have h₁ := scherk (show (singles (ap A x) (bp B x)).Nonempty from
    ⟨z,memS.mpr ⟨hp,(common hp hm hn).1⟩⟩)
  have h₂ := scherk (show (singles (am A x) (bm B x)).Nonempty from
    ⟨z,memS.mpr ⟨hm,(common hp hm hn).2⟩⟩)
  have h₃ := balance A B x
  have h₄ := hbad.1
  omega

/-! ## Step 3: descend in one of the transforms -/

private lemma impossible (hb : Bad A B) (ho : Optimal A B) : False := by
  have hmat := matching hb ho
  obtain ⟨t,ht⟩ := single_exists hb.2
  obtain ⟨hp,hn⟩ := memS.mp ht
  obtain ⟨a,ha,b,hb',rfl⟩ := memP.mp hp
  obtain ⟨x,hx,hax,hxb⟩ := cross_unique hb hmat ha hb' ht
  obtain ⟨h₁,h₂⟩ := persists ha hb' hax hxb
  obtain ⟨U,hU,hs,hs₁,hs₂⟩ := many_common hb hn h₁ h₂
  have hl₁ := no_line_of_common (x := x) hmat hU hs hs₁
    (fun _ ha' _ hb'' => .inl ⟨ha',hb''⟩)
  have hl₂ := no_line_of_common (x := x) hmat hU hs hs₂
    (fun _ ha' _ hb'' => .inr ⟨ha',hb''⟩)
  have hsm := shrinks ha hb' hn hx hax
  have hw := hb.1
  have e₁ := card_le_card (plusP A B x)
  have e₂ := card_le_card (minusP A B x)
  have et := truncSum A B x
  have eb := balance A B x
  by_cases h : #(products (ap A x) (bp B x)) + #(twice (ap A x) (bp B x)) +
      2*(#A+#B) ≤ #(products A B) + #(twice A B) + 2*(#(ap A x)+#(bp B x))
  · have hopt := (ho (ap A x) (bp B x) ⟨by omega,hl₁⟩).2
    unfold weight at hopt
    omega
  · have hopt := (ho (am A x) (bm B x) ⟨by omega,hl₂⟩).1
    obtain ⟨sa,sb⟩ := sizes ⟨_,h₂⟩
    unfold weight at hopt
    omega

/-- Above the threshold one can delete one line to leave only repeated
products of the original table. -/
theorem one_line (A B : Finset G)
    (h : #(products A B) + #(twice A B) + 4 < 2*(#A+#B)) :
    (∃ a : G, products (A.erase a) B ⊆ twice A B) ∨
    (∃ b : G, products A (B.erase b) ⊆ twice A B) := by
  by_contra hn
  have hl : NoLine A B :=
    ⟨fun a he => hn (.inl ⟨a,he⟩), fun b he => hn (.inr ⟨b,he⟩)⟩
  obtain ⟨X,Y,hxy,ho⟩ := best Bad weight ⟨A,B,h,hl⟩
  exact impossible hxy ho

/-- Kourovka 19.26, clearing the halves and writing the maximum as a
disjunction. The finite set C is exactly the entire left coset gH. -/
theorem hamidoune (A B : Finset G) (ha : 2 ≤ #A) (hb : 2 ≤ #B) :
    2*(#A+#B) ≤ #(products A B) + #(twice A B) + 4 ∨
    ∃ (g : G) (H : Subgroup G) (C : Finset G),
      (∀ t, t ∈ C ↔ ∃ h ∈ H, g*h = t) ∧ C ⊆ twice A B ∧
      2*(#A+#B) ≤ #(products A B) + #(twice A B) + 2 * #C := by
  by_cases hw : 2*(#A+#B) ≤ #(products A B) + #(twice A B) + 4
  · exact .inl hw
  right
  suffices h : ∃ X Y : Finset G, X.Nonempty ∧ Y.Nonempty ∧
      products X Y ⊆ twice A B ∧ 2*(#A+#B) + #(twice A B) ≤
        #(products A B) + 2*(#X+#Y) by
    obtain ⟨X,Y,hx,hy,hs,he⟩ := h
    obtain ⟨g,H,C,hc,hsub,ec⟩ := coset hx hy
    refine ⟨g,H,C,hc,hsub.trans hs,?_⟩
    have e := card_le_card hs
    omega
  by_cases hp : products A B ⊆ twice A B
  · have e := card_le_card (show twice A B ⊆ products A B from filter_subset _ _)
    exact ⟨A,B,card_pos.mp (by omega),card_pos.mp (by omega),hp,by omega⟩
  obtain ⟨z,hz,hn⟩ := not_subset.mp hp
  have e := scherk (show (singles A B).Nonempty from ⟨z,memS.mpr ⟨hz,hn⟩⟩)
  rcases one_line A B (by omega) with ⟨a,hs⟩|⟨b,hs⟩
  · have ec := eraseSize A a
    exact ⟨A.erase a,B,card_pos.mp (by omega),card_pos.mp (by omega),hs,by omega⟩
  · have ec := eraseSize B b
    exact ⟨A,B.erase b,card_pos.mp (by omega),card_pos.mp (by omega),hs,by omega⟩

end Kourovka1926
