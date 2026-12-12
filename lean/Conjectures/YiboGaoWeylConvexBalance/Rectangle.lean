import Conjectures.YiboGaoWeylConvexBalance.Product
import Conjectures.YiboGaoWeylConvexBalance.Rank

namespace YiboGaoWeylConvexBalance.Diagram.Projection

/-! Missing steps in a factor can be filled independently. -/

open CoxeterSystem Cuts Finset

variable {B D W V : Type} [Group W] [Group V] {M : CoxeterMatrix B}
  {N : CoxeterMatrix D} (f : Projection M N) (cs : CoxeterSystem M W) (sys : CoxeterSystem N V)

noncomputable section
open Classical

lemma split_dist (x y : W) :
    Cuts.dist cs x y = Cuts.dist sys (f.pr cs sys x) (f.pr cs sys y) +
      Cuts.dist cs (f.rest cs x) (f.rest cs y) := by
  unfold Cuts.dist
  rw [f.split_length cs sys (y*x⁻¹),map_mul,map_inv,map_mul,map_inv]

def mix (v : V) (x : W) := f.inc cs sys v * f.rest cs x

@[simp] lemma pr_mix (v : V) (x : W) : f.pr cs sys (f.mix cs sys v x) = v := by
  simp [mix,pr_rest]

@[simp] lemma rest_mix (v : V) (x : W) : f.rest cs (f.mix cs sys v x) = f.rest cs x := by
  simp [mix,rest_rest]

variable {C : Finset W}

lemma fill (cv : Cuts.Convex cs C) {x y : W} (hx : x ∈ C) (hy : y ∈ C) (v : V)
    (between : Cuts.dist sys (f.pr cs sys x) v + Cuts.dist sys v (f.pr cs sys y) =
      Cuts.dist sys (f.pr cs sys x) (f.pr cs sys y)) : f.mix cs sys v x ∈ C := by
  apply cv _ hx _ hy
  rw [f.split_dist cs sys x _,f.split_dist cs sys (f.mix cs sys v x) _,
    f.split_dist cs sys x y,f.pr_mix,f.rest_mix]
  have z : Cuts.dist cs (f.rest cs x) (f.rest cs x) = 0 := by simp [Cuts.dist]
  omega

lemma projected (cv : Cuts.Convex cs C) : Cuts.Convex sys (C.image (f.pr cs sys)) := by
  intro u hu v hv t h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨_,f.fill cs sys cv hx hy t h,f.pr_mix cs sys t x⟩

lemma product_set (cv : Cuts.Convex cs C) (w : W) :
    w ∈ C ↔ f.pr cs sys w ∈ C.image (f.pr cs sys) ∧ f.rest cs w ∈ C.image (f.rest cs) := by
  constructor
  · intro h
    exact ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
  rintro ⟨a,b⟩
  obtain ⟨x,hx,he⟩ := mem_image.mp b
  obtain ⟨y,hy,hg⟩ := mem_image.mp a
  have t := f.fill cs sys cv hx hy (f.pr cs sys y) (by simp [Cuts.dist])
  rwa [mix,hg,he,f.split_word] at t

/-- Product with the complementary factor, keeping the component
value first. -/
def rectangle (cv : Cuts.Convex cs C) :
    ↥C ≃ (↥(C.image (f.pr cs sys)) × ↥(C.image (f.rest cs))) where
  toFun w := (⟨_,mem_image_of_mem _ w.property⟩,⟨_,mem_image_of_mem _ w.property⟩)
  invFun z := ⟨f.inc cs sys z.1.val * z.2.val,by
    obtain ⟨⟨v,hv⟩,⟨u,hu⟩⟩ := z
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    change f.mix cs sys v x ∈ C
    rw [f.product_set cs sys cv,f.pr_mix,f.rest_mix]
    exact ⟨hv,mem_image_of_mem _ hx⟩⟩
  left_inv w := Subtype.ext (f.split_word cs sys w.val)
  right_inv z := by
    obtain ⟨⟨v,hv⟩,⟨u,hu⟩⟩ := z
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact Prod.ext (Subtype.ext (f.pr_mix cs sys v x)) (Subtype.ext (f.rest_mix cs sys v x))

lemma scale (cv : Cuts.Convex cs C) :
    C.card = (C.image (f.pr cs sys)).card * (C.image (f.rest cs)).card := by
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_congr (f.rectangle cs sys cv)

lemma reflection {t : V} (h : sys.IsReflection t) : cs.IsReflection (f.inc cs sys t) := by
  obtain ⟨v,i,rfl⟩ := h
  exact ⟨f.inc cs sys v,f.e i,by rw [map_mul,map_inv,map_mul,inc_simple]⟩

lemma inversion {t : V} (h : sys.IsReflection t) (w : W) :
    cs.IsRightInversion w (f.inc cs sys t) ↔ sys.IsRightInversion (f.pr cs sys w) t := by
  rw [IsRightInversion,IsRightInversion,and_iff_right (f.reflection cs sys h),and_iff_right h,
    f.split_length cs sys (w * _),f.split_length cs sys w,map_mul,map_mul,pr_inc,
    rest_inc,mul_one,Nat.add_lt_add_iff_right]

lemma sides (cv : Cuts.Convex cs C) {t : V} (h : sys.IsReflection t) (b : Bool) :
    cutCount cs (· ∈ C) (f.inc cs sys t) b =
      cutCount sys (· ∈ C.image (f.pr cs sys)) t b * (C.image (f.rest cs)).card := by
  let P (v : ↥(C.image (f.pr cs sys))) := decide (sys.IsRightInversion v.val t) = b
  let R := ↥(C.image (f.rest cs))
  let split : {z : ↥(C.image (f.pr cs sys)) × R // P z.1} ≃ Subtype P × R :=
    { toFun := fun z => (⟨z.val.1,z.property⟩,z.val.2)
      invFun := fun z => ⟨(z.1.val,z.2),z.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eq (w : ↥C) : decide (cs.IsRightInversion w.val (f.inc cs sys t)) = b ↔
      P ((f.rectangle cs sys cv w).1) := by
    change _ ↔ decide (sys.IsRightInversion (f.pr cs sys w.val) t) = b
    simp [f.inversion cs sys h]
  have e := (Equiv.subtypeEquiv (f.rectangle cs sys cv) (p := fun w =>
    decide (cs.IsRightInversion w.val (f.inc cs sys t)) = b) (q := fun z => P z.1) eq).trans split
  have n : Nat.card R = (C.image (f.rest cs)).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (Nat.card_congr e).trans ((Nat.card_prod _ _).trans (by rw [n]; rfl))

lemma transfer (cv : Cuts.Convex cs C) {k : ℕ}
    (h : AtLeast sys (C.image (f.pr cs sys)) k) : AtLeast cs C k := by
  obtain ⟨t,ht,le⟩ := h
  refine ⟨_,f.reflection cs sys ht,?_⟩
  rw [f.scale cs sys cv,minority,f.sides cs sys cv ht,f.sides cs sys cv ht]
  unfold minority at le
  rcases le_total (cutCount sys (· ∈ C.image (f.pr cs sys)) t true)
      (cutCount sys (· ∈ C.image (f.pr cs sys)) t false) with u|u
  · rw [min_eq_left (Nat.mul_le_mul_right _ u),← Nat.mul_assoc]
    rw [min_eq_left u] at le
    exact Nat.mul_le_mul_right _ le
  · rw [min_eq_right (Nat.mul_le_mul_right _ u),← Nat.mul_assoc]
    rw [min_eq_right u] at le
    exact Nat.mul_le_mul_right _ le

end

end YiboGaoWeylConvexBalance.Diagram.Projection
