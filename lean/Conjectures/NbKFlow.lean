import Conjectures.NbKZone

/-! Composition of unit flows in two-terminal intervals. The accounting
uses the real degree internally, and reserves a fictitious stub only
at the endpoints. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block

def deg (G : Net V) (S : Finset V) (x : V) := (G.N x ∩ S).card
def extDeg (G : Net V) (S : Finset V) (x : V) := (G.N x).card - deg G S x

def load (G : Net V) (F : V → V → ℝ) (x : V) := ∑ y ∈ G.N x, F x y ^ 2
def price (G : Net V) (S : Finset V) (a b : V) (F : V → V → ℝ) (x : V) :=
  if x = a ∨ x = b then pole (deg G S x) (extDeg G S x) (load G F x)
  else 11*G.halfCost x * load G F x

def expense (G : Net V) (S : Finset V) (a b : V) (F : V → V → ℝ) :=
  ∑ x ∈ S, price G S a b F x

structure Flow (G : Net V) (S : Finset V) (a b : V) (F : V → V → ℝ) : Prop where
  skew : G.Skew F
  bal : ∀ z, G.div F z = unitSupply a b z
  support : ∀ u v, v ∈ G.N u → F u v ≠ 0 → u ∈ S ∧ v ∈ S
  lo : load G F a ≤ 1
  hi : load G F b ≤ 1

variable {F J : V → V → ℝ}
theorem Flow.positive (f : Flow G S a b F) {z : V} (hn : unitSupply a b z ≠ 0) :
    1 ≤ deg G S z := by
  apply card_pos.mpr
  by_contra hm
  apply hn
  rw [← f.bal]
  refine sum_eq_zero fun y hy => ?_
  by_contra hh
  exact hm ⟨y,mem_inter.mpr ⟨hy,(f.support z y hy hh).2⟩⟩

theorem Flow.add_load (f : Flow G X a x F) (g : Flow G Y x b J)
    (d : Split G S a b x X Y) (z : V) :
    load G (F+J) z = load G F z + load G J z := by
  unfold load
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  by_cases hu : F z w = 0
  · simp [hu]
  by_cases hv : J z w = 0
  · simp [hv]
  obtain ⟨f1,f2⟩ := f.support _ _ hw hu
  obtain ⟨g1,g2⟩ := g.support _ _ hw hv
  exfalso
  have he : w = z := (d.only f2 g2).trans (d.only f1 g1).symm
  exact G.simple z (he ▸ hw)

theorem Flow.load_zero (f : Flow G S a b F) {z : V} (hz : z ∉ S) : load G F z = 0 := by
  refine sum_eq_zero fun w hw => ?_
  have he : F z w = 0 := Classical.byContradiction fun hn => hz (f.support _ _ hw hn).1
  rw [he]; norm_num

theorem Flow.add (f : Flow G X a x F) (g : Flow G Y x b J)
    (d : Split G S a b x X Y) : Flow G S a b (F+J) := by
  refine ⟨fun u v hv => ?_,fun z => ?_,fun u v hv he => ?_,?_,?_⟩
  · simp only [Pi.add_apply, f.skew u v hv, g.skew u v hv]
    ring
  · simp only [div, Pi.add_apply, sum_add_distrib]
    change G.div F z + G.div J z = _
    rw [f.bal,g.bal, unitSupply, unitSupply, unitSupply]; ring
  · by_cases hf : F u v = 0
    · have hJ : J u v ≠ 0 := by simpa [hf] using he
      exact ⟨d.flip.sub (g.support u v hv hJ).1,d.flip.sub (g.support u v hv hJ).2⟩
    · exact ⟨d.sub (f.support u v hv hf).1,d.sub (f.support u v hv hf).2⟩
  · rw [f.add_load g d,g.load_zero d.flip.out,add_zero]
    exact f.lo
  · rw [f.add_load g d,f.load_zero d.out,zero_add]
    exact g.hi

theorem degree_sum (d : Split G S a b x X Y) (h : Zone G s t S a b) :
    deg G X x + deg G Y x = (G.N x).card := by
  have hd : Disjoint (G.N x ∩ X) (G.N x ∩ Y) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    have he := d.only (mem_inter.mp hy).2 (mem_inter.mp hy').2
    exact G.simple x (he ▸ (mem_inter.mp hy).1)
  have he : (G.N x ∩ X) ∪ (G.N x ∩ Y) = G.N x := by
    rw [← inter_union_distrib_left, d.union]
    exact inter_eq_left.mpr (h.inside _ (d.sub d.mem) d.an.symm d.bn.symm)
  rw [deg,deg,← card_union_of_disjoint hd,he]

theorem price_side (d : Split G S a b x X Y) (f : Flow G X a x F)
    (g : Flow G Y x b J) {z : V} (hz : z ∈ X) (hne : z ≠ x) :
    price G S a b (F+J) z = price G X a x F z := by
  have hn : z ∉ Y := fun hy => hne (d.only hz hy)
  have hb : z ≠ b := fun he => hn (he.symm ▸ d.by')
  have eq : G.N z ∩ X = G.N z ∩ S := by
    ext w
    rw [mem_inter,mem_inter]
    exact ⟨fun hh => ⟨hh.1,d.sub hh.2⟩,fun hh => ⟨hh.1,d.keep hz hne hh.2 hh.1⟩⟩
  simp only [price,extDeg,deg,eq,f.add_load g d,g.load_zero hn,add_zero,hb,hne]

theorem price_side' (d : Split G S a b x X Y) (f : Flow G X a x F)
    (g : Flow G Y x b J) {z : V} (hz : z ∈ Y) (hne : z ≠ x) :
    price G S a b (F+J) z = price G Y x b J z := by
  have hn : z ∉ X := fun hx => hne (d.only hx hz)
  have ha : z ≠ a := fun he => hn (he.symm ▸ d.ax)
  have eq : G.N z ∩ Y = G.N z ∩ S := by
    ext w
    rw [mem_inter,mem_inter]
    exact ⟨fun hh => ⟨hh.1,d.flip.sub hh.2⟩,fun hh => ⟨hh.1,d.flip.keep hz hne hh.2 hh.1⟩⟩
  simp only [price,extDeg,deg,eq,f.add_load g d,f.load_zero hn,zero_add,ha,hne,
    false_or]

theorem joint (d : Split G S a b x X Y) (h : Zone G s t S a b)
    (f : Flow G X a x F) (g : Flow G Y x b J) :
    price G S a b (F+J) x + (2-toll) ≤ price G X a x F x + price G Y x b J x := by
  have hl := f.positive (z := x) (by simp [unitSupply,d.an.symm])
  have hr := g.positive (z := x) (by simp [unitSupply,d.bn.symm])
  have hs := degree_sum d h
  have hn : 2 ≤ (G.N x).card := by omega
  have hd : (2:ℝ) ≤ G.d x := by unfold Net.d; exact_mod_cast hn
  have he : 11*G.halfCost x = rate (deg G X x + deg G Y x) := by
    rw [halfCost, max_eq_right (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hd)),hs]
    unfold rate Net.d; ring
  have hex : extDeg G X x = deg G Y x := by unfold extDeg; omega
  have hey : extDeg G Y x = deg G X x := by unfold extDeg; omega
  simp only [price, d.an.symm, d.bn.symm, false_or, true_or, or_true, ite_true, ite_false, he, hex,
    hey, f.add_load g d]
  exact glue hl hr f.hi g.lo

theorem splice (d : Split G S a b x X Y) (h : Zone G s t S a b)
    (f : Flow G X a x F) (g : Flow G Y x b J) :
    expense G S a b (F+J) + (2-toll) ≤ expense G X a x F + expense G Y x b J := by
  let c := price G S a b (F+J)
  have he : (∑ z ∈ X ∪ Y, c z) + (∑ z ∈ X ∩ Y, c z) =
      (∑ z ∈ X, c z) + (∑ z ∈ Y, c z) := sum_union_inter
  rw [d.union,d.inter,sum_singleton] at he
  have h1 : (∑ z ∈ X, c z) + price G X a x F x = expense G X a x F + c x := by
    rw [expense,← sum_erase_add _ c d.mem,← sum_erase_add _ (price G X a x F) d.mem]
    have eq : ∑ z ∈ X.erase x, c z = ∑ z ∈ X.erase x, price G X a x F z :=
      sum_congr rfl fun z hz => price_side d f g (mem_erase.mp hz).2 (mem_erase.mp hz).1
    rw [eq]; ring
  have h2 : (∑ z ∈ Y, c z) + price G Y x b J x = expense G Y x b J + c x := by
    rw [expense,← sum_erase_add _ c d.flip.mem,← sum_erase_add _ (price G Y x b J) d.flip.mem]
    have eq : ∑ z ∈ Y.erase x, c z = ∑ z ∈ Y.erase x, price G Y x b J z :=
      sum_congr rfl fun z hz => price_side' d f g (mem_erase.mp hz).2 (mem_erase.mp hz).1
    rw [eq]; ring
  have hj : c x + (2-toll) ≤ price G X a x F x + price G Y x b J x := joint d h f g
  change (∑ z ∈ S, c z) + (2-toll) ≤ _
  linarith only [h1,h2,he,hj]

theorem root_budget (h : a ≠ b) (f : Flow G univ a b F) :
    G.budget F ≤ expense G univ a b F := by
  let g (x y : V) := G.halfCost x * F x y ^ 2
  have he : G.arcs (fun x y => G.tariff x y * F x y ^ 2) =
      G.arcs (fun x y => g x y + g y x) :=
    arcs_congr fun x y hy => by rw [tariff]; unfold g; rw [f.skew x y hy]; ring
  have he' : G.budget F = ∑ x, 11 * G.halfCost x * load G F x := by
    have hs := G.swap g
    rw [budget, he]
    have hu : (∑ x, 11 * G.halfCost x * load G F x) = 11 * G.arcs g := by
      simp only [arcs,g,load,mul_sum,mul_assoc]
    rw [hu]
    simp only [arcs,sum_add_distrib] at hs ⊢
    linarith only [hs]
  rw [he',expense]
  refine sum_le_sum fun x _ => ?_
  unfold price
  split
  next hx =>
    have hn : unitSupply a b x ≠ 0 := by
      rcases hx with rfl|rfl <;> simp [unitSupply,h,h.symm]
    have hd := f.positive hn
    simp only [deg,extDeg,inter_univ,Nat.sub_self] at hd ⊢
    exact root hd (sum_nonneg fun _ _ => sq_nonneg _)
  next => exact le_rfl

end Block
end Net
end NbK
