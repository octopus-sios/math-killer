import Conjectures.NbKTally
import Conjectures.NbKLarge

/-! From the level counts to the two incidence estimates needed
for the sharp price. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block
namespace Pair
open Assignment

namespace Match
variable (p : Match G S a b)


theorem at_source : (p.A ∩ G.N a).card = 2 := by
  let f (z : Fin 2) := col (p.f (.inr z))
  have hi : Function.Injective f := by
    intro i j he
    have hne := p.distinct (.inr i) rfl
    exact Sum.inr.inj (p.f.injective (col_inj he hne))
  have hs : univ.image f ⊆ p.A ∩ G.N a := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr (p.comes (.inr i) rfl)
  have hl := card_le_card hs
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hl
  refine le_antisymm (le_trans (card_le_card ?_) (p.start_le (p.R a))) hl
  intro x hx
  obtain ⟨hm,he⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨hm,le_antisymm (p.start (mem_filter.mp hm).1 he) (p.range_act hm).1⟩

theorem at_sink : (p.A ∩ G.N b).card = 2 := by
  let f (z : Fin 2) := row (p.f.symm (.inr z))
  have hi : Function.Injective f := by
    intro i j he
    have hne := (p.act (p.goes (.inr i) rfl).1).2.1
    exact Sum.inr.inj (p.f.symm.injective (row_inj he hne))
  have hs : univ.image f ⊆ p.A ∩ G.N b := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr (p.goes (.inr i) rfl)
  have hl := card_le_card hs
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hl
  refine le_antisymm (le_trans (card_le_card ?_) (p.end_le (p.L b))) hl
  intro x hx
  obtain ⟨hm,he⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨hm,le_antisymm (p.range_act hm).2.2 (p.stop (mem_filter.mp hm).1 he)⟩

theorem many (h : (common G S a b).card ≤ 1) : 3 ≤ p.A.card := by
  have hs : (p.A ∩ G.N a) ∩ (p.A ∩ G.N b) ⊆ common G S a b := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    have hm := (p.act (mem_inter.mp ha).1).1
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp ha).2,hm⟩,
      mem_inter.mpr ⟨(mem_inter.mp hb).2,hm⟩⟩
  have hu : (p.A ∩ G.N a) ∪ (p.A ∩ G.N b) ⊆ p.A := union_subset inter_subset_left inter_subset_left
  have eq := card_union_add_card_inter (p.A ∩ G.N a) (p.A ∩ G.N b)
  rw [p.at_source,p.at_sink] at eq
  have hl := card_le_card hu
  have hr := card_le_card hs
  omega

theorem idle_once (h : 3 ≤ p.A.card) (hx : x ∈ p.I) :
    bit (x ∈ G.N a) + bit (x ∈ G.N b) ≤ 1 := by
  unfold bit
  split_ifs with ha hb <;> try omega
  have lo := p.start (mem_filter.mp hx).1 ha
  have hi := p.stop (mem_filter.mp hx).1 hb
  have hs := p.short hx
  have sub : p.A ⊆ p.starts (p.R a) := by
    intro z hz
    have := p.range_act hz
    exact mem_filter.mpr ⟨hz,by omega⟩
  have := card_le_card sub
  rw [p.starts_two] at this
  omega

theorem sum_all (h : Zone G s t S a b) (g : V → ℤ) :
    (∑ x ∈ S, g x) = g a + g b + (∑ x ∈ p.A, g x) + (∑ x ∈ p.I, g x) := by
  have hs : insert a (insert b (Core S a b)) = S := by
    ext x; by_cases ha : x = a
    · subst x; simp [h.start]
    by_cases hb : x = b
    · subst x; simp [h.stop]
    simp [Core,ha,hb]
  have hw : (∑ x ∈ S, g x) = g a + (g b + ∑ x ∈ Core S a b, g x) := by
    conv_lhs => rw [← hs]
    rw [sum_insert (by simp [Core,h.ne]),sum_insert (by simp [Core])]
  rw [hw, ← p.union,sum_union p.dis]; ring

theorem aBit (z : V) :
    (∑ x ∈ p.A, bit (x ∈ G.N z)) = ((p.A ∩ G.N z).card : ℤ) := by
  rw [bits]
  have he : p.A.filter (fun y => y ∈ G.N z) = p.A ∩ G.N z := by ext; simp
  rw [he]

theorem outside_count (h : Zone G s t S a b) :
    ∑ x ∈ p.I, (bit (x ∈ G.N a) + bit (x ∈ G.N b)) =
      (deg G S a : ℤ) + deg G S b - 4 := by
  let g (x z : V) := bit (x ∈ G.N z)
  have he (z : V) : (deg G S z : ℤ) = g a z + g b z + ((p.A ∩ G.N z).card:ℤ) +
      (∑ x ∈ p.I, bit (x ∈ G.N z)) := by
    have hh := p.sum_all h (fun x => bit (x ∈ G.N z))
    rw [p.aBit, bits] at hh
    have eq : S.filter (fun x => x ∈ G.N z) = G.N z ∩ S := by ext; simp [and_comm]
    rw [eq] at hh
    exact hh
  have na := p.nonadj
  have nb : a ∉ G.N b := fun he => na (G.sym he)
  rw [sum_add_distrib,he a,he b,p.at_source,p.at_sink]
  simp [g,bit,na,nb,G.simple]
  <;> ring

theorem counts (h : Zone G s t S a b) (few : (common G S a b).card ≤ 1) :
    Counts G S a b p.A := by
  have hm := p.many few
  have sz := p.sum_all h (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at sz
  have out := p.outside_count h
  have hlo := sum_le_sum (s := p.I) (fun x hx => p.idle_once hm hx)
  rw [out,sum_const,nsmul_eq_mul,mul_one] at hlo
  have hhi := sum_le_sum (s := p.I) (fun x hx => p.idle_degree hx)
  rw [sum_add_distrib,← mul_sum,out,sum_const,nsmul_eq_mul] at hhi
  have hh (x : V) (hx : x ∈ p.A) :
      ((G.N x).card:ℤ) = ∑ z ∈ S, bit (x ∈ G.N z) := by
    have hi := p.act hx
    have hs := h.inside _ hi.1 hi.2.1 hi.2.2
    have eq : S.filter (fun z => x ∈ G.N z) = G.N x := by
      ext z
      rw [mem_filter]
      exact ⟨fun hz => G.sym hz.2,fun hz => ⟨hs hz,G.sym hz⟩⟩
    rw [bits,eq]
  have eq := sum_congr rfl hh
  rw [sum_comm (s := p.A) (t := S),p.sum_all h,p.aBit,p.aBit,p.at_source,p.at_sink] at eq
  simp only [Nat.cast_ofNat] at eq
  have hlow : (deg G S a : ℤ) + deg G S b - 4 ≤ (S.card:ℤ) - p.A.card - 2 := by
    linarith only [hlo,sz]
  have hu : (∑ x ∈ p.A, ((G.N x).card:ℤ)) ≤
      5*(p.A.card:ℤ) - 4 + 6*((S.card:ℤ)-p.A.card-2) - 2*((deg G S a:ℤ)+deg G S b-4) := by
    linarith only [eq,hhi,p.twice,sz]
  have hr := (Int.cast_le (R := ℝ)).mpr hlow
  have hs := (Int.cast_le (R := ℝ)).mpr hu
  push_cast at hr hs
  exact ⟨hm,hr,hs⟩

end Match
end Pair
end Block
end Net
end NbK
