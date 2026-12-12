import Conjectures.NbKLevels

/-! Degree accounting on the two active paths. Intervals that
only touch contribute twice to directed incidence counts. Strict
overlaps are charged at the later start, correcting for ties. -/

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


def bit (h : Prop) : ℤ := if h then 1 else 0
theorem bits (T : Finset V) (q : V → Prop) [DecidablePred q] :
    ∑ y ∈ T, bit (q y) = ((T.filter q).card : ℤ) := by
  classical
  have he (y : V) : bit (q y) = @ite ℤ (q y) (‹DecidablePred q› y) 1 0 := by
    by_cases h : q y <;> simp [h,bit]
  rw [sum_congr rfl fun y _ => he y,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem height : p.R a < p.L b := by
  have hx := (p.comes (.inr 0) rfl).1
  have := p.range_act hx
  omega

theorem starts_two : (p.starts (p.R a)).card = 2 := by
  have he := p.incidence (p.R a)
  have hn := p.ends_zero (p.R a) le_rfl
  rw [if_neg p.height.ne.symm,if_pos rfl] at he
  omega

theorem touch_degree {x y : V} (hx : x ∈ p.A) (hy : y ∈ p.A) :
    bit (y ∈ G.N x) ≤ bit (p.L y ≤ p.L x ∧ p.L x < p.R y) +
      bit (p.L x ≤ p.L y ∧ p.L y < p.R x) - bit (p.L y = p.L x) +
      bit (p.R y = p.L x) + bit (p.R x = p.L y) - bit (y = x) := by
  have h1 := p.range_act hx
  have h2 := p.range_act hy
  by_cases eq : y = x
  · subst y; norm_num [bit,G.simple,h1.2.1,h1.2.1.ne.symm]
  by_cases he : y ∈ G.N x
  · have hl := p.touch (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
    have hr := p.touch (mem_filter.mp hy).1 (mem_filter.mp hx).1 (G.sym he)
    unfold bit
    split_ifs <;> omega
  · unfold bit
    split_ifs <;> omega

theorem twice : (∑ x ∈ p.A, ∑ y ∈ p.A, bit (y ∈ G.N x)) ≤ 5*(p.A.card:ℤ)-8 := by
  let f (x y : V) := bit (p.L y ≤ p.L x ∧ p.L x < p.R y)
  let g (x y : V) := bit (p.R y = p.L x)
  let w (x y : V) := bit (p.L y = p.L x)
  let z (x y : V) := bit (y = x)
  have h1 : (∑ x ∈ p.A, ∑ y ∈ p.A, f x y) ≤ 2*(p.A.card : ℤ) := by
    calc
      _ ≤ ∑ _ ∈ p.A, (2:ℤ) := by
        refine sum_le_sum fun x _ => ?_
        unfold f
        rw [bits]
        exact_mod_cast p.depth_le (p.L x)
      _ = _ := by simp [mul_comm]
  have h2 : (∑ x ∈ p.A, ∑ y ∈ p.A, z x y) = (p.A.card:ℤ) := by
    have he (x : V) (hx : x ∈ p.A) : (∑ y ∈ p.A, z x y) = 1 := by
      rw [show (∑ y ∈ p.A, z x y) = ((p.A.filter (fun y => y = x)).card:ℤ) from bits _ _]
      have hfil : p.A.filter (fun y => y = x) = {x} := by ext y; simp; grind
      rw [hfil,card_singleton]; norm_num
    rw [sum_congr rfl he]; simp
  have h3 : 2*(∑ x ∈ p.A, ∑ y ∈ p.A, g x y) - (∑ x ∈ p.A, ∑ y ∈ p.A, w x y) ≤
      2*(p.A.card:ℤ)-8 := by
    have aux (x : V) (hx : x ∈ p.A) :
        2*(∑ y ∈ p.A, g x y) - (∑ y ∈ p.A, w x y) ≤ 2 - 4*bit (p.L x = p.R a) := by
      unfold g w
      rw [bits,bits]
      change 2*((p.ends (p.L x)).card:ℤ) - ((p.starts (p.L x)).card:ℤ) ≤ _
      have ht := p.incidence (p.L x)
      have hr := p.range_act hx
      rw [if_neg (show p.L b ≠ p.L x by omega)] at ht
      have hh := p.start_le (p.L x)
      unfold bit
      split_ifs at ht ⊢ <;> omega
    have hh := sum_le_sum aux
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,bits,sum_const,nsmul_eq_mul] at hh
    change 2*(_ : ℤ)-_ ≤ (p.A.card : ℤ)*2 - 4*((p.starts (p.R a)).card:ℤ) at hh
    rw [p.starts_two] at hh
    omega
  have h4 : (∑ x ∈ p.A, ∑ y ∈ p.A, bit (y ∈ G.N x)) ≤
      ∑ x ∈ p.A, ∑ y ∈ p.A, (f x y + f y x - w x y + g x y + g y x - z x y) :=
    sum_le_sum fun x hx => sum_le_sum fun y hy => p.touch_degree hx hy
  have hf : (∑ x ∈ p.A, ∑ y ∈ p.A, f x y) = ∑ x ∈ p.A, ∑ y ∈ p.A, f y x := sum_comm
  have hg : (∑ x ∈ p.A, ∑ y ∈ p.A, g x y) = ∑ x ∈ p.A, ∑ y ∈ p.A, g y x := sum_comm
  simp only [sum_sub_distrib,sum_add_distrib] at h4
  linarith only [hf,hg,h4,h1,h2,h3]

theorem air (hx : x ∈ p.I) :
    p.A.filter (fun y => y ∈ G.N x) ⊆
      p.cover (p.L x) ∪ p.ends (p.L x) ∪ p.starts (p.R x) := by
  intro y hy
  obtain ⟨hm,he⟩ := mem_filter.mp hy
  have h1 := p.touch (mem_filter.mp hx).1 (mem_filter.mp hm).1 he
  have h2 := p.touch (mem_filter.mp hm).1 (mem_filter.mp hx).1 (G.sym he)
  have h3 := p.short hx
  simp only [cover,ends,starts,mem_union,mem_filter,hm,true_and]
  omega

theorem idle_degree (hx : x ∈ p.I) :
    (∑ y ∈ p.A, bit (y ∈ G.N x)) + 2*(bit (x ∈ G.N a)+bit (x ∈ G.N b)) ≤ 6 := by
  rw [bits]
  have hh := card_le_card (p.air hx)
  have h1 := card_union_le (p.cover (p.L x)) (p.ends (p.L x))
  have h2 := card_union_le (p.cover (p.L x) ∪ p.ends (p.L x)) (p.starts (p.R x))
  have h3 := p.depth_le (p.L x)
  have h4 := p.end_le (p.L x)
  have h5 := p.start_le (p.R x)
  have h6 : x ∈ G.N a → (p.ends (p.L x)).card = 0 :=
    fun ha => p.ends_zero _ (p.start (mem_filter.mp hx).1 ha)
  have h7 : x ∈ G.N b → (p.starts (p.R x)).card = 0 :=
    fun hb => p.starts_zero _ (p.stop (mem_filter.mp hx).1 hb)
  have hu : ((p.A.filter (fun y => y ∈ G.N x)).card : ℤ) ≤
      ((p.cover (p.L x)).card : ℤ) + (p.ends (p.L x)).card + (p.starts (p.R x)).card := by
    exact_mod_cast (show (p.A.filter (fun y => y ∈ G.N x)).card ≤
        (p.cover (p.L x)).card + (p.ends (p.L x)).card + (p.starts (p.R x)).card by omega)
  apply le_trans (add_le_add_left hu _)
  unfold bit
  split_ifs with ha hb hb
  · have := h6 ha; have := h7 hb; omega
  · have := h6 ha; omega
  · have := h7 hb; omega
  · omega

end Match
end Pair
end Block
end Net
end NbK
