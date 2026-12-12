import Conjectures.TuzaFive.Removal
import Conjectures.TuzaFive.Saving
import Conjectures.TuzaFive.Block

/-! ## Dense packing by smooth optimization and rounding -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

open SimpleGraph

theorem Tight.contradiction {g : Sym2 V → ℝ} {err : ℝ} (t : Tight G g err)
    {z : ℕ} (p : 0 < z) (n : Fintype.card V ≤ 200000000000000*z)
    (a : 1000000000*err ≤ (z:ℝ)^2) (b : 100000000000000000000000*(z:ℝ)^2 ≤ #(middle G g)) :
    False := by
  apply large_saving (t.simple.mono (show middle G g ⊆ G from filter_subset _ _)) (light G g) p n
  · exact_mod_cast b
  · intro U
    have r := t.single U
    have lim : (#(inside (middle G g) U):ℝ) ≤ 2* #(inside (light G g) U) + (z:ℝ)^2 := by
      linarith [sq_nonneg (z:ℝ)]
    exact_mod_cast lim
  · intro U B dj
    have r := t.links dj
    have lim : (#(Links (middle G g) B U):ℝ) ≤
        #(inside (light G g) U) + (#B:ℝ)^2 + (z:ℝ)^2 := by linarith [sq_nonneg (z:ℝ)]
    exact_mod_cast lim
  intro x U h
  have lim : (#(inside (light G g) U):ℝ) ≤ (z:ℝ)^2 := by
    linarith [t.neighborhood x h,sq_nonneg (z:ℝ)]
  exact_mod_cast lim

theorem round_dense {g : Sym2 V → ℝ} (s : Simple G)
    (n : 100000000000000 ≤ Fintype.card V)
    (m : (Fintype.card V)^2 ≤ 100000 * pk G)
    (h : Clean G g (d * (Fintype.card V:ℝ)^2))
    (thin : Thin G g (d * (Fintype.card V:ℝ)^2))
    (nn : ∀ i, 0 ≤ g i) (budget : ∑ i ∈ G, g i ≤ (pk G : ℝ) + 40*(d*(Fintype.card V:ℝ)^2))
    (small : d ≤ 1/10^40) : cv G ≤ 2 * pk G := by
  by_contra! bad
  let z := Fintype.card V / 100000000000000
  have pos : 0 < z := by unfold z;omega
  have low : 100000000000000*z ≤ Fintype.card V := by unfold z;omega
  have up : Fintype.card V ≤ 200000000000000*z := by unfold z;omega
  obtain ⟨k,y⟩ := totals s h nn budget bad
  have t : Tight G g (d*(Fintype.card V:ℝ)^2) := ⟨h,thin,s,k⟩
  have est : (Fintype.card V:ℝ)^2 ≤ (200000000000000*(z:ℝ))^2 := by
    gcongr; exact_mod_cast up
  apply t.contradiction pos up
  · linarith only [est,mul_le_mul_of_nonneg_right small (sq_nonneg (Fintype.card V:ℝ)),sq_nonneg (z:ℝ)]
  have l : (100000000000000*(z:ℝ))^2 ≤ (Fintype.card V:ℝ)^2 := by gcongr;exact_mod_cast low
  have r : (Fintype.card V:ℝ)^2 ≤ 100000*(pk G:ℝ) := by exact_mod_cast m
  linarith only [l,r,y,mul_le_mul_of_nonneg_right small (sq_nonneg (Fintype.card V:ℝ)),
    sq_nonneg (Fintype.card V:ℝ)]

theorem dense_aux (p : Param l d) (small : d ≤ 1/10^40) (m : ℕ) (large : 8 < m*d^2)
    (s : Simple G) (dense : (Fintype.card V)^2 ≤ 100000 * pk G)
    (n : 100000000000000 ≤ Fintype.card V)
    (u : 4*(2^m*l) ≤ d*d*Fintype.card V)
    (v : 2*(2^m*l) < triangleRemovalBound d*d*Fintype.card V) :
    cv G ≤ 2*pk G := by
  by_cases pos : 0 < (#G:ℝ)
  case neg =>
    have zero : #G = 0 := by exact_mod_cast (show (#G:ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) #G])
    have := cover (G := G) (X := G) (fun _ _ _ a _ _ => .inl a)
    omega
  obtain ⟨L,q,b,w,h,c⟩ := prices G pos p large
  have cheap := h.clean q s (by linarith only [b,v])
  have thin := h.thin q s (by linarith only [b,u])
  have nn (e) : 0 ≤ inflate G w d e := by
    have := rate_nn q G w e
    have := p.pos
    unfold inflate;positivity
  apply round_dense s n dense cheap thin nn _ small
  unfold inflate
  rw [← mul_sum]
  have z := (h.charge_le q).trans (h.limit q)
  linarith only [c,mul_le_mul_of_nonneg_left z q.pos.le,
    mul_le_mul_of_nonneg_left (sq_bound s) q.pos.le,mul_nonneg q.pos.le pos.le]

theorem dense_order (p : Param l d) (small : d ≤ 1/10^40)
    {m : ℕ} (large : 8 < m*d^2) :
    ∃ N : ℕ, ∀ {V : Type*} [DecidableEq V] [Fintype V] (G : Ed V),
      Simple G → N ≤ Fintype.card V → (Fintype.card V)^2 ≤ 100000 * pk G →
        cv G ≤ 2*pk G := by
  obtain ⟨a,ha⟩ := exists_nat_gt (4*(2^m*l)/(d*d))
  obtain ⟨b,hb⟩ := exists_nat_gt (2*(2^m*l)/(triangleRemovalBound d*d))
  refine ⟨100000000000000+a+b,?_⟩
  intro V _ _ G s n k
  apply dense_aux p small m large s k (by omega)
  · rw [mul_comm (d*d)]
    have r : (a:ℝ) ≤ Fintype.card V := by exact_mod_cast (show a ≤ Fintype.card V by omega)
    exact ((div_lt_iff₀ (mul_pos p.pos p.pos)).mp (ha.trans_le r)).le
  rw [mul_comm (triangleRemovalBound d*d)]
  have r : (b:ℝ) ≤ Fintype.card V := by exact_mod_cast (show b ≤ Fintype.card V by omega)
  exact (div_lt_iff₀ (mul_pos (triangleRemovalBound_pos p.pos) p.pos)).mp (hb.trans_le r)

/-- Dense packing needs no edge-count hypothesis. -/
theorem dense_case :
    ∃ N : ℕ, ∀ {V : Type*} [DecidableEq V] [Fintype V] (G : Ed V),
      Simple G → N ≤ Fintype.card V → (Fintype.card V)^2 ≤ 100000 * pk G →
        cv G ≤ 2*pk G := by
  exact dense_order (l := 10^81) (d := 1/10^40) (m := 10^81)
    (by constructor <;> norm_num) le_rfl (by norm_num)

end Smooth
end TuzaFive
end
