import Conjectures.NbKEnvelope
import Conjectures.NbKRegions

/-! Reduction of the quadratic upper bound and quantitative necessity
to a two-terminal geometric estimate. This file does not establish
existence of the geometric decomposition. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false


namespace Net
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
variable {G : Net V} {C c ε : ℝ} {ℓ : ℕ} {P : Fin ℓ → Tile V}

def order (V : Type*) [Fintype V] : ℝ := Fintype.card V

def slack (V : Type*) [Fintype V] (C K : ℝ) :=
  order V ^ 3 / 297 + (75+C) * order V ^ 2 - K

theorem order_pos (h : G.Admissible) : 0 < order V := by
  obtain ⟨x, _⟩ := h.high
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)

structure Scales (C c ε : ℝ) : Prop where
  constant : 0 ≤ C
  price : 0 < c
  cheap : c ≤ 1
  threshold : 0 < ε
  small : 26400*ε ≤ c

namespace Regions
variable {r : G.Regions ι}

theorem Geometry.envelope (a : r.Geometry C c ε P) (h : G.Admissible)
    (u : Scales C c ε) (K : ℝ) (hk : K = G.KE ∨ K = G.KV) :
    r.prof.Envelope (order V) (r.rem ℓ) c (slack V C K) := by
  have hw : (r.W.card : ℝ) = order V - r.prof.T := r.W_eq
  have hn := order_pos h
  have hb : 0 ≤ r.rem ℓ := by rw [a.rem_eq]; exact Nat.cast_nonneg _
  have hbw : r.rem ℓ ≤ (r.W.card : ℝ) := by
    unfold rem
    linarith only [show (0:ℝ) ≤ ℓ from Nat.cast_nonneg _]
  have hl : 0 ≤ r.span c ℓ := by
    unfold span
    linarith only [hb, hbw, mul_le_of_le_one_left hb u.cheap]
  have hcross (i j : ι) (x y : V) (hx : 0 < r.m i x) (hy : 0 < r.m j y) :
      G.R x y ≤ C + r.span c ℓ := by
    by_cases hij : i = j
    · subst j
      exact (a.within i x (r.supported hx) y (r.supported hy)).trans (le_add_of_nonneg_right hl)
    exact a.cross i j hij x (r.supported hx) y (r.supported hy)
  have he := retain h r.prof r.m r.m_nn r.m_sum r.row_le u.constant hl
    (fun i x y hx hy => a.within i x (r.supported hx) y (r.supported hy)) hcross
  have hD : G.D ≤ order V ^ 2 := D_upper G
  have hK : K - G.mainTerm ≤ 27 * order V ^ 2 := (abs_le.mp (both h K hk)).2
  have hh : G.D - r.prof.S ≤ 8*order V + 2*ε*order V*r.rem ℓ := a.loss_bound
  refine ⟨hn, by linarith only [hw, hb, hbw], hb,
    by linarith only [hw, hbw, r.prof.T_nn], u.price, u.cheap, ?_⟩
  change G.mainTerm ≤ 6*order V*(G.D-r.prof.S)+ C*G.D + r.span c ℓ*r.prof.F at he
  rw [span, hw] at he
  unfold slack
  linarith only [he, hK, mul_le_mul_of_nonneg_left hD u.constant,
    mul_le_mul_of_nonneg_left hh hn.le,
    mul_le_mul_of_nonneg_right u.small (mul_nonneg hb (sq_nonneg (order V)))]

theorem Geometry.upper (a : r.Geometry C c ε P) (h : G.Admissible)
    (u : Scales C c ε) (K : ℝ) (hk : K = G.KE ∨ K = G.KV) :
    K ≤ order V ^ 3 / 297 + (75+C) * order V ^ 2 :=
  sub_nonneg.mp (a.envelope h u K hk).nonneg

theorem Geometry.necessary (a : r.Geometry C c ε P) (h : G.Admissible)
    (u : Scales C c ε) (K : ℝ) (hk : K = G.KE ∨ K = G.KV)
    (small : 1000000 * slack V C K ≤ ε * order V ^ 3) :
    let n := order V
    let E := slack V C K
    ∃ (A B : Finset V) (s t : V),
      G.Layout A B s t univ P ∧
      ε*n*((A.card : ℝ)-n/3)^2 ≤ 3600*E ∧
      ε*n*((B.card : ℝ)-n/3)^2 ≤ 3600*E ∧
      n*G.loss A s ≤ 3520*E ∧ n*G.loss B t ≤ 3520*E ∧
      c * (n-A.card-B.card-4*ℓ) * n^2 ≤ 2200*E := by
  classical
  let n := order V
  let E := slack V C K
  have env := a.envelope h u K hk
  have hn := order_pos h
  have he : ε ≤ 1 := by linarith [u.small, u.cheap]
  have large : ∀ i, ε*n ≤ r.prof.k i := a.large
  have ht := env.tight (by linarith only [small, env.nonneg,
    mul_le_mul_of_nonneg_right he (pow_nonneg hn.le 3)])
  obtain ⟨i,j,hij,hall⟩ := env.two u.threshold he large small
  have con (z : ι) :
      ∃ s ∈ r.A z, n * G.loss (r.A z) s ≤ 3520*E := by
    have hp : (0:ℝ) < (r.A z).card := (mul_pos u.threshold hn).trans_le (large z)
    obtain ⟨s,hs,hb⟩ := r.connector z (Nat.cast_pos.mp hp)
    refine ⟨s,hs,?_⟩
    unfold E n
    linarith only [ht.missing z, mul_le_mul_of_nonneg_left hb hn.le]
  have size (z : ι) : ε*n*(((r.A z).card : ℝ)-n/3)^2 ≤ 3600*E :=
    ht.sizes u.threshold.le he z (large z)
  have heq : r.prof.T = (r.A i).card + ((r.A j).card : ℝ) := by
    have hu : (univ : Finset ι) = {i,j} := by
      ext z
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      exact hall z
    unfold Profile.T
    rw [hu, sum_insert (by simpa using hij : i ∉ ({j} : Finset ι)), sum_singleton]
    rfl
  have toll : c*(n-(r.A i).card-(r.A j).card-4*ℓ)*n^2 ≤ 2200*E := by
    have htoll := ht.toll
    rw [rem, r.W_eq, heq] at htoll
    simp only [n, E, order] at htoll ⊢
    linarith only [htoll]
  have hout (i j : ι) (z : Fin ℓ) : Disjoint (r.A i ∪ r.A j) (P z).body := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have hn' := (mem_sdiff.mp (a.outside z hx')).2
    exact hn' ((r.memU x).mpr ((mem_union.mp hx).elim (fun h => ⟨i,h⟩) (fun h => ⟨j,h⟩)))
  obtain ⟨s,hs,hsi⟩ := con i
  obtain ⟨t,htt,htj⟩ := con j
  rcases a.splits i j hij hall s hs t htt with good | good
  · exact ⟨r.A i,r.A j,s,t, ⟨r.apart i j hij, hs, htt, fun z _ => good z,
      fun z _ => hout i j z, a.apart⟩, size i, size j, hsi, htj, toll⟩
  · refine ⟨r.A j,r.A i,t,s, ⟨r.apart j i hij.symm, htt, hs, fun z _ => good z,
      fun z _ => hout j i z, a.apart⟩, size j, size i, htj, hsi, ?_⟩
    change c*(n-(r.A j).card-(r.A i).card-4*ℓ)*n^2 ≤ 2200*E
    linarith only [toll]

end Regions
end Net
end NbK
