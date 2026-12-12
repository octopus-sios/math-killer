import Conjectures.Alspach.Prepare

/-! Splitting at a small multiple of d/L. Above this, the reserve
suffices; below it, the rectangle tests suffice. -/

open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop} {W : Finset V}
    {i : I} {x y : V} {E : Finset (I ⊕ V)}

local instance (priority := 2000) : DecidableEq (I ⊕ V) := Classical.typeDecidableEq _

structure Regime (d N L i f t a b : ℕ) : Prop where
  far : Far d L
  ht : 0 < t
  ha : 0 < a
  hb : b = L*a
  hf : 4*(2+2*i) ≤ f
  small : f ≤ 200 * L^8
  grow : N ≤ L^i
  order : 2*d + 4*t ≤ N
  dense : d ≤ 200000*t*b
  cut : 100000*t*b ≤ d
  frac : 10^30*f = t
  seed : t ≤ b
  seed_count : (b:ℝ) ≤ errAt d L 8

variable {d N L i f t a b : ℕ} {D : Finset (Finset (I ⊕ V))}

lemma Regime.mass (q : Regime d N L i f t a b) :
    (d:ℝ) ≤ 200000 * t * b ∧ errAt d L 1 ≤ 200000 * t * a ∧
    (t:ℝ)*a ≤ errAt d L 1 := by
  have high : (d:ℝ) ≤ 200000 * t * b := by exact_mod_cast q.dense
  have low : 100000 * (t:ℝ)*b ≤ d := by exact_mod_cast q.cut
  have hb : (b:ℝ) = L*(a:ℝ) := by exact_mod_cast q.hb
  have pl := q.far.pos
  refine ⟨high,?_,?_⟩
  · rw [errAt,pow_one,div_le_iff₀ pl]
    rw [hb] at high
    linarith
  · rw [errAt,pow_one,le_div_iff₀ pl]
    rw [hb] at low
    linarith [q.far.dp]

lemma Regime.near (q : Regime d N L i f t a b)
    (tiny : (N:ℝ)-2*d ≤ errAt d L 1 / 10^16) :
    Scale d N t a b f L i := by
  have upper : (N:ℝ) ≤ 2*d + (t:ℝ)*a := by linarith [q.mass.2.1,q.far.ep 1]
  have hl : 0 < L := by exact_mod_cast q.far.pos
  exact ⟨q.ht,q.ha,hl,q.hb,q.hf,q.grow,by exact_mod_cast upper,q.order,q.dense⟩

lemma Regime.cost (q : Regime d N L i f t a b) {k : ℕ}
    (few : (k:ℝ) ≤ errAt d L 10) :
    ((64*a*f+2*f*k:ℕ):ℝ) ≤ errAt d L 1 / 10^20 := by
  have hf : (f:ℝ) ≤ 200 * (L:ℝ)^8 := by exact_mod_cast q.small
  have shift : errAt d L 10 * (L:ℝ)^8 = errAt d L 2 := q.far.shift 8 2
  have kf := mul_le_mul few hf (Nat.cast_nonneg _) (q.far.ep _).le
  have ht : 10^30 * (f:ℝ) = t := by exact_mod_cast q.frac
  have ta := q.mass.2.2
  rw [← ht] at ta
  push_cast
  linarith [q.far.ep 1,q.far.sep (by decide : 1 < 2)]

lemma Regime.reserve (q : Regime d N L i f t a b) (hi : N ≤ 4*d)
    (big : errAt d L 1 / 10^16 < (N:ℝ)-2*d) :
    4*errAt d L 10 ≤ ((N:ℝ)-2*d)^2/N - (errAt d L 43+32+N*(1/(L:ℝ)^44)) := by
  have pos := q.far.dp
  have np : 0 < (N:ℝ) := by linarith [q.far.ep 1]
  have pd : 0 < (d:ℝ) := by linarith
  have lp := q.far.pos
  have nd : (N:ℝ) ≤ 4*d := by exact_mod_cast hi
  have R : errAt d L 2/(4*10^32) ≤ ((N:ℝ)-2*d)^2/N := by
    calc
      _ = (errAt d L 1/10^16)^2/(4*d) := by unfold errAt; field_simp <;> ring
      _ ≤ _ := by have := q.far.ep 1; gcongr
  have eq : d * (1/(L:ℝ)^44) = errAt d L 44 := by simp [errAt,div_eq_mul_inv]
  linarith [q.far.sep (by decide : 2 < 10),q.far.sep (by decide : 2 < 43),
    q.far.sep (by decide : 2 < 44),q.far.big (by decide : 2 < 300),
    mul_le_mul_of_nonneg_right nd (by positivity : 0 ≤ 1/(L:ℝ)^44)]

lemma Regime.rich (q : Regime d N L i f t a b)
    (di : Fintype.card I = d) (nv : Fintype.card V = N) (h : Factors e)
    (hw : #W = 2*d) (sub : D ⊆ triples e W) (cov : Covers e W b d L D)
    {B : Finset V} {p : V → I} (cnt : ∀ X Y, #(rect D X Y) ≤ #(hits B p X Y))
    {k : ℕ} (few : (k:ℝ) ≤ errAt d L 10)
    (tiny : (N:ℝ)-2*d ≤ errAt d L 1 / 10^16) :
    Rich e B p t a b (64*a*f + 2*f*k) := by
  intro U cu P Q cp cq X Y xy
  have ys : (#Y:ℝ) ≤ d := by exact_mod_cast (card_le_univ Y).trans_eq di
  have cw : (#(univ \ W):ℝ) = N-2*d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,nv,hw,Nat.cast_sub (by have := q.order; omega)]
    push_cast
    rfl
  have yn : (#X:ℝ)*#Y ≤ #(rect (triples e W) X Y) + 2 * (#(univ \ W):ℝ) * #Y :=
    by exact_mod_cast rect_count (W := W) h X Y
  have low : (t:ℝ)*a*(t*b) ≤ 256*((#X:ℝ)*#Y) := by exact_mod_cast xy
  have mass := mul_le_mul q.mass.2.1 q.mass.1 (Nat.cast_nonneg _) (by positivity)
  have pay := mul_le_mul (cw.le.trans tiny) ys (Nat.cast_nonneg _) (by have := q.far.ep 1; positivity)
  have start : errAt d L 1 * d / 10^14 ≤ #(rect (triples e W) X Y) := by
    linarith [mul_nonneg (q.far.ep 1).le (Nat.cast_nonneg d)]
  have check := cov (U,P,Q) (by simp [seeds,smallSets,cp,cq,cu,q.seed])
  change (1/(100*(d:ℝ)))*#(rect (triples e W) X Y) ≤
    (#(D ∩ rect (triples e W) X Y):ℝ)+10*errAt d L 2 at check
  rw [read_rect D sub X Y] at check
  have dp : 0 < (d:ℝ) := by linarith [q.far.dp]
  have count : errAt d L 1 / 10^16 ≤ (1/(100*(d:ℝ)))*#(rect (triples e W) X Y) := by
    rw [one_div,le_inv_mul_iff₀ (by positivity)]
    linarith
  have c : ((64*a*f + 2*f*k : ℕ):ℝ) < #(rect D X Y) := by
    linarith [q.cost few,q.far.sep (by decide : 1 < 2),q.far.ep 1]
  exact lt_of_lt_of_le (by exact_mod_cast c) (cnt X Y)

end Alspach
