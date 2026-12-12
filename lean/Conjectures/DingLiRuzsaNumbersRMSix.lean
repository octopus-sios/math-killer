import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
/-!
Ordered Ruzsa numbers (Ding–Li–Li–Niu–Zhao, arXiv:2606.11069v1).
A threefold transfer, with the local construction of Ding–Sun–Zhao
(arXiv:2607.06167v1) and an elementary prime interval estimate.
-/
namespace DingLiRuzsa
open Finset

/-- Ordered representations, including pairs on the diagonal. -/
def pairs {m : ℕ} (A : Finset (ZMod m)) (t : ZMod m) :=
  (A ×ˢ A).filter fun z => z.1 + z.2 = t

@[simp] theorem mem_pairs {m : ℕ} {A : Finset (ZMod m)} {t x y : ZMod m} :
    (x,y) ∈ pairs A t ↔ (x ∈ A ∧ y ∈ A) ∧ x + y = t := by simp [pairs]

def Achievable (m r : ℕ) : Prop :=
  ∃ A : Finset (ZMod m), ∀ t, 1 ≤ (pairs A t).card ∧ (pairs A t).card ≤ r

section Transfer
variable {P m r : ℕ} [NeZero P] [NeZero m]

private def liftSet (m L : ℕ) [NeZero m] (A : Finset (ZMod P)) : Finset (ZMod m) :=
  univ.filter fun x => x.val < L ∧ (x.val : ZMod P) ∈ A

private theorem covers {A : Finset (ZMod P)} (ha : ∀ t, 1 ≤ (pairs A t).card)
    (lo : 2*P ≤ m) (t : ZMod m) :
    1 ≤ (pairs (liftSet m (P + m/2) A) t).card := by
  let L := P + m/2
  have hp := NeZero.pos P
  have ht := t.val_lt
  let s := if P ≤ t.val + 1 then t.val else t.val + m
  have hs : P ≤ s + 1 ∧ s + P < 2 * L := by dsimp [s, L]; split <;> omega
  have hst : (s : ZMod m) = t := by dsimp [s]; split <;> simp
  obtain ⟨⟨a,b⟩,hab⟩ := Finset.card_pos.mp (ha s)
  rw [mem_pairs] at hab
  let u := s + 1 - L
  let x := u + (a - (u : ZMod P)).val
  have hx : u ≤ x ∧ x < u + P := by
    have := (a - (u : ZMod P)).val_lt
    dsimp [x]; omega
  have hbounds : x ≤ s ∧ x < L ∧ s - x < L ∧ L ≤ m := by
    dsimp [u, L] at *; omega
  have hax : (x : ZMod P) = a := by simp [x]
  have hby : ((s - x : ℕ) : ZMod P) = b := by
    rw [Nat.cast_sub hbounds.1, hax, ← hab.2]; abel
  apply Finset.card_pos.mpr
  refine ⟨((x : ZMod m), ((s-x : ℕ) : ZMod m)), mem_pairs.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
  · simp only [liftSet, mem_filter, mem_univ, true_and, ZMod.val_natCast_of_lt (show x < m by omega), hax, hab.1.1,
      show x < P + m/2 from hbounds.2.1]
  · simp only [liftSet, mem_filter, mem_univ, true_and, ZMod.val_natCast_of_lt (show s-x < m by omega), hby, hab.1.2,
      show s-x < P + m/2 from hbounds.2.2.1]
  · rw [← Nat.cast_add, Nat.add_sub_of_le hbounds.1, hst]

private def ordinary (B : Finset (ZMod m)) (s : ℕ) :=
  (B ×ˢ B).filter fun z => z.1.val + z.2.val = s

private theorem count {A : Finset (ZMod P)} (ha : ∀ t, (pairs A t).card ≤ r)
    (L s u k : ℕ)
    (h : ∀ x y : ℕ, x < L → y < L → x + y = s → u ≤ x ∧ x < u + k*P) :
    (ordinary (liftSet m L A) s).card ≤ k*r := by
  have hp := NeZero.pos P
  let f (z : ZMod m × ZMod m) :=
    ((z.1.val-u)/P, ((z.1.val : ZMod P), (z.2.val : ZMod P)))
  refine le_trans (b := ((range k) ×ˢ pairs A s).card)
    (card_le_card_of_injOn f ?_ ?_) (by rw [card_product, card_range]; gcongr; exact ha s)
  · rintro ⟨x,y⟩ hz
    simp only [SetLike.mem_coe, ordinary, mem_filter, mem_product, liftSet, mem_univ,
      true_and] at hz
    have := h x.val y.val hz.1.1.1 hz.1.2.1 hz.2
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).2 (by dsimp; omega)),
      mem_pairs.mpr ⟨⟨hz.1.1.2, hz.1.2.2⟩, by rw [← Nat.cast_add, hz.2]⟩⟩
  · rintro ⟨x,y⟩ hz ⟨x',y'⟩ hw he
    simp only [SetLike.mem_coe, ordinary, mem_filter, mem_product, liftSet, mem_univ,
      true_and] at hz hw
    have hx := (h x.val y.val hz.1.1.1 hz.1.2.1 hz.2).1
    have hx' := (h x'.val y'.val hw.1.1.1 hw.1.2.1 hw.2).1
    simp only [f, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff] at he
    have heq : (x.val-u)%P = (x'.val-u)%P :=
      Nat.ModEq.sub hx hx' he.2.1 (Nat.ModEq.refl _)
    have h1 := Nat.div_add_mod (x.val-u) P
    rw [heq, he.1] at h1
    have h2 := Nat.div_add_mod (x'.val-u) P
    exact Prod.ext (ZMod.val_injective m (show x.val = x'.val by omega))
      (ZMod.val_injective m (show y.val = y'.val by omega))

/-- Truncating a periodic lift gives multiplicity at most three times the old cap
throughout an interval of moduli of ratio two. -/
theorem transfer (lo : 2*P ≤ m) (hi : m ≤ 4*P) (a : Achievable P r) :
    Achievable m (3*r) := by
  obtain ⟨A,hA⟩ := a
  let L := P + m/2
  let B := liftSet m L A
  refine ⟨B, fun t => ⟨covers (fun x => (hA x).1) lo t, ?_⟩⟩
  have ht := t.val_lt
  have sub : pairs B t ⊆ ordinary B t.val ∪ ordinary B (t.val+m) := by
    rintro ⟨x,y⟩ hz
    rw [mem_pairs] at hz
    have hc : x.val + y.val ≡ t.val [MOD m] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp [hz.2])
    have hv : x.val + y.val = t.val ∨ x.val + y.val = t.val + m := by
      have := x.val_lt
      have := y.val_lt
      by_cases h : x.val + y.val < m
      · exact Or.inl (hc.eq_of_lt_of_lt h ht)
      · right
        have hc' : x.val + y.val ≡ t.val+m [MOD m] :=
          hc.trans (by simp [Nat.ModEq])
        apply hc'.eq_of_abs_lt; rw [abs_lt]; omega
    simpa [ordinary, hz.1.1, hz.1.2] using hv
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have c := fun s u k => count (m := m) (fun x => (hA x).2) L s u k
  rcases le_or_gt t.val (P-1) with h|h
  · apply (Nat.add_le_add (c t.val 0 1 ?_) (c (t.val+m) (t.val+m+1-L) 2 ?_)).trans
    · omega
    all_goals dsimp [L]; intros; omega
  · by_cases h' : t.val < 2*P
    · apply (Nat.add_le_add (c t.val 0 2 ?_) (c (t.val+m) (t.val+m+1-L) 1 ?_)).trans
      · omega
      all_goals dsimp [L]; intros; omega
    · apply (Nat.add_le_add (c t.val 0 3 ?_) (c (t.val+m) 0 0 ?_)).trans
      · omega
      all_goals dsimp [L]; intros; omega

end Transfer

section Primes

/- An elementary short-prime interval, so we don't need a PNT oracle.
Use Chebyshev's classical factorial ratio at multiples of 30. -/

open Real Chebyshev
open ArithmeticFunction hiding log id

private theorem logFacBounds {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * log n - n + 1 ≤ log n.factorial ∧
    log n.factorial ≤ (n:ℝ) * log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), Nat.cast_succ]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast h
    have f (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : x * (log y - log x) ≤ y - x := by
      rw [← log_div hy.ne' hx.ne']
      apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le).trans
      rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]
    constructor <;> linarith [f n (n+1) hn' (by positivity), f (n+1) n (by positivity) hn']

private noncomputable def T (n : ℕ) :=
  log (30*n).factorial + log n.factorial - log (15*n).factorial -
    log (10*n).factorial - log (6*n).factorial

private noncomputable def C : ℝ := 30*log 30 - 15*log 15 - 10*log 10 - 6*log 6

private theorem cLower : 39*log 2 ≤ C := by
  have h := log_le_log (x := (2:ℝ)^39 * 15^15 * 10^10 * 6^6) (y := 30^30)
    (by norm_num) (by norm_num)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow, log_pow] at h
  norm_num at h
  unfold C
  linarith

private theorem tBounds {n : ℕ} (hn : 0 < n) :
    C*n - 1 - 3*log (30*n) ≤ T n ∧ T n ≤ C*n - 1 + 2*log (30*n) := by
  have f (k : ℕ) (h : 0 < k) (h' : k ≤ 30) :
      k*(n:ℝ) * (log k + log n) - k*n + 1 ≤ log (k*n).factorial ∧
      log (k*n).factorial ≤ k*(n:ℝ) * (log k + log n) - k*n + 1 + log (30*n) := by
    have H := logFacBounds (Nat.mul_pos h hn)
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at H
    exact ⟨H.1, H.2.trans (add_le_add_right
      (by rw [← log_mul (by positivity) (by positivity)]; apply log_le_log (by positivity)
          gcongr; exact_mod_cast h') _)⟩
  have a := f 30 (by decide) (by decide)
  have b := f 1 (by decide) (by decide)
  have c := f 15 (by decide) (by decide)
  have d := f 10 (by decide) (by decide)
  have e := f 6 (by decide) (by decide)
  norm_num at a b c d e
  unfold C T
  constructor <;> linarith

private theorem logFacSum (n N : ℕ) (hn : n ≤ N) :
    log n.factorial = ∑ d ∈ Ioc 0 N, Λ d * (↑(n / d) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : (n+1).divisors = (Ioc 0 N).filter (· ∣ n+1) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),
        (Nat.le_of_dvd (by omega) h.1).trans hn⟩, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ih (by omega),
      ← vonMangoldt_sum, hd, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    rw [Nat.succ_div]
    split <;> simp [mul_add, add_comm]

private noncomputable def cutoff (x : ℕ) : ℝ :=
  (x:ℝ) + ↑(x/30) - ↑(x/2) - ↑(x/3) - ↑(x/5)

private theorem stepBound (x : ℕ) (hx : 1 ≤ x) :
    0 ≤ cutoff x ∧ cutoff x ≤ 1 ∧ (x < 6 → cutoff x = 1) := by
  have div (k : ℕ) (h : k ∣ 30) :
      x/k = (30/k)*(x/30) + x%30/k := by
    have hk : 0 < k := Nat.pos_of_dvd_of_pos h (by decide)
    obtain ⟨a, ha⟩ := h
    conv_lhs => rw [← Nat.div_add_mod x 30, add_comm, ha, mul_assoc, Nat.add_mul_div_left _ _ hk]
    rw [ha, Nat.mul_div_cancel_left _ hk, add_comm]
  have z : ((x:ℝ) = 30 * (↑(x/30) : ℝ) + ↑(x%30)) := by exact_mod_cast (Nat.div_add_mod x 30).symm
  have e : cutoff x = cutoff (x%30) := by
    unfold cutoff
    rw [div 2 (by decide), div 3 (by decide), div 5 (by decide), z, Nat.div_eq_of_lt
      (Nat.mod_lt x (show 0 < 30 by decide))]
    norm_num
    ring
  have bound : ∀ y : ℕ, y < 30 → 0 ≤ cutoff y ∧ cutoff y ≤ 1 := by
    intro y hy
    interval_cases y <;> norm_num [cutoff]
  exact ⟨by rw [e]; exact (bound _ (Nat.mod_lt _ (by decide))).1,
    by rw [e]; exact (bound _ (Nat.mod_lt _ (by decide))).2,
    fun h => by interval_cases x <;> norm_num [cutoff]⟩

private theorem tSum (n : ℕ) :
    T n = ∑ d ∈ Ioc 0 (30*n), Λ d * cutoff (30*n/d) := by
  unfold T
  rw [logFacSum (30*n) (30*n) le_rfl, logFacSum n (30*n) (by omega),
    logFacSum (15*n) (30*n) (by omega), logFacSum (10*n) (30*n) (by omega),
    logFacSum (6*n) (30*n) (by omega), ← sum_add_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have h (k : ℕ) : 30*n/d/k = 30*n/k/d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d k]
  unfold cutoff
  rw [h 30, h 2, h 3, h 5, Nat.mul_div_cancel_left _ (by decide : 0 < 30),
    show 30*n/2 = 15*n by omega, show 30*n/3 = 10*n by omega, show 30*n/5 = 6*n by omega]
  ring

private theorem tCompare (n : ℕ) :
    T n ≤ ψ ↑(30*n : ℕ) ∧ θ ↑(30*n : ℕ) ≤ T n + θ ↑(5*n : ℕ) := by
  rw [tSum, psi, theta, theta, Nat.floor_natCast, Nat.floor_natCast, sum_filter, sum_filter]
  have h (d : ℕ) (hd : d ∈ Ioc 0 (30*n)) := stepBound (30*n/d)
    ((Nat.le_div_iff_mul_le (mem_Ioc.mp hd).1).mpr (by simpa using (mem_Ioc.mp hd).2))
  constructor
  · apply sum_le_sum
    intro d hd
    exact mul_le_of_le_one_right (by simp) (h d hd).2.1
  · rw [← sub_le_iff_le_add, ← sum_Ioc_consecutive _ (Nat.zero_le (5*n)) (show 5*n ≤ 30*n by omega)]
    rw [add_sub_cancel_left]
    refine le_trans (b := ∑ d ∈ Ioc (5*n) (30*n), Λ d * cutoff (30*n/d))
      (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro d hd
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
      rw [(h d (mem_Ioc.mpr ⟨by omega,h2⟩)).2.2 ((Nat.div_lt_iff_lt_mul
        (show 0 < d by omega)).mpr (by omega)), mul_one]
      split
      · next hp => rw [vonMangoldt_apply_prime hp]
      · simp
    · exact fun d hd => mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hd).1; omega, (mem_Ioc.mp hd).2⟩
    · exact fun d hd _ => mul_nonneg (by simp) (h d hd).1

private theorem logBound {a : ℝ} (ha : 1024 ≤ a) : log (420*a) ≤ √a / 2 := by
  have hp : 0 < a := by linarith
  have hs : 32 ≤ √a := (Real.le_sqrt (by norm_num) hp.le).mpr (by norm_num; linarith)
  have hl := log_le_sub_one_of_pos (show 0 < √a / 32 by positivity)
  rw [log_div (by positivity) (by norm_num), log_sqrt hp.le,
    show (32:ℝ) = 2^5 by norm_num, log_pow] at hl
  have hc := log_le_log (x := (420:ℝ)) (y := 2^9) (by norm_num) (by norm_num)
  rw [log_pow] at hc
  rw [log_mul (by norm_num) hp.ne']
  norm_num at hl hc
  linarith [Real.log_two_lt_d9]

private theorem primeLarge {a : ℕ} (ha : 1024 ≤ a) :
    ∃ p : ℕ, Nat.Prime p ∧ 300*a < p ∧ p ≤ 420*a := by
  have hav : 1024 ≤ (a:ℝ) := by exact_mod_cast ha
  have ht := (tBounds (n := 14*a) (by omega)).1
  have hu := (tBounds (n := 10*a) (by omega)).2
  have hψ := (tCompare (14*a)).1
  have hθ := (tCompare (10*a)).2
  have hsl := theta_le_log4_mul_x (x := 50*(a:ℝ)) (by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at hsl
  have herr := psi_sub_theta_le (x := 420*(a:ℝ)) (by linarith)
  norm_num [← mul_assoc] at ht hu hψ hθ hsl
  have log1 := logBound hav
  have log2 := (log_le_log (x := 300*(a:ℝ)) (by linarith)
    (show 300*(a:ℝ) ≤ 420*a by linarith)).trans log1
  have hb : √(420*(a:ℝ)) ≤ 21*√(a:ℝ) := by
    rw [sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by rw [sqrt_le_iff]; norm_num) (sqrt_nonneg _)
  have hs : √(a:ℝ) ≤ a := by rw [sqrt_le_iff]; constructor <;> nlinarith
  have he : 2 * √(420*(a:ℝ)) * log (420*(a:ℝ)) ≤ 21*(a:ℝ) := by
    calc
      _ ≤ 2*(21*√(a:ℝ)) * (√(a:ℝ)/2) := by gcongr; exact log_nonneg (by linarith)
      _ = _ := by nlinarith [sq_sqrt (show (0:ℝ) ≤ a by positivity)]
  have strict : θ ↑(300*a : ℕ) < θ ↑(420*a : ℕ) := by
    push_cast
    linarith only [ht, hu, hψ, hθ, hsl, herr, log1, log2, hs, he,
      mul_le_mul_of_nonneg_right cLower (show (0:ℝ) ≤ a by positivity),
      mul_lt_mul_of_pos_right Real.log_two_gt_d9 (show (0:ℝ) < a by linarith), hav]
  by_contra! h
  have eq : ((Ioc 0 (300*a)).filter Nat.Prime) = ((Ioc 0 (420*a)).filter Nat.Prime) := by
    ext d
    simp only [mem_filter, mem_Ioc]
    exact ⟨fun f => ⟨⟨f.1.1, by omega⟩,f.2⟩, fun f =>
      ⟨⟨f.1.1, le_of_not_gt fun hd => (h d f.2 hd).not_ge f.1.2⟩, f.2⟩⟩
  simp only [theta, Nat.floor_natCast, eq, lt_self_iff_false] at strict

private def Enough (N : ℕ) : Prop :=
  ∀ m : ℕ, N ≤ m → ∃ p : ℕ, Nat.Prime p ∧ 11 ≤ p ∧ 16*p^2 ≤ m ∧ m ≤ 32*p^2

private theorem eventuallyEnough : Enough (32*(300*1024)^2) := by
  intro m hm
  let a := (m/32).sqrt/300 + 1
  have ha : 1024 ≤ (m/32).sqrt/300 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 300), Nat.le_sqrt, Nat.le_div_iff_mul_le
      (by decide : 0 < 32)]
    omega
  obtain ⟨p,hp,h1,h2⟩ := primeLarge (a := a) (by unfold a; omega)
  refine ⟨p,hp,by unfold a at h1; omega, ?_, ?_⟩
  · have le : 297*a ≤ (m/32).sqrt := by unfold a; omega
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by decide : 0 < 32)] at le
    nlinarith
  · have gt : (m/32).sqrt < p := by unfold a at h1; omega
    rw [Nat.sqrt_lt, Nat.div_lt_iff_lt_mul (by decide : 0 < 32)] at gt
    nlinarith

private theorem extend (p : ℕ) {N : ℕ} (hp : Nat.Prime p) (h : 11 ≤ p)
    (link : N ≤ 32*p^2) (he : Enough N) : Enough (16*p^2) := by
  intro m hm
  rcases le_total N m with hN|hN
  · exact he m hN
  · exact ⟨p,hp,h,hm,hN.trans link⟩

set_option maxHeartbeats 1500000 in
private theorem enough : Enough 1936 := by
  refine extend 11 (N := 16*13^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 13 (N := 16*17^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 17 (N := 16*23^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 23 (N := 16*31^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 31 (N := 16*43^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 43 (N := 16*59^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 59 (N := 16*83^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 83 (N := 16*113^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 113 (N := 16*157^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 157 (N := 16*211^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 211 (N := 16*293^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 293 (N := 16*409^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 409 (N := 16*577^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 577 (N := 16*811^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 811 (N := 16*1129^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 1129 (N := 16*1583^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 1583 (N := 16*2237^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 2237 (N := 16*3163^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 3163 (N := 16*4463^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 4463 (N := 16*6311^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 6311 (N := 16*8923^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 8923 (N := 16*12619^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 12619 (N := 16*17839^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 17839 (N := 16*25219^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 25219 (N := 16*35617^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 35617 (N := 16*50363^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 50363 (N := 16*71209^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 71209 (N := 16*100703^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 100703 (N := 16*142403^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 142403 (N := 16*201359^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 201359 (N := 16*284759^2) (by norm_num) (by decide) (by decide) ?_
  refine extend 284759 (N := 16*402697^2) (by norm_num) (by decide) (by decide) ?_
  exact extend 402697 (by norm_num) (by decide) (by decide) eventuallyEnough

end Primes

/- Local input, following Ding–Sun–Zhao, Theorem 1.3. -/
section Local
variable {p : ℕ} [Fact p.Prime]

private def roots (d : ZMod p) := univ.filter (fun x : ZMod p => x^2 = d)

private theorem rootCard (d : ZMod p) : (roots d).card ≤ 2 := by
  by_cases h : ∃ a : ZMod p, a^2 = d
  · obtain ⟨a,rfl⟩ := h
    have H : roots (a^2) ⊆ {a, -a} := by
      intro b hb
      simpa [roots, sq_eq_sq_iff_eq_or_eq_neg] using hb
    exact (card_le_card H).trans ((card_insert_le _ _).trans (by simp))
  · have he : roots d = ∅ := by
      ext x
      simp [roots, show x^2 ≠ d from fun hx => h ⟨x,hx⟩]
    simp [he]

private theorem chooseParam (hp : 11 ≤ p) :
    ∃ s : ZMod p, quadraticChar (ZMod p) s = -1 ∧ s+1 ≠ 0 ∧ s+3 ≠ 0 ∧ 3*s+1 ≠ 0 := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one hc
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have h3 : (3:ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 p).mp (Nat.not_dvd_of_pos_of_lt (by decide)
      (by omega))
  let bad : Finset (ZMod p) := {0,-1,-3,-1/3}
  let f (x : ZMod p) := a*x^2
  have b : bad.card ≤ 4 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  have ex : ∃ x, f x ∉ bad := by
    by_contra! h
    have c := card_le_mul_card_image_of_maps_to (s := univ) (f := f) (fun x _ => h x) 2
      (fun y _ => (card_le_card (show univ.filter (fun x => f x = y) ⊆ roots (y/a) from by
        intro x hx
        simp only [mem_filter, mem_univ, true_and, f] at hx
        simp [roots, ← hx, ha0])).trans (rootCard _))
    rw [card_univ, ZMod.card] at c
    omega
  obtain ⟨x,hx⟩ := ex
  simp only [bad, mem_insert, mem_singleton, not_or] at hx
  have x0 : x ≠ 0 := fun h => hx.1 (by simp [f,h])
  refine ⟨f x, ?_, ?_, ?_, ?_⟩
  · unfold f; rw [map_mul, ha, quadraticChar_sq_one' x0, mul_one]
  · exact fun h => hx.2.1 (eq_neg_of_add_eq_zero_left h)
  · exact fun h => hx.2.2.1 (eq_neg_of_add_eq_zero_left h)
  · intro h
    exact hx.2.2.2 ((eq_div_iff h3).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left h))

private def slope (s : ZMod p) : Fin 3 → ZMod p := ![s+1,s*(s+1),2*s]

private theorem slopes {s : ZMod p} (hp : 11 ≤ p) (h : quadraticChar (ZMod p) s = -1)
    (h1 : s+1 ≠ 0) (h2 : s+3 ≠ 0) (h3 : 3*s+1 ≠ 0) :
    ∀ i j, slope s i + slope s j ≠ 0 := by
  have h0 : s ≠ 0 := by intro he; simp [he] at h
  have two : (2:ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide)
      (by omega))
  have a : slope s 0 + slope s 0 ≠ 0 := by
    change (s+1)+(s+1) ≠ 0
    rw [← two_mul]; exact mul_ne_zero two h1
  have b : slope s 1 + slope s 1 ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero two (mul_ne_zero h0 h1)
  have c : slope s 2 + slope s 2 ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero two (mul_ne_zero two h0)
  have d : slope s 0 + slope s 1 ≠ 0 := by
    rw [show slope s 0 + slope s 1 = (s+1)^2 by simp [slope]; ring]; exact pow_ne_zero _ h1
  have e : slope s 0 + slope s 2 ≠ 0 := by
    rw [show slope s 0 + slope s 2 = 3*s+1 by simp [slope]; ring]; exact h3
  have f : slope s 1 + slope s 2 ≠ 0 := by
    rw [show slope s 1 + slope s 2 = s*(s+3) by simp [slope]; ring]; exact mul_ne_zero h0 h2
  intro i j
  fin_cases i <;> fin_cases j <;> first | assumption | rwa [add_comm]

private def discr (a b c d : ZMod p) := (a+b)*d - a*b*c^2

private theorem toRoot {a b c d x y : ZMod p}
    (hc : x+y=c) (hd : a*x^2+b*y^2=d) :
    ((a+b)*x-b*c)^2 = discr a b c d := by rw [← hc, ← hd]; unfold discr; ring

private theorem fromRoot {a b c d : ZMod p} (h : a+b ≠ 0)
    (hd : IsSquare (discr a b c d)) :
    ∃ x y, x+y=c ∧ a*x^2+b*y^2=d := by
  obtain ⟨u,hu⟩ := hd
  let x := (u+b*c)/(a+b)
  refine ⟨x,c-x, by abel, ?_⟩
  have he : (a+b)*x-b*c = u := by unfold x; rw [mul_div_cancel₀ _ h]; ring
  have h' := toRoot (a := a) (b := b) (x := x) (y := c-x) (c := c) (by abel) rfl
  rw [he, sq, ← hu] at h'
  exact mul_left_cancel₀ h (sub_left_inj.mp h'.symm)

private theorem discr01 (s c d : ZMod p) :
    discr (slope s 0) (slope s 1) c d = (s+1)^2*(d-s*c^2) := by
  simp [slope, discr]; ring

private theorem discr22 (s c d : ZMod p) :
    discr (slope s 2) (slope s 2) c d = 2^2*(s*(d-s*c^2)) := by
  simp [slope, discr]; ring

private theorem parabolaCover {s : ZMod p} (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0) (c d : ZMod p) :
    ∃ i j, ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2)) ∧
      ∃ x y, x+y=c ∧ slope s i*x^2+slope s j*y^2=d := by
  by_cases h : IsSquare (d-s*c^2)
  · refine ⟨0,1,Or.inl ⟨rfl,rfl⟩,fromRoot (hk _ _) ?_⟩
    rw [discr01]
    exact (IsSquare.sq _).mul h
  · refine ⟨2,2,Or.inr ⟨rfl,rfl⟩,fromRoot (hk _ _) ?_⟩
    rw [discr22]
    apply (IsSquare.sq _).mul
    by_contra hh
    have ht := quadraticChar_neg_one_iff_not_isSquare.mpr hh
    rw [map_mul, hs, quadraticChar_neg_one_iff_not_isSquare.mpr h] at ht
    norm_num at ht

private def nr (s c d : ZMod p) (i j : Fin 3) :=
  (roots (discr (slope s i) (slope s j) c d)).card

private theorem special {s : ZMod p} (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0) (c d : ZMod p) :
    nr s c d 0 1 = 0 ∨ nr s c d 2 2 = 0 ∨ (nr s c d 0 1 ≤ 1 ∧ nr s c d 2 2 ≤ 1) := by
  by_cases h : d-s*c^2 = 0
  · have hz : (roots (0:ZMod p)).card ≤ 1 := by
      apply card_le_one.mpr
      simp [roots]
    right; right
    simpa [nr, discr01, discr22, h] using hz
  have h1 : s+1 ≠ 0 := fun he => hk 0 0 (by simp [slope, he])
  have ht : (2:ZMod p) ≠ 0 := fun he => hk 2 2 (by simp [slope, he])
  have zero {a : ZMod p} (ha : quadraticChar (ZMod p) a = -1) : (roots a).card = 0 := by
    apply card_eq_zero.mpr
    ext x
    simp [roots]
    intro he
    exact quadraticChar_neg_one_iff_not_isSquare.mp ha (he ▸ IsSquare.sq x)
  rcases quadraticChar_dichotomy h with h'|h'
  · right; left
    unfold nr; rw [discr22]; apply zero
    rw [map_mul, map_mul, quadraticChar_sq_one' ht, hs, h']; norm_num
  · left
    unfold nr; rw [discr01]; apply zero
    rw [map_mul, quadraticChar_sq_one' h1, h']; norm_num

/- Middle digits from (3.1) of Ding–Sun–Zhao, translated by 3. -/
private def E : Fin 3 → Finset ℕ := ![{0,1,2},{6,9,12},{3,4,6,7}]

private theorem digitBound (i : Fin 3) {e : ℕ} (he : e ∈ E i) : e ≤ 12 := by
  fin_cases i <;> simp [E] at he <;> omega

private theorem digitsCover (i j : Fin 3) (ij : (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2))
    (t : ℕ) (hl : 6 ≤ t) (hu : t ≤ 14) : ∃ a ∈ E i, ∃ b ∈ E j, a+b=t := by
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases t <;> decide

private def choices (e h : ℕ) (i j : Fin 3) (q : ℕ) :=
  (E i ×ˢ E j).filter fun z => z.1 + z.2 + q + 8 = e + 8*h

private def wt (e h : ℕ) (i j : Fin 3) :=
  max (choices e h i j 0).card (choices e h i j 1).card

private def fee (e h : ℕ) :=
  2*wt e h 0 0 + 2*wt e h 1 1 + 4*wt e h 0 2 + 4*wt e h 1 2 +
    max (4*wt e h 0 1) (2*wt e h 2 2)

set_option maxHeartbeats 800000 in
private theorem table (e : ℕ) (hl : 7 ≤ e) (hu : e ≤ 14) :
    fee e 0 + fee e 1 + fee e 2 + fee e 3 ≤ 32 := by
  interval_cases e <;> decide +kernel

private theorem wtSymm (e h : ℕ) (i j : Fin 3) : wt e h i j = wt e h j i := by
  have swap (a b : Fin 3) (q : ℕ) : (choices e h a b q).card ≤ (choices e h b a q).card := by
    refine card_le_card_of_injOn Prod.swap ?_ (Prod.swap_injective.injOn)
    rintro ⟨x,y⟩ hx
    simpa [choices, add_comm y x, and_comm] using hx
  exact le_antisymm (max_le_max (swap i j 0) (swap i j 1)) (max_le_max (swap j i 0) (swap j i 1))

private theorem totalFee {s : ZMod p} (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0) (c d : ZMod p) (e h : ℕ) :
    ∑ i, ∑ j, wt e h i j * nr s c d i j ≤ fee e h := by
  have sm (i j : Fin 3) : nr s c d i j = nr s c d j i := by
    unfold nr discr
    rw [add_comm (slope s i) (slope s j), mul_comm (slope s i) (slope s j)]
  have ub (i j : Fin 3) : wt e h i j * nr s c d i j ≤ wt e h i j * 2 :=
    Nat.mul_le_mul_left _ (rootCard _)
  have h01 : 2*(wt e h 0 1 * nr s c d 0 1) + wt e h 2 2 * nr s c d 2 2 ≤
      max (4*wt e h 0 1) (2*wt e h 2 2) := by
    have := ub 0 1
    have := ub 2 2
    rcases special hs hk c d with hz|hz|⟨ha,hb⟩
    · rw [hz, mul_zero]; omega
    · rw [hz, mul_zero]; omega
    · have a := Nat.mul_le_mul_left (wt e h 0 1) ha
      have b := Nat.mul_le_mul_left (wt e h 2 2) hb
      omega
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, fee]
  change wt e h 0 0 * nr s c d 0 0 + (wt e h 0 1 * nr s c d 0 1 +
    wt e h 0 2 * nr s c d 0 2) + (wt e h 1 0 * nr s c d 1 0 +
    (wt e h 1 1 * nr s c d 1 1 + wt e h 1 2 * nr s c d 1 2) +
    (wt e h 2 0 * nr s c d 2 0 + (wt e h 2 1 * nr s c d 2 1 +
    wt e h 2 2 * nr s c d 2 2))) ≤ _
  rw [wtSymm e h 1 0, wtSymm e h 2 0, wtSymm e h 2 1, sm 1 0, sm 2 0, sm 2 1]
  linarith only [ub 0 0, ub 1 1, ub 0 2, ub 1 2, h01]

private abbrev M (p : ℕ) := p * (8*p)

private def enc (x : ZMod p) (e : ℕ) (u : ZMod p) : ZMod (M p) :=
  ↑(x.val + p * (e + 8*u.val))

private theorem decode (t : ZMod (M p)) :
    ∃ c : ZMod p, ∃ e : ℕ, ∃ d : ZMod p, 7 ≤ e ∧ e ≤ 14 ∧ t = enc c e d := by
  let z := t - ↑(p*7 : ℕ)
  let a := z.val / p
  have hp := NeZero.pos p
  have h : a < 8*p := (Nat.div_lt_iff_lt_mul hp).2 (by rw [mul_comm]; exact z.val_lt)
  have he : z.val % p + p * (a%8 + 7 + 8*(a/8)) = z.val + p*7 := by
    have eq : a%8 + 7 + 8*(a/8) = a + 7 := by omega
    rw [eq, mul_add]
    have := Nat.div_add_mod z.val p
    dsimp [a]; omega
  refine ⟨z.val,a%8+7,↑(a/8 : ℕ),by omega,by omega,?_⟩
  unfold enc
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : a/8 < p), he,
    Nat.cast_add, ZMod.natCast_zmod_val]
  simp [z]

private theorem lowDigits {x y c : ZMod p} (h : x+y=c) :
    ∃ q : ℕ, q ≤ 1 ∧ x.val+y.val = c.val + p*q := by
  have he : x.val+y.val ≡ c.val [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp [h])
  have := x.val_lt
  have := y.val_lt
  by_cases hl : x.val+y.val < p
  · exact ⟨0,by decide,by simpa using he.eq_of_lt_of_lt hl c.val_lt⟩
  · have he' : x.val+y.val ≡ c.val + p [MOD p] := he.trans (by simp [Nat.ModEq])
    refine ⟨1,by decide,?_⟩
    rw [mul_one]
    have := c.val_lt
    apply he'.eq_of_abs_lt; rw [abs_lt]; omega

private theorem joinDigits {x y u v c d : ZMod p} {a b e : ℕ}
    (hd : u+v=d) {q : ℕ}
    (hq : x.val + y.val = c.val + p*q) (he : a+b+q=e) :
    enc x a u + enc y b v = enc c e d := by
  unfold enc
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  have h : u.val + v.val ≡ d.val [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp [hd])
  have eq : x.val + p * (a + 8*u.val) + (y.val + p * (b + 8*v.val)) =
      c.val + p * (e + 8*(u.val+v.val)) := by
    rw [← he]; linear_combination hq
  rw [eq]
  exact ((h.mul_left' 8).add_left e |>.mul_left' p).add_left c.val

private theorem splitDigits {x y u v c d : ZMod p} {a b e : ℕ}
    (ha : a ≤ 12) (hb : b ≤ 12) (hl : 7 ≤ e) (hu : e ≤ 14)
    (ht : enc x a u + enc y b v = enc c e d) :
    x+y=c ∧ ∃ h ∈ range 4, u+v+h = d+1 ∧
      ∃ q : ℕ, q ≤ 1 ∧ x.val + y.val = c.val + p*q ∧ a+b+q+8 = e+8*h := by
  unfold enc at ht
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff] at ht
  have hc : x+y=c := by
    have H := Nat.ModEq.of_mul_left (n := p) (8*p) (show
      x.val + p * (a + 8*u.val) + (y.val + p * (b + 8*v.val)) ≡
      c.val + p * (e + 8*d.val) [MOD 8*p*p] by rw [mul_comm (8*p)]; exact ht)
    have H' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr H
    simpa [Nat.cast_add, Nat.cast_mul] using H'
  obtain ⟨q,hq,eq⟩ := lowDigits hc
  rw [show x.val + p * (a + 8*u.val) + (y.val + p * (b + 8*v.val)) =
      c.val + p * (a+b+q + 8*(u.val+v.val)) by linear_combination eq] at ht
  have H := Nat.ModEq.mul_left_cancel' (NeZero.ne p) (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) ht)
  have H' := Nat.ModEq.of_mul_left (n := 8) p (show
    a+b+q + 8*(u.val+v.val) ≡ e + 8*d.val [MOD p*8] by rw [mul_comm p]; exact H)
  have hc8 : (a+b+q)%8 = e%8 := by simpa [Nat.ModEq] using H'
  let h := (a+b+q+8-e)/8
  have hh : a+b+q+8 = e+8*h ∧ h < 4 := by dsimp [h]; omega
  refine ⟨hc,h,mem_range.mpr hh.2,?_,q,hq,eq,hh.1⟩
  have hh' := H.add_right 8
  rw [show a+b+q+8*(u.val+v.val)+8 = e+8*(u.val+v.val+h) by omega,
    show e + 8*d.val + 8 = e + 8*(d.val+1) by omega] at hh'
  have hg := Nat.ModEq.mul_left_cancel' (by decide : 8 ≠ 0)
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hh')
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hg

private def atom (s : ZMod p) (i : Fin 3) (x : ZMod p) (a : ℕ) :=
  enc x a (slope s i * x^2)

private def basis (s : ZMod p) : Finset (ZMod (M p)) :=
  univ.biUnion fun i => univ.biUnion fun x => (E i).image (atom s i x)

private theorem atomMem (s : ZMod p) (i : Fin 3) (x : ZMod p) {a : ℕ} (ha : a ∈ E i) :
    atom s i x a ∈ basis s :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ ha⟩⟩

private theorem basisCovers {s : ZMod p} (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0) (c d : ZMod p) {e : ℕ}
    (hl : 7 ≤ e) (hu : e ≤ 14) : 1 ≤ (pairs (basis s) (enc c e d)).card := by
  obtain ⟨i,j,hij,x,y,hc,hd⟩ := parabolaCover hs hk c d
  obtain ⟨q,hq,hval⟩ := lowDigits hc
  obtain ⟨a,ha,b,hb,he⟩ := digitsCover i j hij (e-q) (by omega) (by omega)
  exact Finset.card_pos.mpr ⟨(atom s i x a,atom s j y b),
    mem_pairs.mpr ⟨⟨atomMem _ _ _ ha,atomMem _ _ _ hb⟩, joinDigits hd hval (by omega)⟩⟩

/- Given the root and the slopes, the two low digits, hence the carry,
are fixed before choosing the middle digits. -/
private def bucket (s c : ZMod p) (e h : ℕ) (i j : Fin 3) (r : ZMod p) :=
  let x := (r+slope s j*c)/(slope s i+slope s j)
  let y := c-x
  let q := if x.val+y.val < p then 0 else 1
  (choices e h i j q).image (fun z => (atom s i x z.1,atom s j y z.2))

private theorem bucketBound (s c : ZMod p) (e h : ℕ) (i j : Fin 3) (r : ZMod p) :
    (bucket s c e h i j r).card ≤ wt e h i j := by
  unfold bucket
  exact card_image_le.trans (by split; exact le_max_left _ _; exact le_max_right _ _)

private def layer (s c d : ZMod p) (e h : ℕ) :=
  univ.biUnion fun i => univ.biUnion fun j =>
    (roots (discr (slope s i) (slope s j) c (d+1-h))).biUnion (bucket s c e h i j)

private theorem layerBound {s : ZMod p} (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0) (c d : ZMod p) (e h : ℕ) :
    (layer s c d e h).card ≤ fee e h := by
  unfold layer
  apply le_trans _ (totalFee hs hk c (d+1-h) e h)
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun r _ => bucketBound s c e h i j r)).trans ?_
  rw [sum_const, smul_eq_mul, mul_comm]
  exact le_rfl

private theorem grouped {s : ZMod p} (hk : ∀ i j, slope s i + slope s j ≠ 0)
    (c d : ZMod p) {e : ℕ} (hl : 7 ≤ e) (hu : e ≤ 14) :
    pairs (basis s) (enc c e d) ⊆ (range 4).biUnion (layer s c d e) := by
  rintro ⟨u,v⟩ huv
  simp only [mem_pairs, basis, mem_biUnion, mem_image, mem_univ, true_and] at huv
  obtain ⟨⟨⟨i,x,a,ha,rfl⟩,⟨j,y,b,hb,rfl⟩⟩,ht⟩ := huv
  unfold atom at ht
  obtain ⟨hc,h,hh,hd,q,hq,hval,he⟩ :=
    splitDigits (digitBound i ha) (digitBound j hb) hl hu ht
  let r := (slope s i+slope s j)*x - slope s j*c
  have hr : r ∈ roots (discr (slope s i) (slope s j) c (d+1-h)) :=
    mem_filter.mpr ⟨mem_univ _,toRoot hc (eq_sub_of_add_eq hd)⟩
  apply mem_biUnion.mpr
  refine ⟨h,hh, mem_biUnion.mpr ⟨i,mem_univ _, mem_biUnion.mpr ⟨j,mem_univ _,
    mem_biUnion.mpr ⟨r,hr,?_⟩⟩⟩⟩
  have hx : (r+slope s j*c)/(slope s i+slope s j) = x := by
    unfold r
    rw [sub_add_cancel, mul_div_cancel_left₀ _ (hk _ _)]
  have hy : c-x = y := by rw [← hc]; abel
  have hhq : (if x.val+y.val < p then 0 else 1) = q := by
    have := c.val_lt
    rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl <;>
      simp only [mul_zero, mul_one] at hval <;> split <;> omega
  simp only [bucket,hx,hy,hhq]
  exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,he⟩,rfl⟩

/-- The special-modulus construction of Ding–Sun–Zhao, in the needed prime range. -/
theorem localBound (hp : 11 ≤ p) : Achievable (8*p^2) 32 := by
  rw [show 8*p^2 = M p by unfold M; ring]
  obtain ⟨s,hs,h1,h2,h3⟩ := chooseParam hp
  have hk := slopes hp hs h1 h2 h3
  refine ⟨basis s, fun t => ?_⟩
  obtain ⟨c,e,d,hl,hu,rfl⟩ := decode t
  refine ⟨basisCovers hs hk c d hl hu, ?_⟩
  apply (card_le_card (grouped hk c d hl hu)).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun h _ => layerBound hs hk c d e h)).trans
  simpa [sum_range_succ] using table e hl hu

end Local

private theorem elementary {m : ℕ} (A : Finset (ZMod m)) (ha : A.card ≤ 96)
    (hc : ∀ t, ∃ x ∈ A, ∃ y ∈ A, x+y=t) : Achievable m 96 := by
  refine ⟨A, fun t => ⟨?_,?_⟩⟩
  · obtain ⟨x,hx,y,hy,he⟩ := hc t
    exact Finset.card_pos.mpr ⟨(x,y),mem_pairs.mpr ⟨⟨hx,hy⟩,he⟩⟩
  · refine (card_le_card_of_injOn (s := pairs A t) (t := A) Prod.fst ?_ ?_).trans ha
    · rintro ⟨x,y⟩ hz
      exact (mem_pairs.mp hz).1.1
    · rintro ⟨x,y⟩ hz ⟨x',y'⟩ hw he
      change x = x' at he
      subst x'
      have h := (mem_pairs.mp hz).2.trans (mem_pairs.mp hw).2.symm
      exact Prod.ext rfl (add_left_cancel h)

private theorem small {m : ℕ} [NeZero m] (k : ℕ) (hm : m ≤ k*k)
    (hk : k+k ≤ 96) : Achievable m 96 := by
  have hk0 : 0 < k := by
    have := NeZero.pos m
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hm
    omega
  let A := ((range k).image (fun i : ℕ => (i : ZMod m))) ∪
    ((range k).image (fun i => ((k*i : ℕ) : ZMod m)))
  apply elementary A
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_range]
    exact hk
  intro t
  have := t.val_lt
  refine ⟨(↑(t.val%k : ℕ) : ZMod m),?_,(↑(k*(t.val/k) : ℕ) : ZMod m),?_,?_⟩
  · exact mem_union_left _ (mem_image.mpr ⟨t.val%k,mem_range.mpr (Nat.mod_lt _ hk0),rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨t.val/k,mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hk0).mpr (by omega)),rfl⟩)
  · rw [← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- Every positive modulus has an additive basis with at most 96 ordered
representations of every residue. -/
theorem uniform96 (m : ℕ) [NeZero m] : Achievable m 96 := by
  rcases le_total m 1936 with h|h
  · exact small 44 h (by decide)
  obtain ⟨p,hp,h11,hl,hu⟩ := enough m h
  let : Fact p.Prime := ⟨hp⟩
  exact transfer (by omega : 2*(8*p^2) ≤ m) (by omega) (localBound h11)

end DingLiRuzsa
