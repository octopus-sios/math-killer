import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.ZMod.Units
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
An asymmetric lift with correlated digit counts gives the stronger
uniform bound of 88.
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

/- Weight each root by an arbitrary symmetric nonnegative integer cost.
This also allows the number of lifting blocks to vary by pair type. -/
private theorem totalFee {s : ZMod p} (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0) (c d : ZMod p)
    (w : Fin 3 → Fin 3 → ℕ) (sw : ∀ i j, w i j = w j i) :
    ∑ i, ∑ j, w i j * nr s c d i j ≤
      2*w 0 0 + 2*w 1 1 + 4*w 0 2 + 4*w 1 2 + max (4*w 0 1) (2*w 2 2) := by
  have sm (i j : Fin 3) : nr s c d i j = nr s c d j i := by
    unfold nr discr
    rw [add_comm (slope s i) (slope s j), mul_comm (slope s i) (slope s j)]
  have ub (i j : Fin 3) : w i j * nr s c d i j ≤ w i j * 2 :=
    Nat.mul_le_mul_left _ (rootCard _)
  have h01 : 2*(w 0 1 * nr s c d 0 1) + w 2 2 * nr s c d 2 2 ≤
      max (4*w 0 1) (2*w 2 2) := by
    have := ub 0 1
    have := ub 2 2
    rcases special hs hk c d with hz|hz|⟨ha,hb⟩
    · rw [hz, mul_zero]; omega
    · rw [hz, mul_zero]; omega
    · have a := Nat.mul_le_mul_left (w 0 1) ha
      have b := Nat.mul_le_mul_left (w 2 2) hb
      omega
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change w 0 0 * nr s c d 0 0 + (w 0 1 * nr s c d 0 1 +
    w 0 2 * nr s c d 0 2) + (w 1 0 * nr s c d 1 0 +
    (w 1 1 * nr s c d 1 1 + w 1 2 * nr s c d 1 2) +
    (w 2 0 * nr s c d 2 0 + (w 2 1 * nr s c d 2 1 +
    w 2 2 * nr s c d 2 2))) ≤ _
  rw [sw 1 0, sw 2 0, sw 2 1, sm 1 0, sm 2 0, sm 2 1]
  linarith only [ub 0 0, ub 1 1, ub 0 2, ub 1 2, h01]

private abbrev M (p : ℕ) := p * (8*p)

private def enc (x : ZMod p) (e : ℕ) (u : ZMod p) : ZMod (M p) :=
  ↑(x.val + p * (e + 8*u.val))

private theorem decode (f : ℕ) (t : ZMod (M p)) :
    ∃ c : ZMod p, ∃ e : ℕ, ∃ d : ZMod p, f ≤ e ∧ e ≤ f+7 ∧ t = enc c e d := by
  let z := t - ↑(p*f : ℕ)
  let a := z.val / p
  have hp := NeZero.pos p
  have h : a < 8*p := (Nat.div_lt_iff_lt_mul hp).2 (by rw [mul_comm]; exact z.val_lt)
  have he : z.val % p + p * (a%8 + f + 8*(a/8)) = z.val + p*f := by
    have eq : a%8 + f + 8*(a/8) = a + f := by omega
    rw [eq, mul_add]
    have := Nat.div_add_mod z.val p
    dsimp [a]; omega
  refine ⟨z.val,a%8+f,↑(a/8 : ℕ),by omega,by omega,?_⟩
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

/- The digit equation uses an offset of 1 in the original construction
and 0 in the asymmetric one. In either case 0 ≤ h ≤ 3. -/
private theorem splitDigits {x y u v c d : ZMod p} {a b e : ℕ}
    (off : ℕ) (ht : enc x a u + enc y b v = enc c e d)
    (lo : e ≤ 8*off+7) (hi : a+b+1+8*off < e+32) :
    x+y=c ∧ ∃ h ∈ range 4, u+v+h = d+off ∧
      ∃ q : ℕ, q ≤ 1 ∧ x.val + y.val = c.val + p*q ∧ a+b+q+8*off = e+8*h := by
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
  let h := (a+b+q+8*off-e)/8
  have hh : a+b+q+8*off = e+8*h ∧ h < 4 := by dsimp [h]; omega
  refine ⟨hc,h,mem_range.mpr hh.2,?_,q,hq,eq,hh.1⟩
  have hh' := H.add_right (8*off)
  rw [show a+b+q+8*(u.val+v.val)+8*off = e+8*(u.val+v.val+h) by omega,
    show e + 8*d.val + 8*off = e + 8*(d.val+off) by omega] at hh'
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
  apply le_trans _ (totalFee hs hk c (d+1-h) (wt e h) (wtSymm e h))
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
    splitDigits 1 ht (by omega) (by have := digitBound i ha; have := digitBound j hb; omega)
  rw [Nat.cast_one] at hd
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
  obtain ⟨c,e,d,hl,hu,rfl⟩ := decode 7 t
  refine ⟨basisCovers hs hk c d hl hu, ?_⟩
  apply (card_le_card (grouped hk c d hl hu)).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun h _ => layerBound hs hk c d e h)).trans
  simpa [sum_range_succ] using table e hl hu

end Local

private theorem elementary {m r : ℕ} (A : Finset (ZMod m)) (ha : A.card ≤ r)
    (hc : ∀ t, ∃ x ∈ A, ∃ y ∈ A, x+y=t) : Achievable m r := by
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

private theorem small {m r : ℕ} [NeZero m] (k : ℕ) (hm : m ≤ k*k)
    (hk : k+k ≤ r) : Achievable m r := by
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

/-! ## Asymmetric lifts

Use the Ding–Sun–Zhao parabola slopes but vary the middle digits and the
three lifting intervals. Count ordered representations before reducing
modulo m. The profile and digit computations are independent until the
last step, where we use the correlated costs at three ordinary sums.
-/
namespace Asymmetric


/- In the order 00, 11, 02, 12, 01, 22, assign a number of
P-blocks to each pair of types. -/
private structure Rate where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  f : ℕ
  g : ℕ

private def Rate.get (k : Rate) : Fin 3 → Fin 3 → ℕ :=
  ![![k.a,k.f,k.c],![k.f,k.b,k.d],![k.c,k.d,k.g]]

private def bot (m : ℕ) : Fin 3 → ℕ := ![0,m/2,(m+1)/4]

private def top (P m : ℕ) : Fin 3 → ℕ :=
  ![P+m,m/2+P,(m+1)/4+P+m/2]

private def fits (P m t : ℕ) (i j : Fin 3) (k : ℕ) :=
  top P m i ≤ bot m i + k*P ∨ top P m j ≤ bot m j + k*P ∨
  t+1 ≤ bot m i + bot m j + k*P ∨ top P m i + top P m j ≤ t+1 + k*P

private def Fits (P m t : ℕ) (r : Rate) :=
  fits P m t 0 0 r.a ∧ fits P m t 1 1 r.b ∧ fits P m t 0 2 r.c ∧
  fits P m t 1 2 r.d ∧ fits P m t 0 1 r.f ∧ fits P m t 2 2 r.g

private theorem fitsAll {P m t : ℕ} {r : Rate} (h : Fits P m t r) (i j : Fin 3) :
    fits P m t i j (r.get i j) := by
  have flip {a b : Fin 3} {k : ℕ} (h : fits P m t a b k) : fits P m t b a k := by
    unfold fits at *
    rw [add_comm (bot m b) (bot m a), add_comm (top P m b) (top P m a)]
    exact h.elim (fun x => Or.inr (Or.inl x)) (fun t => t.elim Or.inl (Or.inr ∘ Or.inr))
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  fin_cases i <;> fin_cases j <;> first | assumption | apply flip; assumption

/- The three ordinary sums are ordered by distance from P+m-1
(ties towards the left). Each profile bounds the block counts for
all six pairs at each of the three sums. -/
private inductive Profile : Rate → Rate → Rate → Prop
  | one : Profile ⟨3,1,2,1,1,2⟩ ⟨2,0,2,1,1,1⟩ ⟨1,0,0,0,0,0⟩
  | two : Profile ⟨4,1,3,1,1,2⟩ ⟨2,0,1,0,1,1⟩ ⟨1,0,1,0,0,0⟩
  | three : Profile ⟨3,0,2,1,1,2⟩ ⟨3,0,2,1,1,1⟩ ⟨0,0,0,0,0,0⟩
  | four : Profile ⟨4,1,3,1,1,2⟩ ⟨2,0,2,0,1,1⟩ ⟨1,0,0,0,0,0⟩
  | five : Profile ⟨5,1,3,1,1,3⟩ ⟨2,0,1,0,0,0⟩ ⟨1,0,1,0,0,0⟩
  | six : Profile ⟨4,0,3,1,1,2⟩ ⟨3,0,2,0,1,1⟩ ⟨0,0,0,0,0,0⟩

private def Ordered (P m x y z : ℕ) :=
  (y=x+m ∧ 2*(x+1)+m ≥ 2*(P+m) ∧ x+1 < P+m ∧
      (z+m=x ∨ (x<m ∧ z=x+2*m))) ∨
  (x=y+m ∧ 2*(x+1) < 2*(P+m)+m ∧ P+m ≤ x+1 ∧ z=x+m)

set_option maxHeartbeats 4000000 in
private theorem profiles {P m x y z : ℕ} (lo : 2*P ≤ m) (hi : m ≤ 4*P)
    (ord : Ordered P m x y z) :
    ∃ a b c, Profile a b c ∧ Fits P m x a ∧ Fits P m y b ∧ Fits P m z c := by
  unfold Ordered at ord
  by_cases h0 : fits P m x 1 1 0 ∧ fits P m z 0 0 0
  · by_cases h1 : ¬fits P m y 1 2 0
    · refine ⟨_,_,_,.three,?_⟩
      simp [Fits, fits, top, bot] at *
      repeat' apply And.intro
      all_goals omega
    refine ⟨_,_,_,.six,?_⟩
    simp [Fits, fits, top, bot] at *
    repeat' apply And.intro
    all_goals omega
  by_cases h1 : ¬fits P m y 1 2 0
  · refine ⟨_,_,_,.one,?_⟩
    simp [Fits, fits, top, bot] at *
    repeat' apply And.intro
    all_goals omega
  by_cases h2 : ¬fits P m y 0 2 1
  · refine ⟨_,_,_,.four,?_⟩
    simp [Fits, fits, top, bot] at *
    repeat' apply And.intro
    all_goals omega
  by_cases h3 : ¬(fits P m y 0 1 0 ∧ fits P m y 2 2 0)
  · refine ⟨_,_,_,.two,?_⟩
    simp [Fits, fits, top, bot] at *
    repeat' apply And.intro
    all_goals omega
  refine ⟨_,_,_,.five,?_⟩
  simp [Fits, fits, top, bot] at *
  repeat' apply And.intro
  all_goals omega

section Lifting
variable {P m : ℕ} [NeZero P] [NeZero m]
private def segment (m : ℕ) (A : Fin 3 → Finset (ZMod P)) (i : Fin 3) :=
  (Ico (bot m i) (top P m i)).filter fun x : ℕ => (x : ZMod P) ∈ A i

private def window (m : ℕ) (A : Fin 3 → Finset (ZMod P)) :=
  univ.biUnion (segment m A)

private def B (m : ℕ) (A : Fin 3 → Finset (ZMod P)) : Finset (ZMod m) :=
  (window m A).image Nat.cast

private def sums (A D : Finset ℕ) (t : ℕ) :=
  (A ×ˢ D).filter fun z => z.1 + z.2 = t

private def cross (A D : Finset (ZMod P)) (t : ZMod P) :=
  (A ×ˢ D).filter fun z => z.1 + z.2 = t

private def N (m : ℕ) (A : Fin 3 → Finset (ZMod P)) (t : ℕ) :=
  (sums (window m A) (window m A) t).card

private theorem coversWindow (A : Fin 3 → Finset (ZMod P))
    (ha : ∀ t : ZMod P, ∃ i j : Fin 3, ((i=0 ∧ j=1) ∨ (i=2 ∧ j=2)) ∧
        ∃ a ∈ A i, ∃ b ∈ A j, a+b=t)
    (t : ZMod m) : 1 ≤ (pairs (B m A) t).card := by
  let w := max (m/2) (2*((m+1)/4))+P-1
  let s := w + (t - (w : ZMod m)).val
  have hp := NeZero.pos P
  have hs : w ≤ s ∧ s < w + m := by
    have := (t - (w : ZMod m)).val_lt
    dsimp [s]; omega
  have ht : (s : ZMod m) = t := by simp [s]
  obtain ⟨i,j,hij,a,ha',b,hb',hab⟩ := ha s
  let u := max (bot m i) (s+1-top P m j)
  let x := u + (a - (u : ZMod P)).val
  have hx : u ≤ x ∧ x < u+P := by
    have := (a - (u : ZMod P)).val_lt
    dsimp [x]; omega
  have bounds : bot m i ≤ x ∧ x < top P m i ∧ bot m j ≤ s-x ∧ s-x < top P m j ∧ x ≤ s := by
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [u,bot,top,w] at hx hs ⊢ <;> omega
  obtain ⟨h0,h1,h2,h3,h4⟩ := bounds
  have ax : (x : ZMod P) = a := by simp [x]
  have by' : ((s-x : ℕ) : ZMod P) = b := by rw [Nat.cast_sub h4, ax, ← hab]; abel
  apply Finset.card_pos.mpr
  refine ⟨((x : ZMod m), ((s-x : ℕ) : ZMod m)), mem_pairs.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
      ⟨mem_Ico.mpr ⟨h0,h1⟩, ax.symm ▸ ha'⟩⟩,rfl⟩
  · exact mem_image.mpr ⟨s-x, mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr
      ⟨mem_Ico.mpr ⟨h2,h3⟩, by'.symm ▸ hb'⟩⟩,rfl⟩
  · rw [← Nat.cast_add, Nat.add_sub_of_le h4, ht]

omit [NeZero m] in
private theorem count (A : Fin 3 → Finset (ZMod P)) {s k : ℕ} {i j : Fin 3}
    (h : fits P m s i j k) :
    (sums (segment m A i) (segment m A j) s).card ≤ k*(cross (A i) (A j) s).card := by
  have hp := NeZero.pos P
  let u := max (bot m i) (s+1-top P m j)
  let f (z : ℕ × ℕ) := ((z.1-u)/P, ((z.1 : ZMod P), (z.2 : ZMod P)))
  refine le_trans (b := ((range k) ×ˢ cross (A i) (A j) s).card)
    (card_le_card_of_injOn f ?_ ?_) (by rw [card_product, card_range])
  · rintro ⟨x,y⟩ hz
    simp only [SetLike.mem_coe, sums, mem_filter, mem_product, segment, mem_Ico] at hz
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).2 ?_),
      mem_filter.mpr ⟨mem_product.mpr ⟨hz.1.1.2,hz.1.2.2⟩,?_⟩⟩
    · change x-u < k*P
      dsimp [u]; unfold fits at h; omega
    · change (x : ZMod P) + (y : ZMod P) = (s : ZMod P)
      rw [← Nat.cast_add,hz.2]
  · rintro ⟨x,y⟩ hz ⟨x',y'⟩ hw he
    simp only [SetLike.mem_coe, sums, mem_filter, mem_product, segment, mem_Ico] at hz hw
    have hx : u ≤ x := by dsimp [u]; omega
    have hx' : u ≤ x' := by dsimp [u]; omega
    simp only [f, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff] at he
    have heq : (x-u)%P = (x'-u)%P := Nat.ModEq.sub hx hx' he.2.1 (Nat.ModEq.refl _)
    have h1 := Nat.div_add_mod (x-u) P
    rw [heq, he.1] at h1
    have h2 := Nat.div_add_mod (x'-u) P
    exact Prod.ext (by omega) (by omega)

omit [NeZero m] in
private theorem ordinaryBound (A : Fin 3 → Finset (ZMod P)) {s : ℕ} {r : Rate}
    (h : Fits P m s r) :
    N m A s ≤ ∑ i, ∑ j, r.get i j * (cross (A i) (A j) s).card := by
  have sub : sums (window m A) (window m A) s ⊆
      univ.biUnion fun i => univ.biUnion fun j => sums (segment m A i) (segment m A j) s := by
    rintro ⟨x,y⟩ hz
    simp only [window, sums, mem_filter, mem_product, mem_biUnion, mem_univ, true_and] at hz ⊢
    obtain ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,eq⟩ := hz
    exact ⟨i,j,⟨hi,hj⟩,eq⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ =>
    card_biUnion_le.trans (sum_le_sum fun j _ => count A (fitsAll h i j))))

omit [NeZero P] in
private theorem three (A : Fin 3 → Finset (ZMod P)) (lo : 2*P ≤ m) (t : ZMod m) :
    (pairs (B m A) t).card ≤ N m A t.val + N m A (t.val+m) + N m A (t.val+2*m) := by
  let W := window m A
  have b {x : ℕ} (h : x ∈ W) : x < P+m := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    have := (mem_Ico.mp (mem_filter.mp hi).1).2
    fin_cases i <;> simp [top] at this <;> omega
  let f (z : ℕ × ℕ) := ((z.1 : ZMod m),(z.2 : ZMod m))
  have sub : pairs (B m A) t ⊆
      ((sums W W t.val ∪ sums W W (t.val+m)) ∪ sums W W (t.val+2*m)).image f := by
    rintro ⟨a,b'⟩ hab
    simp only [mem_pairs,B,mem_image] at hab
    obtain ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,he⟩ := hab
    have ex := b hx
    have ey := b hy
    have eq : (x+y)%m = t.val := by rw [← ZMod.val_natCast,Nat.cast_add,he]
    have hq : (x+y)/m < 3 := (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by omega)
    have heq := Nat.div_add_mod (x+y) m
    rw [eq] at heq
    refine mem_image.mpr ⟨(x,y),?_,rfl⟩
    simp only [mem_union,sums,mem_filter,mem_product,W,hx,hy,true_and]
    have alt : ∀ n : ℕ, n < 3 → n=0 ∨ n=1 ∨ n=2 := by omega
    rcases alt _ hq with h|h|h <;> rw [h] at heq <;> omega
  refine (card_le_card sub).trans (card_image_le.trans ((card_union_le _ _).trans ?_))
  exact Nat.add_le_add_right (card_union_le _ _) _

end Lifting

/- The scheme for a step of 2p (true) differs from the one for
small steps and steps of 4p (false). -/
private def D (b : Bool) : Fin 3 → Finset ℕ :=
  if b then ![{0,2},{8,9,10,13,14},{4,5,7,8}]
  else ![{0,1},{6,7,9,11,13},{3,4,6,7}]

private def first (b : Bool) : ℕ := if b then 9 else 7

private theorem digitBound (b : Bool) (i : Fin 3) {e : ℕ} (he : e ∈ D b i) : e ≤ 14 := by
  cases b <;> fin_cases i <;> simp [D] at he <;> omega

private theorem digitsCover (b : Bool) (i j : Fin 3)
    (ij : (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2))
    (t : ℕ) (hl : first b ≤ t+1) (hu : t ≤ first b + 7) :
    ∃ a ∈ D b i, ∃ a' ∈ D b j, a+a'=t := by
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases b <;> simp [first] at hl hu
  all_goals
    have := show 6 ≤ t by omega
    have := show t ≤ 16 by omega
    interval_cases t <;> decide

private def choices (b : Bool) (e h : ℕ) (i j : Fin 3) (q : ℕ) :=
  (D b i ×ˢ D b j).filter fun z => z.1 + z.2 + q = e + 8*h

private def wt (b : Bool) (e h : ℕ) (i j : Fin 3) :=
  max (choices b e h i j 0).card (choices b e h i j 1).card

private def fee (b : Bool) (k : Rate) (e h : ℕ) :=
  2*(k.a * wt b e h 0 0) + 2*(k.b * wt b e h 1 1) +
  4*(k.c * wt b e h 0 2) + 4*(k.d * wt b e h 1 2) +
    max (4*(k.f * wt b e h 0 1)) (2*(k.g * wt b e h 2 2))

private def total (b : Bool) (k : Rate) (e : ℕ) :=
  fee b k e 0 + fee b k e 1 + fee b k e 2 + fee b k e 3

/- Bound the joint cost by the maximum over the three possible modes.
For a small step, permit either neighbour (or the same digit) independently. -/
private def nearMax (k : Rate) (e : ℕ) :=
  max (total false k e) (max (total false k ((e+1)%8)) (total false k ((e+7)%8)))

private def joint (a b c : Rate) (e : ℕ) :=
  max (total false a e + nearMax b e + nearMax c e)
    (max (total false a e + total false b ((e+4)%8) + total false c ((e+4)%8))
      (max (total true a e + total true b ((e+2)%8) + total true c ((e+6)%8))
           (total true a e + total true b ((e+6)%8) + total true c ((e+2)%8))))

set_option maxHeartbeats 6000000 in
private theorem table {a b c : Rate} (h : Profile a b c) (e : ℕ) (he : e < 8) :
    joint a b c e ≤ 88 := by
  cases h <;> interval_cases e <;> decide +kernel

section Local
variable {p : ℕ} [Fact p.Prime]

private theorem wtSymm (alt : Bool) (e h : ℕ) (i j : Fin 3) : wt alt e h i j = wt alt e h j i := by
  have swap (a b : Fin 3) (q : ℕ) : (choices alt e h a b q).card ≤ (choices alt e h b a q).card := by
    refine card_le_card_of_injOn Prod.swap ?_ (Prod.swap_injective.injOn)
    rintro ⟨x,y⟩ hx
    simpa [choices, add_comm y x, and_comm] using hx
  exact le_antisymm (max_le_max (swap i j 0) (swap i j 1)) (max_le_max (swap j i 0) (swap j i 1))

private theorem totalFee (alt : Bool) {s : ZMod p} (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0) (k : Rate) (c d : ZMod p) (e h : ℕ) :
    ∑ i, ∑ j, k.get i j * wt alt e h i j * nr s c d i j ≤ fee alt k e h := by
  have sym (i j : Fin 3) : k.get i j = k.get j i := by
    fin_cases i <;> fin_cases j <;> rfl
  exact DingLiRuzsa.totalFee hs hk c d (fun i j => k.get i j * wt alt e h i j)
    (fun i j => by rw [sym i j, wtSymm alt e h i j])

/- The middle digit depends only on the reduction modulo 8p. -/
private def reduce (p : ℕ) : ZMod (M p) →+* ZMod (8*p) :=
  ZMod.castHom (Nat.dvd_mul_left _ _) _

private def middle (t : ZMod (M p)) : ℕ := (reduce p t).val / p

private theorem middle_lt (t : ZMod (M p)) : middle t < 8 :=
  (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr (reduce p t).val_lt

private theorem middle_enc (c d : ZMod p) (e : ℕ) :
    middle (enc c e d) = e%8 := by
  unfold middle enc
  rw [map_natCast, ZMod.val_natCast, mul_comm 8 p, Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (NeZero.pos p), Nat.div_eq_of_lt c.val_lt]
  omega

/- For each root, the low digits and hence the low carry are
already determined before selecting a pair of middle digits. -/
private def bucket (alt : Bool) (s c : ZMod p) (e h : ℕ) (i j : Fin 3) (r : ZMod p) :=
  let x := (r+slope s j*c)/(slope s i+slope s j)
  let y := c-x
  let q := if x.val+y.val < p then 0 else 1
  (choices alt e h i j q).image (fun z => (atom s i x z.1,atom s j y z.2))

private theorem bucketBound (alt : Bool) (s c : ZMod p) (e h : ℕ) (i j : Fin 3) (r : ZMod p) :
    (bucket alt s c e h i j r).card ≤ wt alt e h i j := by
  unfold bucket
  exact card_image_le.trans (by split; exact le_max_left _ _; exact le_max_right _ _)

private def tile (alt : Bool) (s : ZMod p) (i : Fin 3) : Finset (ZMod (M p)) :=
  univ.biUnion fun x => (D alt i).image (atom s i x)

private theorem coversTile (alt : Bool) {s : ZMod p} (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0) (t : ZMod (M p)) :
    ∃ i j : Fin 3, ((i=0 ∧ j=1) ∨ (i=2 ∧ j=2)) ∧
        ∃ a ∈ tile alt s i, ∃ b ∈ tile alt s j, a+b=t := by
  obtain ⟨c,e,d,hl,hu,rfl⟩ := decode (first alt) t
  obtain ⟨i,j,hij,x,y,hc,hd⟩ := parabolaCover hs hk c d
  obtain ⟨q,hq,hval⟩ := lowDigits hc
  have hf : 0 < first alt := by cases alt <;> decide
  obtain ⟨a,ha,b,hb,he⟩ := digitsCover alt i j hij (e-q) (by omega) (by omega)
  exact ⟨i,j,hij,atom s i x a,mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ ha⟩,
    atom s j y b,mem_biUnion.mpr ⟨y,mem_univ _,mem_image_of_mem _ hb⟩,
    joinDigits hd hval (by omega)⟩

private def layer (alt : Bool) (s c d : ZMod p) (e h : ℕ) (i j : Fin 3) :=
  (roots (discr (slope s i) (slope s j) c (d-h))).biUnion (bucket alt s c e h i j)

private theorem layerBound (alt : Bool) (s c d : ZMod p) (e h : ℕ) (i j : Fin 3) :
    (layer alt s c d e h i j).card ≤ wt alt e h i j * nr s c (d-h) i j := by
  unfold layer
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun r _ => bucketBound alt s c e h i j r)).trans ?_
  rw [sum_const, smul_eq_mul, mul_comm]
  exact le_rfl

private theorem grouped (alt : Bool) {s : ZMod p} (hk : ∀ i j, slope s i + slope s j ≠ 0)
    (i j : Fin 3) (c d : ZMod p) {e : ℕ} (hu : e < 8) :
    cross (tile alt s i) (tile alt s j) (enc c e d) ⊆
      (range 4).biUnion (fun h => layer alt s c d e h i j) := by
  rintro ⟨u,v⟩ huv
  simp only [cross, mem_filter, mem_product, tile, mem_biUnion, mem_image, mem_univ,
    true_and] at huv
  obtain ⟨⟨⟨x,a,ha,rfl⟩,⟨y,b,hb,rfl⟩⟩,ht⟩ := huv
  unfold atom at ht
  obtain ⟨hc,h,hh,hd,q,hq,hval,he⟩ :=
    splitDigits 0 ht (by omega) (by
      have := digitBound alt i ha
      have := digitBound alt j hb
      omega)
  rw [Nat.cast_zero, add_zero] at hd
  rw [mul_zero, add_zero] at he
  let r := (slope s i+slope s j)*x - slope s j*c
  have hr : r ∈ roots (discr (slope s i) (slope s j) c (d-h)) :=
    mem_filter.mpr ⟨mem_univ _,toRoot hc (eq_sub_of_add_eq hd)⟩
  apply mem_biUnion.mpr
  refine ⟨h,hh,mem_biUnion.mpr ⟨r,hr,?_⟩⟩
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

private theorem costBound (alt : Bool) {s : ZMod p} (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0) (k : Rate) (t : ZMod (M p)) :
    (∑ i, ∑ j, k.get i j * (cross (tile alt s i) (tile alt s j) t).card) ≤ total alt k (middle t) := by
  obtain ⟨c,e,d,_,hu,rfl⟩ := decode 0 t
  have he : e < 8 := by omega
  rw [middle_enc, Nat.mod_eq_of_lt he]
  let F (i j : Fin 3) (h : ℕ) := k.get i j * wt alt e h i j * nr s c (d-h) i j
  have ub (i j : Fin 3) :
      k.get i j * (cross (tile alt s i) (tile alt s j) (enc c e d)).card ≤ ∑ h ∈ range 4, F i j h := by
    refine le_trans (Nat.mul_le_mul_left _ ((card_le_card (grouped alt hk i j c d he)).trans
      card_biUnion_le)) ?_
    rw [mul_sum]
    apply sum_le_sum
    intro h _
    unfold F
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (layerBound alt s c d e h i j)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => ub i j).trans ?_
  simp_rw [show ∀ i, ∑ j, ∑ h ∈ range 4, F i j h =
    ∑ h ∈ range 4, ∑ j, F i j h from fun _ => sum_comm]
  rw [sum_comm]
  refine (sum_le_sum fun (h : ℕ) _ => totalFee alt hs hk k c (d-h) e h).trans ?_
  simp [sum_range_succ,total]

end Local

/- The middle digit can move by at most one step in each direction
for small g. Otherwise retain the exact pair of offsets. -/
private def Near (x y : ℕ) := y = x ∨ y = (x+1)%8 ∨ y = (x+7)%8

private inductive Linked : Bool → ℕ → ℕ → ℕ → Prop
  | short {x y z} : Near x y → Near x z → Linked false x y z
  | half (x) : Linked false x ((x+4)%8) ((x+4)%8)
  | plus (x) : Linked true x ((x+2)%8) ((x+6)%8)
  | minus (x) : Linked true x ((x+6)%8) ((x+2)%8)

private theorem Linked.swap {alt x y z} (h : Linked alt x y z) : Linked alt x z y := by
  cases h with
  | short a b => exact .short b a
  | half x => exact .half x
  | plus x => exact .minus x
  | minus x => exact .plus x

private theorem near_le (k : Rate) {x y : ℕ} (h : Near x y) :
    total false k y ≤ nearMax k x := by
  unfold nearMax
  rcases h with rfl|rfl|rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem linkedCost {a b c : Rate} {alt : Bool} {x y z : ℕ}
    (h : Profile a b c) (hx : x < 8) (l : Linked alt x y z) :
    total alt a x + total alt b y + total alt c z ≤ 88 := by
  apply le_trans _ (table h x hx)
  unfold joint
  cases l with
  | short u v =>
    exact (Nat.add_le_add (Nat.add_le_add_left (near_le b u) _) (near_le c v)).trans
      (le_max_left _ _)
  | half => exact (le_max_left _ _).trans (le_max_right _ _)
  | plus => exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  | minus => exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

section Correlation
variable {p : ℕ} [Fact p.Prime]

private theorem divisor {g : ℕ} (hp : 11 ≤ p) (h : g ∣ 8*p) :
    g ≤ p ∨ g = 2*p ∨ g = 4*p ∨ g = 8*p := by
  by_cases d : p ∣ g
  · obtain ⟨k,rfl⟩ := d
    rw [mul_comm p k] at h
    have H := Nat.dvd_of_mul_dvd_mul_right (NeZero.pos p) h
    have hk : k ≤ 8 := Nat.le_of_dvd (by decide) H
    have hk' : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by
      interval_cases k <;> revert H <;> decide
    rcases hk' with rfl|rfl|rfl|rfl <;> rw [mul_comm p] <;> omega
  · have cp := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr d).symm
    exact Or.inl ((Nat.le_of_dvd (by decide : 0 < 8) (cp.dvd_of_dvd_mul_right h)).trans
      (by omega))

/- Write m modulo 8p as a unit times a divisor g. Lift the inverse
unit to the larger ring; reduction is surjective on units. -/
private theorem normalizeStep (p m : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ v : (ZMod (M p))ˣ, ∃ g : ℕ, reduce p (↑v * ↑m) = g ∧
      (g ≤ p ∨ g = 2*p ∨ g = 4*p) := by
  obtain ⟨g,hg,u,⟨u,rfl⟩,h⟩ := ZMod.eq_unit_mul_divisor (m : ZMod (8*p))
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective (show 8*p ∣ M p from Nat.dvd_mul_left _ _) u⁻¹
  have he : reduce p (↑v * ↑m) = g := by
    rw [map_mul, map_natCast, h]
    have hv' : reduce p v = (↑u⁻¹ : ZMod (8*p)) := congrArg Units.val hv
    rw [hv', Units.inv_mul_cancel_left]
  rcases divisor hp hg with a|a|a|a
  · exact ⟨v,g,he,Or.inl a⟩
  · exact ⟨v,g,he,Or.inr (Or.inl a)⟩
  · exact ⟨v,g,he,Or.inr (Or.inr a)⟩
  · exact ⟨v,0,by rw [he,a,ZMod.natCast_self,Nat.cast_zero],Or.inl (Nat.zero_le _)⟩

private theorem middle_step {x y w : ZMod (M p)} {g : ℕ}
    (h : y = x+w) (hw : reduce p w = g) :
    middle y = ((reduce p x).val + g) / p % 8 := by
  unfold middle
  have div (n : ℕ) : n % (8*p) / p = n / p % 8 := by
    rw [mul_comm 8 p, Nat.mod_mul_right_div_self]
  rw [h, map_add, hw, show reduce p x + ↑g = ↑((reduce p x).val + g) by simp,
    ZMod.val_natCast, div]

private theorem smallStep {x y w : ZMod (M p)} {g : ℕ}
    (h : y = x+w) (hw : reduce p w = g) (hg : g ≤ p) :
    Near (middle x) (middle y) ∧ Near (middle y) (middle x) := by
  have hx := middle_lt x
  have hy := middle_lt y
  have lo : middle x ≤ ((reduce p x).val + g) / p :=
    Nat.div_le_div_right (Nat.le_add_right _ _)
  have hi : ((reduce p x).val + g) / p ≤ middle x + 1 := by
    have a := Nat.div_le_div_right (c := p) (Nat.add_le_add_left hg (reduce p x).val)
    simpa [middle, Nat.add_div_right _ (NeZero.pos p)] using a
  have := middle_step h hw
  unfold Near
  omega

private theorem bigStep {x y w : ZMod (M p)} {k : ℕ}
    (h : y = x+w) (hw : reduce p w = ↑(k*p)) :
    middle y = (middle x+k)%8 := by
  rw [middle_step h hw, Nat.add_mul_div_right _ _ (NeZero.pos p)]
  rfl

private theorem arrange (hp : 11 ≤ p) (m : ℕ) :
    ∃ v : (ZMod (M p))ˣ, ∃ alt : Bool, ∀ x y z : ZMod (M p),
      y = x + ↑v * ↑m → x = z + ↑v * ↑m →
      Linked alt (middle x) (middle y) (middle z) := by
  obtain ⟨v,g,hw,hg⟩ := normalizeStep p m hp
  refine ⟨v,?_⟩
  rcases hg with h|rfl|rfl
  · refine ⟨false,fun x y z hy hz => ?_⟩
    exact .short (smallStep hy hw h).1 (smallStep hz hw h).2
  · refine ⟨true,fun x y z hy hz => ?_⟩
    have hx := bigStep hz hw
    have := middle_lt z
    rw [bigStep hy hw, show middle z = (middle x + 6)%8 by omega]
    exact .plus _
  · refine ⟨false,fun x y z hy hz => ?_⟩
    have hx := bigStep hz hw
    have := middle_lt z
    rw [bigStep hy hw, show middle z = (middle x + 4)%8 by omega]
    exact .half _

end Correlation

section Combination
variable {p : ℕ} [Fact p.Prime]

private def dilate (v : (ZMod (M p))ˣ) (A : Finset (ZMod (M p))) :=
  univ.filter fun a : ZMod (M p) => (v : ZMod (M p)) * a ∈ A

private theorem dilateCover (v : (ZMod (M p))ˣ) (alt : Bool) {s : ZMod p}
    (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0) (t : ZMod (M p)) :
    ∃ i j : Fin 3, ((i=0 ∧ j=1) ∨ (i=2 ∧ j=2)) ∧
        ∃ a ∈ dilate v (tile alt s i), ∃ b ∈ dilate v (tile alt s j), a+b=t := by
  obtain ⟨i,j,hij,a,ha,b,hb,hab⟩ := coversTile alt hs hk (↑v*t)
  refine ⟨i,j,hij,↑v⁻¹*a,?_,↑v⁻¹*b,?_,?_⟩
  · simp [dilate, Units.mul_inv_cancel_left, ha]
  · simp [dilate, Units.mul_inv_cancel_left, hb]
  · rw [← mul_add, hab, Units.inv_mul_cancel_left]

private theorem dilateCount (v : (ZMod (M p))ˣ) (A D : Finset (ZMod (M p)))
    (t : ZMod (M p)) :
    (cross (dilate v A) (dilate v D) t).card ≤ (cross A D (↑v*t)).card := by
  refine card_le_card_of_injOn (fun z => (↑v*z.1,↑v*z.2)) ?_ ?_
  · rintro ⟨x,y⟩ hz
    simp only [SetLike.mem_coe, cross, dilate, mem_filter, mem_product, mem_univ, true_and] at hz
    exact mem_filter.mpr ⟨mem_product.mpr hz.1,by dsimp only; rw [← mul_add,hz.2]⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ he
    exact Prod.ext ((v.mul_right_inj).mp (congrArg Prod.fst he))
      ((v.mul_right_inj).mp (congrArg Prod.snd he))

private theorem profileBound {m x y z : ℕ} (lo : 2*M p ≤ m) (hi : m ≤ 4*M p)
    (v : (ZMod (M p))ˣ) (alt : Bool)
    (step : ∀ a b c : ZMod (M p), b = a + ↑v * ↑m → a = c + ↑v * ↑m →
      Linked alt (middle a) (middle b) (middle c))
    {s : ZMod p} (hs : quadraticChar (ZMod p) s = -1)
    (hk : ∀ i j, slope s i + slope s j ≠ 0)
    (ord : Ordered (M p) m x y z) :
    let A := fun i => dilate v (tile alt s i)
    N m A x + N m A y + N m A z ≤ 88 := by
  intro A
  obtain ⟨a,b,c,h,hx,hy,hz⟩ := profiles lo hi ord
  let V (t : ℕ) := (↑v : ZMod (M p)) * ↑t
  have cost {t : ℕ} {r : Rate} (ht : Fits (M p) m t r) :
      N m A t ≤ total alt r (middle (V t)) := by
    refine (ordinaryBound A ht).trans (le_trans ?_ (costBound alt hs hk r (V t)))
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      Nat.mul_le_mul_left _ (dilateCount v _ _ _)
  have changeSum {u t : ℕ} (e : u=t+m) : V u = V t + ↑v * ↑m := by
    unfold V
    rw [e,Nat.cast_add,mul_add]
  have aux : ∃ w : ZMod (M p), N m A z ≤ total alt c (middle w) ∧
      Linked alt (middle (V x)) (middle (V y)) (middle w) := by
    rcases ord with ⟨e,hx',_,eq⟩|⟨e,_,_,f⟩
    · rcases eq with eq|⟨_,eq⟩
      · exact ⟨V z,cost hz,step _ _ _ (changeSum e) (changeSum eq.symm)⟩
      -- The third nonnegative sum is too large to occur. Charge zero
      -- to the residue of the (negative) sum x-m instead.
      have empty : Fits (M p) m z ⟨0,0,0,0,0,0⟩ := by
        simp [Fits, fits, top, bot]
        repeat' apply And.intro
        all_goals omega
      have zero : N m A z ≤ 0 := by
        apply (ordinaryBound A empty).trans
        simp [Fin.sum_univ_succ, Rate.get]
      exact ⟨V x - ↑v * ↑m,zero.trans (Nat.zero_le _),
        step _ _ _ (changeSum e) (sub_add_cancel _ _).symm⟩
    · exact ⟨V z,cost hz,(step _ _ _ (changeSum f) (changeSum e)).swap⟩
  obtain ⟨w,hw,link⟩ := aux
  exact (Nat.add_le_add (Nat.add_le_add (cost hx) (cost hy)) hw).trans
    (linkedCost h (middle_lt _) link)

private theorem asymmetric {m : ℕ} [NeZero m] (hp : 11 ≤ p)
    (lo : 2*M p ≤ m) (hi : m ≤ 4*M p) : Achievable m 88 := by
  obtain ⟨s,hs,h1,h2,h3⟩ := chooseParam hp
  have hk := slopes hp hs h1 h2 h3
  obtain ⟨v,alt,step⟩ := arrange hp m
  let A := fun i => dilate v (tile alt s i)
  refine ⟨B m A, fun t => ⟨coversWindow _ (dilateCover v alt hs hk) t,?_⟩⟩
  apply (three A lo t).trans
  have ht := t.val_lt
  have H := NeZero.pos (M p)
  by_cases a : t.val+1 < M p
  · have h := profileBound lo hi v alt step hs hk (x := t.val+m) (y := t.val+2*m)
      (z := t.val) (Or.inl (by omega))
    change N m A (t.val+m) + N m A (t.val+2*m) + N m A t.val ≤ 88 at h
    omega
  by_cases b : 2*(t.val+1) < 2*M p+m
  · have h := profileBound lo hi v alt step hs hk (x := t.val+m) (y := t.val)
      (z := t.val+2*m) (Or.inr (by omega))
    change N m A (t.val+m) + N m A t.val + N m A (t.val+2*m) ≤ 88 at h
    omega
  exact profileBound lo hi v alt step hs hk (x := t.val) (y := t.val+m) (z := t.val+2*m)
    (Or.inl (by omega))

end Combination
end Asymmetric

/-- An additive basis with at most 88 ordered representations at every residue. -/
theorem uniform88 (m : ℕ) [NeZero m] : Achievable m 88 := by
  rcases le_total m 1936 with h|h
  · exact small 44 h (by decide)
  obtain ⟨p,hp,h11,hl,hu⟩ := enough m h
  let : Fact p.Prime := ⟨hp⟩
  have e : M p = 8*p^2 := by unfold M; ring
  exact Asymmetric.asymmetric h11 (by rw [e]; omega) (by rw [e]; omega)

end DingLiRuzsa
