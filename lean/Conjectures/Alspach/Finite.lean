import Conjectures.Alspach.Bridge

/-! No matching or pseudorandomness hypothesis: only arithmetic
conditions on the parameters remain. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop} {W : Finset V}
    {i : I} {x y : V} {E : Finset (I ⊕ V)}


local instance (priority := 2000) : DecidableEq (I ⊕ V) := Classical.typeDecidableEq _

variable {d N L i f t a b : ℕ}

theorem finite_rainbow (h : Factors e) (di : Fintype.card I = d) (nv : Fintype.card V = N)
    (hi : N ≤ 4*d) (q : Regime d N L i f t a b) : Rainbow e := by
  have dn : 2*d ≤ N := by have := q.order; omega
  obtain ⟨W,B,p,D,hw,bw,act,g,sub,cov,cnt⟩ :=
    prepare h di nv dn hi q.far q.seed_count
  let k := d - #(B.image p)
  have bd := (card_le_univ (B.image p)).trans_eq di
  have few : (k:ℝ) ≤ errAt d L 10 := by rwa [show (k:ℝ) = d-(#(B.image p):ℝ) by
    exact Nat.cast_sub bd]
  by_cases small : (N:ℝ)-2*d ≤ errAt d L 1 / 10^16
  · have hs : Scale (Fintype.card I) (Fintype.card V) t a b f L i := by
      rw [di,nv]; exact q.near small
    have mix := q.rich di nv h (hw.size.trans (by rw [di])) sub cov cnt few small
    have nk : ((2*f*k:ℕ):ℝ) ≤ errAt d L 1/10^20 :=
      (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (q.cost few)
    have cb : (#B:ℝ) = 2*((d:ℝ)-k) := by
      rw [act.card_eq h]
      have eq : (k:ℝ) = d-(#(B.image p):ℝ) := Nat.cast_sub bd
      push_cast
      linarith
    have mass := q.mass.1
    have cut : 100000 * (t:ℝ)*b ≤ d := by exact_mod_cast q.cut
    have le : 10^40 * errAt d L 1 ≤ (d:ℝ) := by
      simpa only [errAt,pow_zero,div_one] using q.far.sep (by decide : 0 < 1)
    have sep := q.far.sep (by decide : 1 < 10)
    have one : 100000 * t*b + 2*f*k ≤ #B := by
      have : 100000 * (t:ℝ)*b + ((2*f*k:ℕ):ℝ) ≤ #B := by
        linarith [q.far.ep 1]
      exact_mod_cast this
    have two : N + 2*f*k ≤ #B + 10000*t*b := by
      have : (N:ℝ) + ((2*f*k:ℕ):ℝ) ≤ #B + 10000*(t:ℝ)*b := by
        linarith [q.far.ep 1]
      exact_mod_cast this
    exact (switching h hs act (by rw [di]; exact one) (by rw [di,nv]; exact two)
      (by rw [di]; exact mix)).rainbow
  · refine fill h bw act fun i => ?_
    have r := hw.reserve i
    rw [di,nv] at r
    have s := q.reserve hi (lt_of_not_ge small)
    have l : 4*(k:ℝ) ≤ #(kept (univ \ W) (pairs e i) id) := by linarith
    rw [di]
    exact_mod_cast l

/-- Choose the width of the seed sets by rounding down. -/
theorem finite_scale {L : ℕ} (q : Far d L)
    (grow : N ≤ L^(16 * L^8)) (extra : 2*d + 4*(10^30*(4*(2+2*(16 * L^8)))) ≤ N) :
    ∃ i f t a b, Regime d N L i f t a b := by
  let i := 16 * L^8
  let f := 4*(2+2*i)
  let t := 10^30*f
  have l0 : 1 ≤ L := by exact_mod_cast q.one
  have p8 : 1 ≤ L^8 := Nat.one_le_pow 8 L l0
  have f1 : L^8 ≤ f := by unfold f i; omega
  have f2 : f ≤ 200 * L^8 := by unfold f i; omega
  have t1 : L^8 ≤ t := f1.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have t2 : t ≤ 10^33 * L^8 := by unfold t; omega
  have pos : 0 < t := by omega
  have big : 10^40 ≤ L := by exact_mod_cast q.large
  have size : 300000 * t * L * t ≤ d := calc
    _ ≤ 300000 * (10^33 * L^8) * L * (10^33 * L^8) := by gcongr
    _ = (300000 * 10^33 * 10^33) * L^17 := by ring
    _ ≤ L^2*L^17 := by
      apply Nat.mul_le_mul_right
      exact le_trans (by norm_num : 300000 * 10^33 * 10^33 ≤ (10^40:ℕ)^2)
        (Nat.pow_le_pow_left big 2)
    _ ≤ L^300 := by rw [← pow_add]; exact pow_le_pow_right₀ l0 (by decide)
    _ ≤ d := by exact_mod_cast q.plenty
  let den := 150000 * t * L
  let a := d / den
  let b := L * a
  have denp : 0 < den := by unfold den; positivity
  have dt : den * t ≤ d := by
    unfold den
    exact le_trans (by gcongr; norm_num) size
  have at' : t ≤ a := (Nat.le_div_iff_mul_le denp).mpr (by rw [mul_comm]; exact dt)
  have tb : t ≤ b := at'.trans (Nat.le_mul_of_pos_left _ l0)
  have low : 150000*t*b ≤ d := by
    have := Nat.div_mul_le_self d den
    rw [mul_comm] at this
    change den * a ≤ d at this
    unfold b
    simpa [den,mul_assoc] using this
  have up : d ≤ 200000*t*b := by
    have h : d < (a+1)*den := (Nat.div_lt_iff_lt_mul denp).mp (Nat.lt_succ_self _)
    have t3 : 3 ≤ a := by
      have := pow_le_pow_right₀ l0 (show 1 ≤ 8 by decide)
      rw [pow_one] at this
      omega
    unfold den at h
    unfold b
    nlinarith [Nat.mul_le_mul_left (t*L) t3]
  have cut : 100000*t*b ≤ d := le_trans (by gcongr; norm_num) low
  refine ⟨i,f,t,a,b,q,pos,by omega,rfl,le_rfl,f2,grow,extra,up,cut,rfl,tb,?_⟩
  rw [errAt,le_div_iff₀ (pow_pos q.pos _)]
  have l : b*L^8 ≤ d := calc
    _ ≤ b*t := Nat.mul_le_mul_left b t1
    _ ≤ 150000*t*b := by rw [mul_comm b]; gcongr; omega
    _ ≤ _ := low
  exact_mod_cast l

end Alspach
