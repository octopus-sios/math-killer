import Conjectures.Schrijver.MixedMoment
import Conjectures.Schrijver.Regular
import Conjectures.Schrijver.Six

/-! Reduction of the genuinely mixed case to local inequalities. -/
namespace SchrijverEulerianOrientations.Mix
open Finset
noncomputable section

def extra (k : ℕ) : ℝ := if k = 8 then 626/625 else 1

structure Certificate (U : Type*) where
  sys : System C U
  saving : sys.Saving 8 (987/1000)
  seed : ℕ → U
  mat : ∀ i j, sys.mat i j = M i j
  val : ∀ k, EvenTo 8 k → ∀ i, sys.val (seed k) i = start k i
  valid : ∀ k, EvenTo 8 k → sys.valid k (seed k)
  live : ∀ k, EvenTo 8 k → saving.live k (seed k)
  budget : ∀ k, EvenTo 8 k → sys.price k (seed k) ≤ c k * factor k * extra k

variable {U V : Type*} [Fintype V] [LinearOrder V] {G : Graph V} {s : Finset V}

private theorem prod_le {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have hm (j) (hj : j ∈ s) : j ∈ insert i s := mem_insert_of_mem hj
    exact mul_le_mul (h i (mem_insert_self _ _))
      (ih (fun j hj => hf j (hm j hj)) (fun j hj => h j (hm j hj)))
      (prod_nonneg fun j hj => hf j (hm j hj))
      ((hf i (mem_insert_self _ _)).trans (h i (mem_insert_self _ _)))

theorem mixed_of_certificate (B : Certificate U)
    (h : ∀ i ∈ s, EvenTo 8 (G.deg s i)) : G.Sharp s := by
  apply Graph.sharp_induction (by decide : 8 ≤ 10) h
  intro t ht hn hc
  by_cases hh : (G.high t 8).Nonempty
  · have hm : G.Small t 8 := fun i hi => (ht _ hi).2
    have hs : G.high t 8 ⊆ t := filter_subset _ _
    obtain ⟨I,hi,hi',he⟩ := Graph.independence (by decide : 4 ≤ 8) (hm.sub hs)
      ((Graph.clear_of_no_block hm hc).sub hs)
    let u (v) := B.seed (G.deg t v)
    have hv : B.sys.Valid G t u := fun i hi => B.valid _ (ht i hi)
    have hx := System.saving B.saving hv (fun i hi => B.live _ (ht i hi)) hm
      (by decide) hi hi'
    let f := ∏ v ∈ t, factor (G.deg t v)
    have hp : 0 < G.rhs t := prod_pos fun i hi => c_pos ⟨(ht i hi).1,(ht i hi).2.trans (by decide)⟩
    have hq : 0 < f := prod_pos (fun _ _ => factor_pos _)
    have hg : (626/625:ℝ)^(G.high t 8).card * (987/1000)^((8+1)*I.card) <
        (987/1000:ℝ)^(G.high t 8).card := by
      simpa only [one_pow,one_mul] using credit_gap (by norm_num : (0:ℝ)<987/1000)
        (by norm_num) (by norm_num : (0:ℝ) ≤ 626/625) (by norm_num : (0:ℝ)<1)
        (d := 8) (i := I.card) (by norm_num) (card_pos.mpr hh) he
    have hb : B.sys.budget G t u ≤ G.rhs t * f * (626/625:ℝ)^(G.high t 8).card := by
      have hr : (626/625:ℝ)^(G.high t 8).card = ∏ i ∈ t, extra (G.deg t i) := by
        rw [Graph.high,← prod_const, prod_filter]; rfl
      rw [hr,Graph.rhs,System.budget]
      unfold f
      rw [← prod_mul_distrib,← prod_mul_distrib]
      exact prod_le (fun i _ => B.sys.nn _ _) (fun i hi => B.budget _ (ht i hi))
    have hz : G.count t * f ≤ B.sys.Z G t u := by
      apply (majorize ht).trans
      apply le_of_eq
      rw [System.Z]
      have hm' : B.sys.mat = fun i j => (M i j:ℝ) := funext fun i => funext (B.mat i)
      rw [hm']
      exact Graph.spin_congr fun i hi x => (B.val _ (ht i hi) x).symm
    have hw := (hx.trans (mul_le_mul_of_nonneg_right hb (by positivity))).trans_lt
      (show _ < G.rhs t * f * (987/1000:ℝ)^(G.high t 8).card from by
        rw [mul_assoc (G.rhs t*f)]
        exact mul_lt_mul_of_pos_left hg (mul_pos hp hq))
    exact lt_of_mul_lt_mul_right (hz.trans_lt (lt_of_mul_lt_mul_right hw (by positivity))) hq.le
  · apply Four.strict_graph _ hn hc
    intro i hi
    have hn' : G.deg t i ≠ 8 := fun e => hh ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
    have := ht i hi
    unfold EvenTo
    omega

end
end SchrijverEulerianOrientations.Mix
