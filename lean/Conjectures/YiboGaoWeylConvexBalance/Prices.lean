import Conjectures.YiboGaoWeylConvexBalance.Rays

namespace YiboGaoWeylConvexBalance.Diagram

/-! Possible lengths and bonds of strings at a vertex of maximum weight. -/

noncomputable section
open Real Finset

abbrev Profile := ℕ × ℕ
abbrev thin (n : ℕ) : Profile := (n,3)
abbrev tip := thin 1
abbrev blank := thin 0

/-- Shapes rooted at the centre, up to permutations of the arms. -/
inductive Form : Profile → Profile → Profile → Prop where
  | path (a b : ℕ) : Form (thin a) (thin b) blank
  | end4 (a : ℕ) : Form (thin a) (1,4) blank
  | start4 : Form (2,4) blank blank
  | fork (a : ℕ) (h : 1 ≤ a) : Form (thin a) tip tip
  | pair (m : ℕ) (hm : m ≠ 1) (hk : m ≠ 2) : Form (1,m) blank blank
  | f : Form (2,4) tip blank
  | h3 : Form tip (1,5) blank
  | h4 : Form (thin 2) (1,5) blank
  | e6 : Form (thin 2) (thin 2) tip
  | e7 : Form (thin 3) (thin 2) tip
  | e8 : Form (thin 4) (thin 2) tip
  | swap {a b d} : Form a b d → Form b a d
  | turn {a b d} : Form a b d → Form b d a

variable {B : Type} {M : CoxeterMatrix B} {q : Budget M} {r : B}

namespace Ray

variable (a b d : Ray q r)

def label := if a.n = 0 then 3 else M r (a.f 1)
def shape : Profile := (a.n,a.label)
def charge := if a.n = 0 then 0 else q.fee r (a.f 1) / q.x r

def Apart := 0 < a.n → 0 < b.n → a.f 1 ≠ b.f 1

structure Pack : Prop where
  ab : Apart a b
  ad : Apart a d
  bd : Apart b d
  all : ∀ s, Adj M r s →
    (0 < a.n ∧ a.f 1 = s) ∨ (0 < b.n ∧ b.f 1 = s) ∨ (0 < d.n ∧ d.f 1 = s)

variable {a b d}

lemma Apart.rev (h : Apart a b) : Apart b a := fun g f => Ne.symm (h f g)

lemma Pack.swap (h : Pack a b d) : Pack b a d :=
  ⟨h.ab.rev,h.bd,h.ad,fun s e => or_left_comm.mp (h.all s e)⟩

lemma Pack.turn (h : Pack a b d) : Pack b d a :=
  ⟨h.bd,h.ab.rev,h.ad.rev,fun s e => by rcases h.all s e with x|x|x <;> tauto⟩

lemma first (p : 0 < a.n) : Adj M r (a.f 1) := by
  simpa only [a.zero] using (a.step 0 p).1

lemma legal (a : Ray q r) : a.label ≠ 1 ∧ a.label ≠ 2 := by
  unfold label
  split
  · decide
  · have g := first (a := a) (by omega)
    exact ⟨M.off_diagonal _ _ g.1,g.2⟩

lemma nil (p : a.n = 0) : a.shape = blank := by simp [shape,label,p,blank,thin]
lemma plain (p : a.label = 3) : a.shape = thin a.n := by simp [shape,p,thin]
lemma thick (p : a.label ≠ 3) : 0 < a.n := by
  unfold label at p; split at p <;> omega

lemma fee_pos (a : Ray q r) : 0 ≤ a.charge := by
  unfold charge
  split
  · exact le_rfl
  · exact div_nonneg ((q.pos _).le.trans (q.base (first (a := a) (by omega)))) (q.pos _).le

lemma bound {l : ℕ} {k : ℝ} (pos : 0 < l) (le : l ≤ a.n) (hk : k ≤ bond a.label ^ 2) :
    (l : ℝ) * k < ((l : ℝ)+1) * a.charge := by
  have hn : 0 < a.n := by omega
  have c := a.cost hn
  rw [label,if_neg hn.ne'] at hk
  let w := bond (M r (a.f 1)) ^ 2
  have t : (a.n : ℝ) * w < (a.n+1 : ℝ) * a.charge := by
    rw [charge,if_neg hn.ne',← mul_div_assoc,lt_div_iff₀ (q.pos _)]
    exact c
  have hl : (l : ℝ) ≤ a.n := by exact_mod_cast le
  have hw : 0 ≤ w := sq_nonneg _
  have aux := mul_lt_mul_of_pos_left t (show 0 < (l : ℝ)+1 by positivity)
  have e : (l : ℝ) * k < ((l : ℝ)+1) * a.charge := by
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ a.n + 1 by positivity)
    have jl : (l : ℝ) * k ≤ (l : ℝ) * w := mul_le_mul_of_nonneg_left hk (by positivity)
    linarith [mul_le_mul_of_nonneg_left jl (show (0 : ℝ) ≤ a.n + 1 by positivity),
      mul_le_mul_of_nonneg_right hl hw]
  exact e

lemma cheap {l : ℕ} (p : 0 < l) (h : l ≤ a.n) :
    (l : ℝ) * 1 < ((l : ℝ)+1) * a.charge :=
  bound p h (by nlinarith [unit_bond a.legal.1 a.legal.2])

lemma two (h : a.label ≠ 3) : 2 ≤ bond a.label ^ 2 :=
  multi_bond a.legal.1 a.legal.2 h

lemma size (h : a.label ≠ 3) : 1 < a.charge := by
  have := bound (by decide : 0 < 1) (thick h) (two h)
  norm_num at this
  linarith

lemma Pack.sum (h : Pack a b d) (p : 0 < a.n) (s : 0 < b.n) (t : 0 < d.n) :
    a.charge + (b.charge + d.charge) < 2 := by
  rw [charge,charge,charge,if_neg p.ne',if_neg s.ne',if_neg t.ne',
    ← add_div,← add_div,div_lt_iff₀ (q.pos _)]
  exact q.triple r (h.ab p s) (h.ad p t) (h.bd s t)

set_option maxHeartbeats 600000 in
lemma three (h : Pack a b d) (p : b.n ≤ a.n) (s : d.n ≤ b.n) (t : 0 < d.n) :
    Form a.shape b.shape d.shape := by
  have u := h.sum (by omega) (by omega) t
  have x := cheap (by decide : 0 < 1) (show 1 ≤ a.n by omega)
  have y := cheap (by decide : 0 < 1) (show 1 ≤ b.n by omega)
  have z := cheap (by decide : 0 < 1) t
  norm_num at x y z
  have pa : a.label = 3 := by by_contra f; linarith [size f]
  have pb : b.label = 3 := by by_contra f; linarith [size f]
  have pd : d.label = 3 := by by_contra f; linarith [size f]
  rw [plain pa,plain pb,plain pd]
  have nd : d.n = 1 := by
    by_contra f
    have X := cheap (by decide : 0 < 2) (show 2 ≤ a.n by omega)
    have Y := cheap (by decide : 0 < 2) (show 2 ≤ b.n by omega)
    have Z := cheap (by decide : 0 < 2) (show 2 ≤ d.n by omega)
    norm_num at X Y Z
    linarith
  rw [nd]
  by_cases b1 : b.n = 1
  · rw [b1]; exact .fork _ (by omega)
  have nb : b.n = 2 := by
    by_contra f
    have X := cheap (by decide : 0 < 3) (show 3 ≤ a.n by omega)
    have Y := cheap (by decide : 0 < 3) (show 3 ≤ b.n by omega)
    norm_num at X Y
    linarith
  have cap : a.n < 5 := by
    by_contra! f
    have X := cheap (by decide : 0 < 5) f
    have Y := cheap (by decide : 0 < 2) nb.ge
    norm_num at X Y
    linarith
  rw [nb]
  rcases (show a.n = 2 ∨ a.n = 3 ∨ a.n = 4 by omega) with e|e|e
  · rw [e]; exact .e6
  · rw [e]; exact .e7
  · rw [e]; exact .e8

set_option maxHeartbeats 600000 in
lemma paired (ab : Apart a b) (p : a.label ≠ 3) (t : 0 < b.n) :
    Form a.shape b.shape blank := by
  have s := thick p
  have u : a.charge + b.charge < 2 := by
    rw [charge,charge,if_neg s.ne',if_neg t.ne',← add_div,div_lt_iff₀ (q.pos _)]
    exact q.pair r (ab s t)
  have f : b.label = 3 := by by_contra no; linarith [size p,size no]
  rw [plain f]
  have z := cheap (by decide : 0 < 1) t
  norm_num at z
  have m : a.label = 4 ∨ a.label = 5 := by
    by_contra no
    have := a.legal
    have X := bound (by decide : 0 < 1) s (six_bond (m := a.label) (by omega))
    norm_num at X
    linarith
  rcases m with m|m
  · by_cases lo : a.n = 1
    · rw [shape,m,lo]; exact .swap (.end4 _)
    have cap : a.n = 2 := by
      by_contra no
      have X := bound (by decide : 0 < 3) (show 3 ≤ a.n by omega) (two p)
      norm_num at X
      linarith
    have one : b.n = 1 := by
      by_contra no
      have X := bound (by decide : 0 < 2) cap.ge (two p)
      have Y := cheap (by decide : 0 < 2) (show 2 ≤ b.n by omega)
      norm_num at X Y
      linarith
    rw [shape,m,cap,one]
    exact .f
  · have k : 13 / 5 ≤ bond a.label ^ 2 := by rw [m]; exact five_bond
    have one : a.n = 1 := by
      by_contra no
      have X := bound (by decide : 0 < 2) (show 2 ≤ a.n by omega) k
      norm_num at X
      linarith
    have cap : b.n < 3 := by
      by_contra! no
      have X := bound (by decide : 0 < 1) s k
      have Y := cheap (by decide : 0 < 3) no
      norm_num at X Y
      linarith
    rw [shape,m,one]
    rcases (show b.n = 1 ∨ b.n = 2 by omega) with e|e
    · rw [e]; exact .swap .h3
    · rw [e]; exact .swap .h4

lemma alone (a : Ray q r) : Form a.shape blank blank := by
  by_cases f : a.label = 3
  · rw [plain f]; exact .path _ _
  have s := thick f
  by_cases lo : a.n = 1
  · rw [shape,lo]; exact .pair _ a.legal.1 a.legal.2
  have g := a.price s
  have he : c M (a.f 1) r = bond a.label := by
    rw [label,if_neg s.ne',c_symm,c,if_neg (M.off_diagonal _ _ (first s).1)]
  have l := mul_le_mul_of_nonneg_left (a.below (by omega : 0 < a.n)).2
    (show (0 : ℝ) ≤ a.n + 1 by positivity)
  have cap : a.n * bond a.label < a.n + (1 : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (q.pos r).le
    rw [mul_assoc,← he]
    exact g.trans_le l
  have base := unit_bond a.legal.1 a.legal.2
  have small : a.n = 2 := by
    by_contra no
    have big : (3 : ℝ) ≤ a.n := by exact_mod_cast (show 3 ≤ a.n by omega)
    have k : 4 / 3 ≤ bond a.label := by nlinarith [two f]
    nlinarith
  have four : a.label = 4 := by
    by_contra no
    have k : 13 / 5 ≤ bond a.label ^ 2 := by
      by_cases m : a.label = 5
      · rw [m]; exact five_bond
      have := a.legal
      linarith [six_bond (m := a.label) (by omega)]
    rw [small] at cap
    norm_num at cap
    nlinarith
  rw [shape,small,four]
  exact .start4

lemma ordered (h : Pack a b d) (p : b.n ≤ a.n) (s : d.n ≤ b.n) :
    Form a.shape b.shape d.shape := by
  by_cases e : d.n = 0
  · rw [nil e]
    by_cases g : b.n = 0
    · rw [nil g]; exact alone a
    by_cases f : a.label = 3
    · by_cases k : b.label = 3
      · rw [plain f,plain k]; exact .path _ _
      exact .swap (paired h.ab.rev k (by omega))
    exact paired h.ab f (by omega)
  exact three h p s (by omega)

theorem form (h : Pack a b d) : Form a.shape b.shape d.shape := by
  by_cases p : b.n ≤ a.n
  · by_cases s : d.n ≤ b.n
    · exact ordered h p s
    by_cases u : d.n ≤ a.n
    · exact .swap (.turn (.turn (ordered h.swap.turn u (by omega))))
    exact .turn (ordered h.turn.turn (by omega) p)
  by_cases s : d.n ≤ a.n
  · exact .swap (ordered h.swap (by omega) s)
  by_cases u : d.n ≤ b.n
  · exact .turn (.turn (ordered h.turn u (by omega)))
  exact .swap (.turn (ordered h.swap.turn.turn (by omega) (by omega)))

end Ray
end

end YiboGaoWeylConvexBalance.Diagram
