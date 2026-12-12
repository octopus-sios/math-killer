import Conjectures.Sheehan.Sheet

/-!
# A constant-operation Cartesian broadcast

A block of n bits is repeated m times. For the other axis the
i-th bit must be repeated n times, not every n-th bit. Choose n>m
and intersect two periodic words with periods n-1 and n; the diagonal
bits land in positions j*n. Multiplication fills the intervening gaps.
-/

namespace Sheehan.Sheet

def ones (n : ℕ) := 2^n - 1
def stripe (n m : ℕ) := ones (n*m) / ones n

def tile (n m a : ℕ) := (a % 2^n) * stripe n m

def diag (n m b : ℕ) := tile (n-1) m b &&& stripe n m

def stretch (n m b : ℕ) := diag n m b * ones n

variable {n m i j : ℕ}

private lemma powpos (h : 0 < n) : 0 < ones n := by
  unfold ones
  have := Nat.one_lt_pow h.ne' (by decide : 1 < 2)
  omega

private lemma mul_stripe (h : 0 < n) (m : ℕ) : ones n * stripe n m = ones (n*m) := by
  induction m with
  | zero => simp [stripe,ones]
  | succ m ih =>
    have e : ones (n*(m+1)) = ones n * (stripe n m + 2^(n*m)) := by
      rw [Nat.mul_add (ones n),ih]
      unfold ones
      rw [Nat.mul_succ,pow_add,Nat.sub_mul]
      have h1 : 0 < 2^(n*m) := by positivity
      have h2 : 1 ≤ 2^n := (Nat.one_lt_pow h.ne' (by decide : 1 < 2)).le
      have := Nat.mul_le_mul_left (2^(n*m)) h2
      rw [Nat.mul_comm (2^n) (2^(n*m))]
      omega
    exact (congrArg (ones n * ·) (Nat.div_eq_of_eq_mul_right (powpos h) e)).trans e.symm

private lemma stripe_succ (h : 0 < n) (m : ℕ) :
    stripe n (m+1) = stripe n m + 2^(n*m) := by
  apply Nat.eq_of_mul_eq_mul_left (powpos h)
  rw [Nat.mul_add,mul_stripe h,mul_stripe h]
  unfold ones
  rw [Nat.mul_succ,pow_add,Nat.sub_mul]
  have h1 : 0 < 2^(n*m) := by positivity
  have h2 : 1 ≤ 2^n := (Nat.one_lt_pow h.ne' (by decide : 1 < 2)).le
  have := Nat.mul_le_mul_left (2^(n*m)) h2
  rw [Nat.mul_comm (2^n) (2^(n*m))]
  omega

private lemma tile_succ (h : 0 < n) (m a : ℕ) :
    tile n (m+1) a = tile n m a + 2^(n*m) * (a % 2^n) := by
  unfold tile
  rw [stripe_succ h,Nat.mul_add,Nat.mul_comm (a % _) (2^_)]

lemma tile_lt (h : 0 < n) (m a : ℕ) : tile n m a < 2^(n*m) := by
  have e := mul_stripe h m
  have p := Nat.mod_lt a (by positivity : 0 < 2^n)
  have := Nat.mul_le_mul_right (stripe n m) (show a % 2^n ≤ ones n by unfold ones; omega)
  rw [e] at this
  have hp : 0 < 2^(n*m) := by positivity
  unfold tile
  unfold ones at this
  omega

private lemma lo_bit {x y k a : ℕ} (p : x < 2^k) (e : a < k) :
    (x + 2^k * y).testBit a = x.testBit a := by
  have := Nat.testBit_mod_two_pow (x + 2^k * y) k a
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p,decide_eq_true e,Bool.true_and] at this
  exact this.symm

private lemma hi_bit {x y k : ℕ} (p : x < 2^k) (a : ℕ) :
    (x + 2^k * y).testBit (k+a) = y.testBit a := by
  rw [← Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt p,Nat.zero_add]

lemma tile_bit (a : ℕ) (hi : i < n) (hj : j < m) :
    (tile n m a).testBit (n*j+i) = a.testBit i := by
  have h : 0 < n := by omega
  induction m with
  | zero => omega
  | succ m ih =>
    rw [tile_succ h]
    by_cases l : j < m
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt l)
      rw [Nat.mul_succ] at this
      rw [lo_bit (tile_lt h _ _) (by omega),ih l]
    · have : j = m := by omega
      subst j
      rw [hi_bit (tile_lt h _ _),Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

private lemma tile_one (h : 0 < n) (m : ℕ) : tile n m 1 = stripe n m := by
  rw [tile,Nat.mod_eq_of_lt (Nat.one_lt_pow h.ne' (by decide)),one_mul]

private lemma diag_bit (b : ℕ) (hm : m < n) (hi : i < n) (hj : j < m) :
    (diag n m b).testBit (n*j+i) = (decide (i = 0) && b.testBit j) := by
  have h : 0 < n := by omega
  rw [diag,Nat.testBit_and,← tile_one h m,tile_bit _ hi hj]
  by_cases z : i = 0
  · subst i
    have e : n*j+0 = (n-1)*j+j := by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right j (show 1 ≤ n by omega); omega
    rw [e,tile_bit _ (by omega) hj]
    simp
  · have eq : (1 : ℕ).testBit i = false := Nat.testBit_lt_two_pow (Nat.one_lt_pow z (by decide))
    simp [eq,z]

private lemma diag_lt (b : ℕ) (h : 0 < n) (m : ℕ) : diag n m b < 2^(n*m) := by
  unfold diag
  apply lt_of_le_of_lt Nat.and_le_right
  rw [← tile_one h m]
  exact tile_lt h m 1

private lemma diag_succ (b : ℕ) (h : m+1 < n) :
    diag n (m+1) b = diag n m b + 2^(n*m) * (b.testBit m).toNat := by
  have hn : 0 < n := by omega
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n*(m+1)
  · let i := k % n
    let j := k / n
    have e : k = n*j+i := by rw [Nat.add_comm]; exact (Nat.mod_add_div k n).symm
    have hi : i < n := Nat.mod_lt _ hn
    have hj : j < m+1 := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [Nat.mul_comm])
    rw [e,diag_bit b h hi hj]
    by_cases hj' : j < m
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hj')
      rw [Nat.mul_succ] at this
      rw [lo_bit (diag_lt b hn m) (by omega),diag_bit b (by omega) hi hj']
    · have eq : j = m := by omega
      rw [eq,hi_bit (diag_lt b hn m)]
      cases b.testBit m
      · simp
      · by_cases z : i = 0
        · simp [z]
        have e' : (1 : ℕ).testBit i = false := Nat.testBit_lt_two_pow (Nat.one_lt_pow z (by decide))
        simp [e',z]
  · have l := diag_lt b hn (m+1)
    have t : 2^(n*(m+1)) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (l.trans_le t)]
    symm
    apply Nat.testBit_lt_two_pow
    apply lt_of_lt_of_le _ t
    rw [Nat.mul_succ,pow_add]
    have := Nat.mul_le_mul_left (2^(n*m)) (show (b.testBit m).toNat + 1 ≤ 2^n by
      have := Nat.one_lt_pow hn.ne' (by decide : 1 < 2)
      cases b.testBit m <;> simp <;> omega)
    rw [Nat.mul_succ] at this
    have := diag_lt b hn m
    omega

private lemma stretch_succ (b : ℕ) (h : m+1 < n) :
    stretch n (m+1) b = stretch n m b + 2^(n*m) * ((b.testBit m).toNat * ones n) := by
  unfold stretch
  rw [diag_succ b h,Nat.add_mul,Nat.mul_assoc]

lemma stretch_lt (b : ℕ) (hm : m < n) : stretch n m b < 2^(n*m) := by
  induction m with
  | zero => simp [stretch,diag,stripe,ones]
  | succ m ih =>
    rw [stretch_succ b hm,Nat.mul_succ,pow_add]
    have h := ih (by omega)
    have l := Nat.mul_le_mul_left (2^(n*m))
      (show (b.testBit m).toNat * ones n + 1 ≤ 2^n by
        have : 0 < 2^n := by positivity
        cases b.testBit m <;> simp [ones]; omega)
    rw [Nat.mul_succ] at l
    omega

lemma stretch_bit (b : ℕ) (hm : m < n) (hi : i < n) (hj : j < m) :
    (stretch n m b).testBit (n*j+i) = b.testBit j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [stretch_succ b hm]
    by_cases l : j < m
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt l)
      rw [Nat.mul_succ] at this
      rw [lo_bit (stretch_lt b (show m < n by omega)) (by omega),ih (by omega) l]
    · have : j = m := by omega
      subst j
      rw [hi_bit (stretch_lt b (show m < n by omega))]
      cases b.testBit m <;> simp [ones,Nat.testBit_two_pow_sub_one,hi]

end Sheehan.Sheet
