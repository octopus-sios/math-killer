import Mathlib.Tactic.Positivity
import Conjectures.KashimaOzekiKtreeOddColoring.Graph

/-! Compact reflection for the extension calculation.
A word consists of byte-wide lanes, one per vertex; each lane is a parity mask.
Only the low k+2 bits of each lane are observed. -/

namespace KashimaOzekiKtreeOddColoring.Check

open Finset
variable {k : ℕ}

def read (x i : ℕ) : Mask k := fun c =>
  if x.testBit (8*i+c.val) then 1 else 0
def sig (x : ℕ) : Rows k := fun i => read x i
def family (S : List ℕ) : Label k := {s | ∃ x ∈ S, sig x = s}

theorem read_zero (i) : read (k := k) 0 i = 0 := by
  ext; simp [read]

theorem read_xor (x y i) : read (k := k) (x ^^^ y) i = read x i + read y i := by
  funext c
  simp only [Pi.add_apply, read, Nat.testBit_xor]
  cases x.testBit (8*i+c.val) <;> cases y.testBit (8*i+c.val) <;> decide

def lane (k x i : ℕ) := (x >>> (8*i)) % (2^(k+2))
theorem lane_iff {x y i : ℕ} : lane k x i = lane k y i ↔ read (k := k) x i = read y i := by
  have hb (x c) (h : c < k+2) :
      (lane k x i).testBit c = x.testBit (8*i+c) := by
    simp [lane, Nat.testBit_mod_two_pow,h,Nat.testBit_shiftRight]
  constructor
  · intro h
    funext c
    simp only [read, ← hb _ _ c.isLt, h]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro c
    by_cases hc : c < k+2
    · rw [hb _ _ hc, hb _ _ hc]
      have := congrFun h ⟨c,hc⟩
      simp only [read] at this
      revert this
      cases x.testBit (8*i+c) <;> cases y.testBit (8*i+c) <;> decide
    simp [lane,Nat.testBit_mod_two_pow,hc]

/-- Search for a cover using slots in I. At a row x, any cover must use
some available slot i with the prescribed value x[i]. If the target is to
dominate t, that value must also differ from t[i]. -/
def beats (k t : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => false
  | 0, _, _::_ => true
  | n+1, I, x::xs => I.all fun i =>
    let a := lane k x i
    a == lane k t i || beats k t n (I.erase i) (xs.filter fun y => lane k y i != a)

theorem beats_ok {t n : ℕ} {S I : List ℕ} {b : ℕ → Mask k}
    (ht : ∀ i ∈ I, b i + read t i ≠ 0) (hn : I.length ≤ n)
    (h : beats k t n I S = true) :
    ∃ x ∈ S, ∀ i ∈ I, b i + read x i ≠ 0 := by
  induction n generalizing I S with
  | zero =>
    cases S with
    | nil => simp [beats] at h
    | cons x xs =>
      have : I = [] := by simpa using hn
      exact ⟨x, by simp, by simp [this]⟩
  | succ n ih =>
    cases S with
    | nil => simp [beats] at h
    | cons x xs =>
      by_cases good : ∀ i ∈ I, b i + read x i ≠ 0
      · exact ⟨x, by simp, good⟩
      push Not at good
      obtain ⟨i,hi,he⟩ := good
      have ne : lane k x i ≠ lane k t i := fun e => ht i hi ((lane_iff.mp e) ▸ he)
      rw [beats,List.all_eq_true] at h
      have hh := h i hi
      simp only [beq_eq_false_iff_ne.mpr ne, Bool.false_or] at hh
      obtain ⟨y,hy,hy'⟩ := ih (I := I.erase i)
        (fun j hj => ht j (List.mem_of_mem_erase hj)) (by rw [List.length_erase_of_mem hi]; omega) hh
      obtain ⟨hy,hne⟩ := List.mem_filter.mp hy
      refine ⟨y,List.mem_cons_of_mem _ hy,fun j hj => ?_⟩
      by_cases ji : j = i
      · subst j
        intro he'
        exact (bne_iff_ne.mp hne) (lane_iff.mpr (add_left_cancel (he'.trans he.symm)))
      exact hy' j ((List.mem_erase_of_ne ji).mpr hj)

def wins (k t : ℕ) (S : List ℕ) := beats k t k (List.range k) S

theorem wins_ok {t : ℕ} {S : List ℕ} {b : Rows k} (h : wins k t S)
    (ht : ∀ i, b i + sig t i ≠ 0) : ∃ x ∈ S, ∀ i, b i + sig x i ≠ 0 := by
  let f : ℕ → Mask k := fun i => if h : i < k then b ⟨i,h⟩ else 0
  obtain ⟨x,hx,hb⟩ := beats_ok (b := f) (by
    intro i hi
    have := List.mem_range.mp hi
    simpa [f,this,sig] using ht ⟨i,this⟩) (by simp) h
  exact ⟨x,hx,fun i => by simpa [sig,f] using hb i (List.mem_range.mpr i.isLt)⟩


def colBits : ℕ := 0x010101010101
def flip (a b x : ℕ) :=
  let d := ((x >>> a) ^^^ (x >>> b)) &&& colBits
  (x ^^^ (d <<< a)) ^^^ (d <<< b)

private theorem grid : ∀ (i : Fin 6) (c a : Fin 7),
    (decide (8*i.val+c.val ≥ a.val) && colBits.testBit (8*i.val+c.val-a.val)) =
    decide (c.val = a.val) := by decide +kernel

theorem col_read {i c a : ℕ} (x : ℕ) (hi : i < 6) (hc : c < 7) (ha : a < 7) :
    ((x &&& colBits) <<< a).testBit (8*i+c) = (decide (c = a) && x.testBit (8*i)) := by
  have g : (decide (8*i+c ≥ a) && colBits.testBit (8*i+c-a)) = decide (c = a) :=
    grid ⟨i,hi⟩ ⟨c,hc⟩ ⟨a,ha⟩
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, Bool.and_comm (x.testBit _), ← Bool.and_assoc, g]
  by_cases e : c = a
  · subst c; simp
  simp [e]

theorem flip_read (hk : k ≤ 5) (x : ℕ) (a b : Col k) {i : ℕ} (hi : i ≤ k) :
    read (flip a b x) i = pushMask (Equiv.swap a b) (read x i) := by
  funext c
  simp only [flip, read, pushMask, Equiv.symm_swap, Nat.testBit_xor,
    col_read _ (by omega : i < 6) (by omega : c.val < 7) (by omega : a.val < 7),
    col_read _ (by omega : i < 6) (by omega : c.val < 7) (by omega : b.val < 7),
    Nat.testBit_shiftRight, add_comm a.val, add_comm b.val]
  by_cases ca : c = a
  · subst c
    by_cases e : a = b
    · subst b; simp
    simp [Fin.val_inj, e]
  by_cases cb : c = b
  · subst c; simp [Fin.val_inj,ca]
    cases x.testBit (8*i+b.val) <;> cases x.testBit (8*i+a.val) <;> decide
  simp [Fin.val_inj, ca, cb, Equiv.swap_apply_of_ne_of_ne]

def line (x j : ℕ) := x <<< (8*j)
theorem line_read {j : ℕ} (x i : ℕ) (hk : k ≤ 5) (hx : x < 2^8) :
    read (k := k) (line x j) i = if i = j then read x 0 else 0 := by
  by_cases e : i = j
  · subst i; ext; simp [line,read,Nat.testBit_shiftLeft]
  simp only [e,↓reduceIte]
  funext c
  rw [read, Pi.zero_apply, line, Nat.testBit_shiftLeft]
  rcases lt_or_gt_of_ne e with lt|gt
  · simp [show ¬ 8*i+c.val ≥ 8*j by omega]
  have low : 8 ≤ 8*i+c.val-8*j := by omega
  have hb := Nat.testBit_lt_two_pow (hx.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) low))
  simp [hb]

def hub (k : ℕ) : Col k := ⟨k,by omega⟩
def spare (k : ℕ) : Col k := ⟨k+1,by omega⟩
def lift (k i x : ℕ) :=
  let u := lane k x i
  flip i k ((x % 2^(8*k) ^^^ line u i) ^^^ line u k)
theorem small_lane (hk : k ≤ 5) (x i) : lane k x i < 2^8 :=
  (Nat.mod_lt _ (by positivity : 0 < 2^(k+2))).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem lift_read (hk : k ≤ 5) (x : ℕ) (i : Fin k) :
    read (lift k i x) k = pushMask (Equiv.swap (slot i) (hub k)) (sig x i) ∧
    ∀ j : Fin k, read (lift k i x) j =
      if j = i then 0 else pushMask (Equiv.swap (slot i) (hub k)) (sig x j) := by
  have ll : read (k := k) (lane k x i) 0 = read x i := by funext c; simp [lane,read,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  have lh : read (k := k) (x % 2^(8*k)) k = 0 := by
    funext c; simp [read,Nat.testBit_mod_two_pow]
  have lj (j : Fin k) : read (k := k) (x % 2^(8*k)) j = read x j := by
    funext c
    simp [read,Nat.testBit_mod_two_pow,show 8*j.val+c.val < 8*k by omega]
  have twice (r : Mask k) : r + r = 0 := by
    ext a; simp [← two_mul, show (2 : ZMod 2) = 0 by decide]
  constructor
  · simp only [lift]
    erw [flip_read hk _ (slot i) (hub k) (le_refl k)]
    simp [read_xor, line_read _ _ hk (small_lane hk _ _), ll, lh, sig,
      show k ≠ i.val by omega]
  intro j
  simp only [lift]
  erw [flip_read hk _ (slot i) (hub k) j.isLt.le]
  simp only [read_xor, line_read _ _ hk (small_lane hk _ _), ll, lj, Fin.val_inj,
    show j.val ≠ k by omega, ↓reduceIte, add_zero, sig]
  by_cases e : j = i
  · subst j; simp [twice, show ∀ p : Pal k, pushMask p 0 = 0 from fun _ => rfl]
  simp [e]


/-- A partial product can never invent a signature. -/
def prod (X Y : List ℕ) := X.flatMap fun x => Y.map fun y => x ^^^ y
def comb (k : ℕ) (T : Fin k → List ℕ) : List ℕ → List ℕ
  | [] => [0]
  | i::I => if h : i < k then prod ((T ⟨i,h⟩).map (lift k i)) (comb k T I) else comb k T I

def atBag (k : ℕ) (T : Fin k → List ℕ) := comb k T (List.range k)

theorem comb_ok (T : Fin k → List ℕ) (ne : ∀ i, ∃ t, t ∈ T i)
    {I : List ℕ} (nd : I.Nodup) {x : ℕ} (hx : x ∈ comb k T I) :
    ∃ t : Fin k → ℕ, (∀ i, t i ∈ T i) ∧ ∀ j : ℕ, read (k := k) x j =
      ∑ i : Fin k, if i.val ∈ I then read (lift k i (t i)) j else 0 := by
  induction I generalizing x with
  | nil =>
    simp [comb] at hx
    subst x
    choose t ht using ne
    exact ⟨t,ht,by simp [read_zero]⟩
  | cons i I ih =>
    rw [comb] at hx
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    split at hx
    next hi =>
      simp only [prod, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨_,⟨a,ha,rfl⟩,b,hb,rfl⟩ := hx
      obtain ⟨t,ht,st⟩ := ih nd hb
      let l : Fin k := ⟨i,hi⟩
      refine ⟨Function.update t l a, ?_, ?_⟩
      · intro w
        by_cases e : w = l
        · subst w; simpa using ha
        simp [e,ht]
      intro j
      rw [read_xor, st]
      conv_rhs => rw [← add_sum_erase _ _ (mem_univ l)]
      conv_lhs => arg 2; rw [← add_sum_erase _ _ (mem_univ l)]
      have lm : l.val ∈ i :: I := List.mem_cons_self
      have ln : l.val ∉ I := ni
      simp only [lm, ln, ↓reduceIte, Function.update_self, zero_add]
      congr 1
      refine sum_congr rfl fun w hw => ?_
      have e := (mem_erase.mp hw).1
      simp [e, show w.val ≠ i from fun h => e (Fin.ext h)]
    next hi =>
      obtain ⟨t,ht,st⟩ := ih nd hx
      refine ⟨t,ht,fun j => ?_⟩
      rw [st]
      exact sum_congr rfl fun w _ => by simp [show w.val ≠ i by omega]

theorem bag_ok (hk : k ≤ 5) (T : Fin k → List ℕ) (ne : ∀ i, ∃ t, t ∈ T i)
    {x} (hx : x ∈ atBag k T) :
    ∃ t : Fin k → Rows k, (∀ i, t i ∈ family (T i)) ∧
      read x k = ∑ i, pushMask (Equiv.swap (slot i) (hub k)) (t i i) ∧
      ∀ j : Fin k, read x j =
        ∑ i, if j = i then 0 else pushMask (Equiv.swap (slot i) (hub k)) (t i j) := by
  obtain ⟨t,ht,st⟩ := comb_ok T ne List.nodup_range hx
  refine ⟨fun i => sig (t i),fun i => ⟨t i,ht i,rfl⟩,?_,?_⟩
  · rw [st]; exact sum_congr rfl fun i _ => by simp [(lift_read hk _ _).1]
  · intro j; rw [st]; exact sum_congr rfl fun i _ => by simp [(lift_read hk _ _).2]


def stamps (k : ℕ) := colBits <<< k
def finish (k x : ℕ) : List ℕ :=
  if lane k x k == 2^k-1 then []
  else
    let y := x ^^^ stamps k
    [y,flip k (k+1) y]

theorem stamp_read (hk : k ≤ 5) (i : Fin k) : read (stamps k) i = dot (hub k) := by
  funext c
  simp only [stamps,read,dot,Nat.testBit_shiftLeft]
  have g : (decide (8*i.val+c.val ≥ k) && colBits.testBit (8*i.val+c.val-k)) =
    decide (c.val = k) := grid ⟨i,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩
  rw [g]
  simp [Fin.ext_iff,hub,eq_comm]

theorem full_read (hk : k ≤ 5) : read (2^k-1) 0 = (roots : Mask k) := by
  funext c
  simp only [roots,sum_apply,read,mul_zero,zero_add,dot,slot,Fin.ext_iff]
  have grid' : ∀ i : Fin 6, ∀ c : Fin 7, (2^i.val-1 : ℕ).testBit c.val =
      decide (c.val < i.val) := by decide +kernel
  have g : (2^k-1 : ℕ).testBit c.val = decide (c.val < k) := grid' ⟨k,by omega⟩ ⟨c,by omega⟩
  rw [g]
  by_cases h : c.val < k
  · rw [Fintype.sum_eq_single (⟨c,h⟩ : Fin k) (fun i ne => by simp [show i.val ≠ c.val from fun he => ne (Fin.ext he)])]
    simp [h]
  · have hn (i : Fin k) : i.val ≠ c.val := by omega
    simp [h,hn]

theorem no_pair (x y : Mask k) : x + y ≠ 0 ↔ y ≠ x := by
  have twice : x + x = 0 := by
    ext a; simp [← two_mul, show (2 : ZMod 2) = 0 by decide]
  rw [← twice]
  exact not_congr add_left_cancel_iff

theorem lane_zero_eq {x y i : ℕ} (h : read (k := k) x i = read y 0) :
    lane k x i = lane k y 0 := by
  have he : read (k := k) (lane k x i) 0 = read x i := by
    funext c; simp [lane,read,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simpa [lane] using lane_iff.mpr (he.trans h)

theorem finish_ok (hk : k ≤ 5) {x y : ℕ} (hy : y ∈ finish k x) :
    roots + read (k := k) x k ≠ 0 ∧
    ∃ p : Pal k, (∀ i, p (slot i) = slot i) ∧ (∀ i, p (hub k) ≠ slot i) ∧
      ∀ j : Fin k, read y j = dot (p (hub k)) + pushMask p (read x j) := by
  unfold finish at hy
  split at hy
  · simp at hy
  next h =>
    refine ⟨?_,?_⟩
    · rw [no_pair, ← full_read hk]
      intro he
      apply h
      rw [beq_iff_eq]
      have h' := lane_zero_eq he
      simpa [lane, Nat.mod_eq_of_lt (by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : k ≤ k+2)
        have := Nat.two_pow_pos k
        omega : 2^k-1 < 2^(k+2))] using h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl|rfl
    · refine ⟨Equiv.refl _,fun _ => rfl,?_,fun j => ?_⟩
      · intro i; simp [Fin.ext_iff,hub,slot]; omega
      rw [read_xor, stamp_read hk, add_comm]
      rfl
    let p : Pal k := Equiv.swap (hub k) (spare k)
    refine ⟨p,?_,?_,fun j => ?_⟩
    · intro i; apply Equiv.swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff,hub,spare,slot] <;> omega
    · intro i; simp [p,slot,hub,spare,Fin.ext_iff]; omega
    erw [flip_read hk _ (hub k) (spare k) j.isLt.le, read_xor, stamp_read hk, add_comm (read x j) (dot (hub k))]
    exact (map_add (liftPal p) (dot (hub k)) (read x j)).trans (congrArg (· + pushMask p (read x j)) (lift_dot p (hub k)))

def branch (k : ℕ) (X : List ℕ) := X.flatMap (finish k)


theorem open_of_words (hk : k ≤ 5) {S : List ℕ} {T : Fin k → List ℕ}
    (ne : ∀ i, ∃ t, t ∈ T i) {b : Rows k} {u z : ℕ} (hu : u ∈ S)
    (hz : z ∈ branch k (atBag k T)) (hb : ∀ j, b j + sig (u ^^^ z) j ≠ 0) :
    OpenBag (family S) (fun i => family (T i)) b := by
  obtain ⟨x,hx,hxz⟩ := List.mem_flatMap.mp hz
  obtain ⟨cen,p,fix,nslot,hz'⟩ := finish_ok hk hxz
  obtain ⟨t,ht,tc,tr⟩ := bag_ok hk T ne hx
  let q := fun i => Equiv.swap (slot i) (hub k)
  refine ⟨p (hub k), fun i => (q i).trans p, sig u, t, nslot, ?_,
    ⟨u,hu,rfl⟩,ht,?_,?_⟩
  · intro i j
    by_cases h : j = i
    · simp [q,h,replace]
    · have h1 : slot j ≠ slot i := fun e => h (Fin.ext (congrArg (@Fin.val (k+2)) e))
      have h2 : slot j ≠ hub k := by simp [slot,hub,Fin.ext_iff]; omega
      simp [q,h,replace,Equiv.swap_apply_of_ne_of_ne h1 h2,fix]
  · have H := (map_ne_zero_iff (liftPal p) (liftPal p).injective).mpr cen
    rw [tc, map_add,map_sum] at H
    have rootfix : liftPal p roots = roots := by simp [roots,map_sum,lift_dot,fix]
    rw [rootfix] at H
    exact H
  intro j
  have H := hb j
  unfold sig at H
  rw [read_xor, hz',tr] at H
  have aux (r : Fin k → Mask k) : pushMask p (∑ i, r i) = ∑ i, pushMask p (r i) :=
    map_sum (liftPal p) r univ
  rw [aux] at H
  simp only [apply_ite (pushMask p),show pushMask p 0 = 0 from rfl,← add_assoc] at H
  exact H

def simulates (k : ℕ) (X Y : List ℕ) : Bool :=
  Y.all fun t => X.contains t || wins k t X

def reduces (k : ℕ) (table : List (List ℕ)) (X : List ℕ) : Bool :=
  table.any fun Y => simulates k X Y

theorem sim_ok {X Y : List ℕ} (h : simulates k X Y) (b : Rows k)
    (e : ∃ s ∈ family Y, ∀ i, b i + s i ≠ 0) :
    ∃ x ∈ X, ∀ i, b i + sig x i ≠ 0 := by
  obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := e
  have := List.all_eq_true.mp h t ht
  simp only [Bool.or_eq_true] at this
  rcases this with a|a
  · exact ⟨t,by simpa using a,he⟩
  exact wins_ok a he

def rootMask (k i : ℕ) := (2^k-1) ^^^ (2^i)
def terminal (k : ℕ) (X : List ℕ) :=
  X.any fun x => (List.range k).all fun i => lane k x i != rootMask k i

theorem terminal_ok (hk : k ≤ 5) {X : List ℕ} (h : terminal k X) :
    ∃ s ∈ family (k := k) X, ∀ i, base i + s i ≠ 0 := by
  obtain ⟨x,hx,he⟩ := List.any_eq_true.mp h
  refine ⟨sig x, ⟨x,hx,rfl⟩,fun i => ?_⟩
  have bit : read (2^i.val) 0 = dot (slot i) := by
    funext c; simp [read, Nat.testBit_two_pow,dot,slot,Fin.ext_iff]
  have rb : read (rootMask k i) 0 = base i := by
    rw [rootMask, read_xor, full_read hk,bit,roots,base]
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => if j = i then 0 else dot (slot j)) (mem_univ i)]
    have twice : dot (slot i) + dot (slot i) = 0 := by
      ext a; simp [← two_mul,show (2 : ZMod 2) = 0 by decide]
    rw [add_assoc,twice]
    simp only [↓reduceIte,add_zero]
    apply sum_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [no_pair, ← rb]
  intro eq
  have := lane_zero_eq (i := i.val) (x := x) eq
  have low : rootMask k i < 2^(k+2) := by
    have grid' : ∀ l : Fin 6, ∀ j : Fin 6, j.val < l.val → rootMask l.val j.val < 2^(l.val+2) := by decide +kernel
    exact grid' ⟨k,by omega⟩ ⟨i.val,by omega⟩ i.isLt
  have ne := bne_iff_ne.mp (List.all_eq_true.mp he _ (List.mem_range.mpr i.isLt))
  apply ne
  exact this.trans (by simp [lane,Nat.mod_eq_of_lt low])


/-- Sibling reductions and single-branch reductions compose semantically:
the former can choose a row of the replacement label for the latter. -/
def closed (k : ℕ) (T : List (List ℕ)) :=
  T.all fun X => T.all fun Y => reduces k T (prod X Y)

def of_checks (hk : k ≤ 5) (T : List (List ℕ)) (empty : [0] ∈ T)
    (ends : T.all (terminal k)) (siblings : closed k T)
    (single : ∀ F : Fin k → List ℕ, (∀ i, F i ∈ T) → reduces k T (branch k (atBag k F))) :
    Closure k where
  table := {L | ∃ X ∈ T, family X = L}
  empty := ⟨[0],empty,by ext s; simp [family,show sig (k := k) 0 = 0 by ext i; simp [sig,read_zero],eq_comm]⟩
  terminal := by
    rintro _ ⟨X,hX,rfl⟩
    exact terminal_ok hk (List.all_eq_true.mp ends _ hX)
  insertBag := by
    rintro _ ⟨X,hX,rfl⟩ K hK
    change ∀ i, ∃ Y ∈ T, family Y = K i at hK
    choose F hF he using hK
    have ne (i) : ∃ t, t ∈ F i := by
      obtain ⟨t,ht,_⟩ := List.any_eq_true.mp (List.all_eq_true.mp ends _ (hF i))
      exact ⟨t,ht⟩
    obtain ⟨Y,hY,simY⟩ := List.any_eq_true.mp (single F hF)
    obtain ⟨Z,hZ,simZ⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp siblings X hX) Y hY)
    refine ⟨family Z,⟨Z,hZ,rfl⟩,fun b hb => ?_⟩
    obtain ⟨z,hz,hb'⟩ := sim_ok simZ b hb
    simp only [prod,List.mem_flatMap,List.mem_map] at hz
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    have hy : ∀ i, (b i + sig u i) + sig v i ≠ 0 := by
      simpa only [sig,read_xor,← add_assoc] using hb'
    obtain ⟨w,hw,hw'⟩ := sim_ok simY (fun i => b i + sig u i) ⟨_,⟨v,hv,rfl⟩,hy⟩
    rw [← show (fun i => family (F i)) = K from funext he]
    exact open_of_words hk ne hu hw (by simpa only [sig,read_xor,← add_assoc] using hw')

end KashimaOzekiKtreeOddColoring.Check
