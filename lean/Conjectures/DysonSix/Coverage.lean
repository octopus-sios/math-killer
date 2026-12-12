import Conjectures.DysonSix.Graphs
import Conjectures.DysonSix.WindowTables

/-!
## Exhaustion of the local test up to relabelling and complement

We verify the semantics of the elementary bit operations, then propagate
coverage one vertex at a time. At each step a certified permutation either
exhibits a forbidden six or maps the extension to a tabulated graph (up
to complement). Tables are irrelevant outside their index range.
-/

namespace DysonSix.Search

/-! ### Packed bit operations -/

theorem bit_or (x y i : ℕ) :
    (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) := Nat.testBit_or x y i
theorem bit_and (x y i : ℕ) :
    (Nat.land x y).testBit i = (x.testBit i && y.testBit i) := Nat.testBit_and x y i
theorem bit_xor (x y i : ℕ) :
    (Nat.xor x y).testBit i = (x.testBit i ^^ y.testBit i) := Nat.testBit_xor x y i
private theorem right_bit (x i j : ℕ) :
    (Nat.shiftRight x i).testBit j = x.testBit (i+j) := Nat.testBit_shiftRight x

private theorem join_eq (f : ℕ → ℕ) (n i : ℕ) :
    (joinBits f n).testBit i = true ↔ ∃ k < n, (f k).testBit i = true := by
  induction n with
  | zero => simp [joinBits]
  | succ n ih =>
    rw [joinBits, bit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨k,hk,h⟩)
      · exact ⟨n,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨k,hk,h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | lt
      · exact .inl h
      · exact .inr ⟨k,lt,h⟩

theorem get_lt (a n i : ℕ) : get a n i < 2^n := by
  change (a >>> (n*i)) &&& ((1 <<< n) - 1) < 2^n
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (by positivity) (by decide))

theorem get_bit (a n i j : ℕ) :
    (get a n i).testBit j = true ↔ j < n ∧ a.testBit (n*i+j) = true := by
  change ((a >>> (n*i)) &&& ((1 <<< n) - 1)).testBit j = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_shiftRight, Nat.add_comm]

private theorem left_bit (a d i : ℕ) :
    (Nat.shiftLeft a d).testBit i = true ↔ d ≤ i ∧ a.testBit (i-d) = true := by
  change (a <<< d).testBit i = true ↔ _
  simp [Nat.testBit_shiftLeft]

private theorem mask_bit (n j : ℕ) : (mask n).testBit j = true ↔ j < n := by
  change ((1 <<< n) - 1).testBit j = true ↔ _
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

theorem names_surj {n h : ℕ} (e : names h n = mask n) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, (p i).val = name h i.val := by
  have eq (j : ℕ) : j < n ↔ ∃ k < n, name h k = j := by
    rw [← mask_bit, ← e, names, join_eq]
    change (∃ k < n, (1 <<< name h k : ℕ).testBit j = true) ↔ _
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]
  let f : Fin n → Fin n := fun i => ⟨name h i, (eq _).mpr ⟨i,i.isLt,rfl⟩⟩
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨k,hk,he⟩ := (eq _).mp j.isLt
    exact ⟨⟨k,hk⟩, Fin.ext he⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hs), fun _ => rfl⟩

theorem by_rows (a h i j : ℕ) (hi : i < 8) (hj : j < 8) :
    (rows a h).testBit (8*i+j) = true ↔ a.testBit (8*name h i+j) = true := by
  rw [rows, join_eq]
  constructor
  · rintro ⟨k,hk,hb⟩
    rw [left_bit, row, get_bit] at hb
    change 8*k ≤ _ ∧ 8*i+j-8*k < _ ∧ a.testBit (8*name h k+(8*i+j-8*k)) = true at hb
    obtain rfl : k = i := by omega
    simpa using hb.2.2
  · intro hb
    refine ⟨i,hi,?_⟩
    rw [left_bit,row,get_bit]
    change 8*i ≤ _ ∧ 8*i+j-8*i < _ ∧ a.testBit (8*name h i+(8*i+j-8*i)) = true
    simpa using And.intro hj hb

private theorem col_mask (i j k : Fin 8) (h : k.val ≤ 8*i.val+j.val) :
    (72340172838076673 : ℕ).testBit (8*i.val+j.val-k.val) = true ↔ j = k := by
  revert i j k h
  decide +kernel

theorem by_cols (a h i j : ℕ) (hi : i < 8) (hj : j < 8) :
    (cols a h).testBit (8*i+j) = true ↔ a.testBit (8*i+name h j) = true := by
  rw [cols, join_eq]
  constructor
  · rintro ⟨k,hk,hb⟩
    rw [left_bit, bit_and, Bool.and_eq_true] at hb
    obtain rfl : j = k := congrArg Fin.val
      ((col_mask ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ hb.1).mp hb.2.2)
    simpa [right_bit, Nat.add_comm] using hb.2.1
  · intro hb
    refine ⟨j,hj,?_⟩
    rw [left_bit, bit_and,Bool.and_eq_true]
    exact ⟨by omega,by simpa [right_bit, Nat.add_comm] using hb,
      (col_mask ⟨i,hi⟩ ⟨j,hj⟩ ⟨j,hj⟩ (by simp)).mpr rfl⟩

theorem permute_bit (a h i j : ℕ) (hi : i < 8) (hj : j < 8) :
    (permute a h).testBit (8*i+j) = true ↔
      a.testBit (8*name h i+name h j) = true := by
  rw [permute, by_cols _ _ i j hi hj]
  exact by_rows a h i (name h j) hi (get_lt h 3 j)

theorem square_bit (n : Fin 9) (i j : Fin 8) :
    (square n).testBit (8*i.val+j.val) = true ↔ i.val < n ∧ j.val < n := by
  revert n i j
  decide +kernel

theorem off_bit (i j : Fin 8) :
    (0x7fbfdfeff7fbfdfe : ℕ).testBit (8*i.val+j.val) = true ↔ i ≠ j := by
  revert i j
  decide +kernel

theorem scatter_bit (x : Fin 128) (k : Fin 64) :
    (scatter x).testBit k = true ↔ k.val % 8 = 0 ∧ x.val.testBit (k.val / 8) = true := by
  revert x k
  decide +kernel


/-- Append one row and its transpose, clearing all unused bits of the parent. -/
theorem extend_bit {n a x i j : ℕ} (hn : n < 8) (hx : x < 2^n)
    (hi : i ≤ n) (hj : j ≤ n) :
    (extend n a x).testBit (8*i+j) = true ↔
      (a.testBit (8*i+j) = true ∧ i < n ∧ j < n) ∨
      (i = n ∧ x.testBit j = true) ∨ (j = n ∧ x.testBit i = true) := by
  have sq : (square n).testBit (8*i+j) = true ↔ i < n ∧ j < n :=
    square_bit ⟨n,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩
  have b : x < 128 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n ≤ 7 by omega))
  have sc : (scatter x).testBit (8*i+j-n) = true ↔
      (8*i+j-n) % 8 = 0 ∧ x.testBit ((8*i+j-n)/8) = true :=
    scatter_bit ⟨x,b⟩ ⟨_,by omega⟩
  rw [extend,bit_or,bit_or,bit_and,Bool.or_eq_true,
    Bool.or_eq_true,Bool.and_eq_true,sq,left_bit,left_bit,sc]
  change _ ∨ (8*n ≤ 8*i+j ∧ x.testBit (8*i+j-8*n) = true) ∨ _ ↔ _
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · by_cases h : i = n
    · simp [h]
    · simp [h, show ¬8*n ≤ 8*i+j by omega]
  · by_cases h : j = n
    · simp [h]
    · constructor
      · rintro ⟨h₁,h₂,_⟩
        omega
      · simp [h]

theorem realize (n : ℕ) (p : Fin n → Prop) :
    ∃ x : ℕ, x < 2^n ∧ ∀ j : Fin n, x.testBit j = true ↔ p j := by
  classical
  let f (k : ℕ) := if h : k < n then if p ⟨k,h⟩ then (2:ℕ)^k else 0 else 0
  refine ⟨joinBits f n % 2^n,Nat.mod_lt _ (by positivity),fun j => ?_⟩
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,join_eq]
  constructor
  · rintro ⟨_,k,hk,hb⟩
    by_cases h : p ⟨k,hk⟩
    · have eq : k = j := by simpa [f,hk,h,Nat.testBit_two_pow] using hb
      subst k
      exact h
    · simp [f,hk,h] at hb
  · intro h
    exact ⟨by simp, j, j.isLt, by simp [f,j.isLt,h]⟩

/-! ### Permutations and complementation -/

open Finset
open scoped Classical
noncomputable section

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

variable {m n : ℕ}

def deg (G : Graph n) (i : Fin n) :=
  (univ.filter fun j => G.Adj i j).card

private theorem complement_card {α : Type} [Fintype α] (i : α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hi : ¬ p i) (hq : ∀ j, q j ↔ i ≠ j ∧ ¬ p j) :
    (univ.filter p).card + (univ.filter q).card + 1 =
      Fintype.card α := by
  let s := univ.filter p
  let t := univ.filter q
  have hd : Disjoint s t :=
    disjoint_left.mpr fun j h h' => ((hq j).mp (mem_filter.mp h').2).2 (mem_filter.mp h).2
  have hi' : i ∉ s ∪ t := by simp [s,t,hi,hq]
  have e : insert i (s ∪ t) = univ := by
    ext j
    simp [s,t,hq]
    grind
  change s.card + t.card + 1 = _
  rw [← card_univ, ← e, card_insert_of_notMem hi', card_union_of_disjoint hd]

theorem deg_compl (G : Graph n) (i : Fin n) : deg G i + deg Gᶜ i + 1 = n := by
  unfold deg
  apply Eq.trans _ (Fintype.card_fin n)
  exact @complement_card _ _ i _ _ (fun _ => Classical.propDecidable _)
    (fun _ => Classical.propDecidable _) (by simp) (fun j => SimpleGraph.compl_adj G i j)

theorem six_compl {G : Graph n} (h : Six G) : Six Gᶜ := by
  obtain ⟨a,d,h⟩ := h
  refine ⟨a,5-d,fun i => ?_⟩
  have aux (b : ℕ) (hb : d+b+1 = Fintype.card (Fin 6)) : b = 5-d := by
    rw [Fintype.card_fin] at hb
    omega
  apply aux
  conv_lhs => lhs; lhs; rw [← h i]
  exact @complement_card _ _ i _ _ (fun _ => Classical.propDecidable _)
    (fun _ => Classical.propDecidable _) (by simp) (by
    intro j
    simp [SimpleGraph.compl_adj,ne_eq,a.injective.eq_iff])

theorem deg_perm (G : Graph n) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    deg (G.comap p) i = deg G (p i) := by
  apply card_bij' (fun j _ => p j) (fun k _ => p.symm k)
  · simp [SimpleGraph.comap_adj]
  · simp [SimpleGraph.comap_adj]
  · simp
  · simp

def opt (c : Bool) (G : Graph n) := if c then Gᶜ else G

theorem opt_comap (G : Graph n) (c : Bool) (p : Fin m ↪ Fin n) :
    (opt c G).comap p = opt c (G.comap p) := by
  cases c <;> ext <;> simp [opt, SimpleGraph.comap_adj, SimpleGraph.compl_adj,
    ne_eq, p.injective.eq_iff]

def Rel (G H : Graph n) : Prop :=
  ∃ (p : Equiv.Perm (Fin n)) (c : Bool), H = opt c (G.comap p)

theorem Rel.six {G H : Graph n} (h : Rel G H) (s : Six H) : Six G := by
  obtain ⟨p,c,rfl⟩ := h
  apply Six.map p.toEmbedding
  cases c
  · exact s
  · simpa [opt] using six_compl s

theorem Rel.trans {G H K : Graph n} (h : Rel G H) (h' : Rel H K) : Rel G K := by
  obtain ⟨p,c,rfl⟩ := h
  obtain ⟨q,d,rfl⟩ := h'
  refine ⟨q.trans p, c ^^ d, ?_⟩
  rw [show (opt c (G.comap p)).comap q = opt c ((G.comap p).comap q)
    from opt_comap _ c q.toEmbedding]
  have e : (G.comap p).comap q = G.comap (q.trans p) := by rfl
  rw [e]
  cases c <;> cases d <;> simp [opt]

def dropLast (G : Graph (n+1)) : Graph n := G.comap Fin.castSucc

theorem lift_dropLast (G : Graph (n+1)) {H : Graph n} (h : Rel (dropLast G) H) :
    ∃ (K : Graph (n+1)), Rel G K ∧ dropLast K = H ∧
      (∃ (p : Equiv.Perm (Fin (n+1))), p (Fin.last n) = Fin.last n ∧
        ∀ i, deg K i = deg G (p i) ∨ deg K i + deg G (p i) = n) := by
  obtain ⟨p,c,rfl⟩ := h
  let f : Fin (n+1) → Fin (n+1) := Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  let q : Equiv.Perm (Fin (n+1)) := Equiv.ofBijective f
    (Finite.surjective_iff_bijective.mp (by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact ⟨Fin.last n, by simp [f]⟩
      · exact ⟨(p.symm j).castSucc, by simp [f]⟩))
  have hl : q (Fin.last n) = Fin.last n := by change f _ = _; simp [f]
  have hp (j : Fin n) : q j.castSucc = (p j).castSucc := by change f _ = _; simp [f]
  have hd (i) : deg (opt c (G.comap q)) i = deg G (q i) ∨
      deg (opt c (G.comap q)) i + deg G (q i) = n := by
    rw [← deg_perm G q i]
    cases c
    · exact Or.inl rfl
    · right
      change deg (G.comap q)ᶜ i + _ = n
      have := deg_compl (G.comap q) i
      omega
  refine ⟨_, ⟨q,c,rfl⟩, ?_, q, hl, hd⟩
  have e : (G.comap q).comap Fin.castSucc = (dropLast G).comap p := by
    ext i j
    simp only [dropLast, SimpleGraph.comap_adj, hp]
  exact (opt_comap _ c (Fin.castSuccEmb)).trans (congrArg (opt c) e)

/-! ### Completeness of the transitions -/

variable {prev len tab size : ℕ}

theorem allN_spec (f : ℕ → Bool) (k : ℕ) (h : allN f k = true) :
    ∀ j, j < k → f j = true := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    rw [allN, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact h.1
    · exact ih h.2 _ lt

def Enc (G : Graph n) (a : ℕ) : Prop :=
  ∀ i j : Fin n, a.testBit (8*i.val+j.val) = true ↔ G.Adj i j

def Covered (n tab size : ℕ) : Prop :=
  ∀ G : Graph n, ¬ Six G → ∃ (H : Graph n) (i : ℕ), Rel G H ∧ i < size ∧ Enc H (entry tab i)

theorem initial (t : ℕ) : Covered 0 t 1 := by
  intro G _
  exact ⟨G,0,⟨Equiv.refl _, false, rfl⟩, by decide, fun i => Fin.elim0 i⟩


variable {G : Graph n} {a h : ℕ}

theorem Enc.permute (e : Enc G a) (hn : n ≤ 8) {p : Equiv.Perm (Fin n)}
    (hp : ∀ i, (p i).val = name h i.val) : Enc (G.comap p) (Search.permute a h) := by
  intro i j
  rw [permute_bit _ _ _ _ (by omega) (by omega), ← hp, ← hp, e]
  rfl

theorem Enc.trim (e : Enc G a) (hn : n ≤ 8) : Enc G (Nat.land a (square n)) := by
  intro i j
  rw [bit_and, Bool.and_eq_true, e]
  exact and_iff_left ((square_bit ⟨n,by omega⟩ ⟨i.val,by omega⟩ ⟨j.val,by omega⟩).mpr
    ⟨i.isLt, j.isLt⟩)

theorem Enc.flip (e : Enc G a) (hn : n ≤ 8) : Enc Gᶜ (Search.flip a) := by
  intro i j
  have off : (0x7fbfdfeff7fbfdfe : ℕ).testBit (8*i.val+j.val) = true ↔ i ≠ j := by
    simpa [ne_eq, Fin.ext_iff] using off_bit ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  rw [Search.flip, bit_xor, SimpleGraph.compl_adj]
  by_cases he : i = j
  · subst j
    have hc := e i i
    simp at hc off
    simp [hc,off]
  · rw [off.mpr he]
    simp [he, ← e i j]

private theorem pop8 (x : Fin 256) :
    pop x = (univ.filter fun j : Fin 8 => x.val.testBit j = true).card := by
  revert x
  decide +kernel

private theorem pop6 (x : Fin 256) :
    pop (Nat.land x 63) = (univ.filter fun j : Fin 6 => x.val.testBit j = true).card := by
  revert x
  decide +kernel

theorem Enc.degree {G : Graph 8} (e : Enc G a) (i : Fin 8) :
    pop (row a i) = deg G i := by
  have t := pop8 ⟨row a i, get_lt a 8 i⟩
  refine t.trans (congrArg Finset.card (filter_congr ?_))
  intro j _
  change (row a i).testBit j = true ↔ _
  rw [row,get_bit,e]
  exact and_iff_right j.isLt

theorem Enc.six (e : Enc G a) (hn : 6 ≤ n) (ha : firstSix a = true) : Six G := by
  let f : Fin 6 ↪ Fin n := Fin.castLEEmb hn
  refine ⟨f,pop (Nat.land (row a 0) 63),fun i => ?_⟩
  have t := allN_spec (fun i => Nat.beq (pop (Nat.land (row a i) 63)) (pop (Nat.land (row a 0) 63))) 6 ha i i.isLt
  rw [Nat.beq_eq] at t
  rw [← t]
  symm
  have u := pop6 ⟨row a i, get_lt a 8 i⟩
  refine u.trans (congrArg Finset.card (filter_congr ?_))
  intro j _
  change (row a i).testBit j = true ↔ _
  rw [row,get_bit]
  exact (and_iff_right (by omega : j.val < 8)).trans (e (f i) (f j))

theorem accept_spec (hn : n ≤ 8) (e : Enc G a) (test : accept n tab size a h = true)
    (no : ¬ Six G) :
    ∃ (H : Graph n) (i : ℕ), Rel G H ∧ i < size ∧ Enc H (entry tab i) := by
  simp only [accept,Bool.and_eq_true,Nat.beq_eq] at test
  obtain ⟨p,hp⟩ := names_surj test.1
  have eq := e.permute hn hp
  have check := test.2
  cases t : Nat.beq (Nat.shiftRight h 25) size
  · rw [t,Bool.cond_false,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at check
    refine ⟨_,_,⟨p,Nat.beq (get h 1 24) 1,rfl⟩,check.1,?_⟩
    rw [check.2]
    cases Nat.beq (get h 1 24) 1
    · exact eq.trim hn
    · exact (eq.flip hn).trim hn
  · rw [t,Bool.cond_true,Bool.and_eq_true,Nat.ble_eq] at check
    exact (no ((eq.six check.1 check.2).map p.toEmbedding)).elim

theorem Enc.extend {G : Graph (n+1)} (e : Enc (dropLast G) a) (hn : n < 8) :
    ∃ x, x < 2^n ∧ Enc G (Search.extend n a x) := by
  obtain ⟨x,hx,h⟩ := realize n (fun j => G.Adj (Fin.last n) j.castSucc)
  refine ⟨x,hx,fun i j => ?_⟩
  rw [extend_bit hn hx (by omega) (by omega)]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [Nat.testBit_lt_two_pow hx]
  · rename_i j
    simp [j.isLt, Nat.ne_of_lt j.isLt, h]
  · rename_i i
    simpa [i.isLt,Nat.ne_of_lt i.isLt,h] using
      (show G.Adj (Fin.last n) i.castSucc ↔ G.Adj i.castSucc (Fin.last n) from
        ⟨fun h => h.symm, fun h => h.symm⟩)
  · rename_i i j
    simp [i.isLt, j.isLt, Nat.ne_of_lt i.isLt, Nat.ne_of_lt j.isLt]
    exact e i j

theorem Enc.keep {G : Graph (n+1)} (e : Enc G a)
    (best : ∀ i, rank (deg G (Fin.last n)) ≤ rank (deg G i)) :
    keep n a = true := by
  by_cases hn : n = 7
  · subst n
    rw [keep, show Nat.beq 7 7 = true by decide, Bool.cond_true]
    suffices ∀ (f : ℕ → Bool) (k : ℕ), (∀ i, i < k → f i = true) → allN f k = true by
      apply this
      intro i hi
      have t := best ⟨i,by omega⟩
      rw [← e.degree, ← e.degree] at t
      exact Nat.ble_eq.mpr t
    intro f k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro h
      rw [allN, Bool.and_eq_true]
      exact ⟨h k (by omega), ih (fun i hi => h i (by omega))⟩
  · have he : Nat.beq n 7 = false := by simp [← Bool.not_eq_true,Nat.beq_eq,hn]
    rw [Search.keep,he,Bool.cond_false]

private theorem rank_eq {d e : ℕ} (h : d = e ∨ d+e = 7) : rank d = rank e := by
  rcases h with rfl | h
  · rfl
  · have r (x : ℕ) : rank x = min x (7-x) := by
      by_cases hx : x ≤ 3
      · rw [rank,Nat.ble_eq.mpr hx,Bool.cond_true,min_eq_left (by omega)]
      · have hb : Nat.ble x 3 = false := by simp [← Bool.not_eq_true,Nat.ble_eq,hx]
        rw [rank,hb,Bool.cond_false,min_eq_right (by omega)]
        rfl
    rw [r,r,show 7-e=d by omega,show 7-d=e by omega,min_comm]

/-- At the final step choose a vertex minimizing min(d,7-d) and move it
to the end. Sorting the prefix and possibly complementing the entire graph
does not invalidate the choice. At smaller orders we accept every row. -/
theorem Covered.step (hn : n < 8) (old : Covered n prev len)
    (ok : Passed n prev len tab size 0) : Covered (n+1) tab size := by
  intro G no
  obtain ⟨v,_,hv⟩ := exists_min_image univ (fun i => rank (deg G i))
    ⟨Fin.last n,mem_univ _⟩
  let q := Equiv.swap (Fin.last n) v
  let F := G.comap q
  have r : Rel G F := ⟨q,false,rfl⟩
  have hno : ¬ Six (dropLast F) := fun h =>
    no (r.six (Six.map Fin.castSuccEmb h))
  obtain ⟨A,i,ra,hi,ea⟩ := old _ hno
  obtain ⟨K,rk,hk,p,hl,hd⟩ := lift_dropLast F ra
  rw [← hk] at ea
  obtain ⟨x,hx,ex⟩ := ea.extend hn
  have keepK : keep n (extend n (entry prev i) x) = true := by
    by_cases h : n = 7
    · subst n
      apply ex.keep
      intro j
      rw [rank_eq (hd _),rank_eq (hd j),hl]
      unfold F
      rw [deg_perm,deg_perm,show q (Fin.last 7) = v by simp [q]]
      exact hv _ (mem_univ _)
    · have he : Nat.beq n 7 = false := by simp [← Bool.not_eq_true,Nat.beq_eq,h]
      rw [Search.keep,he,Bool.cond_false]
  obtain ⟨w,hw⟩ := ok i (by omega) hi x hx keepK
  obtain ⟨H,j,rh,hj,ej⟩ := accept_spec hn ex hw (fun s => no (r.six (rk.six s)))
  exact ⟨H,j,(r.trans rk).trans rh,hj,ej⟩

/-- Exhaustive coverage, *not* uniqueness. Every simple graph on eight
vertices avoiding a regular induced six appears, up to a permutation and
possible complementation, at one of the 5240 indices. -/
theorem covers : Covered 8 t8 5240 := by
  have c0 := initial t0
  have c1 := Covered.step (by decide : 0 < 8) c0 layer0
  have c2 := Covered.step (by decide : 1 < 8) c1 layer1
  have c3 := Covered.step (by decide : 2 < 8) c2 layer2
  have c4 := Covered.step (by decide : 3 < 8) c3 layer3
  have c5 := Covered.step (by decide : 4 < 8) c4 layer4
  have c6 := Covered.step (by decide : 5 < 8) c5 layer5
  have c7 := Covered.step (by decide : 6 < 8) c6 layer6
  have c8 := Covered.step (by decide : 7 < 8) c7 layer7
  exact c8

/-- It suffices to check a symmetric family with complement-invariant
score on these 5240 concrete windows. -/
theorem of_windows {I V : Type*} [Fintype I] [Fintype V] (f : Forms I)
    (hf : Symmetric f)
    (hc : ∀ H : Graph 8, points f Hᶜ univ = points f H univ)
    (test : ∀ i < 5240, ∀ H : Graph 8, Enc H (entry t8 i) → points f H univ < 0)
    (G : SimpleGraph V) (n : Fintype.card V = 47) : Conclusion G := by
  apply of_local f hf _ G n
  intro H hh
  by_contra no
  obtain ⟨K,i,⟨p,c,rfl⟩,hi,e⟩ := covers H no
  have h := test i hi _ e
  have a : univ.map p.toEmbedding = univ := by
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_map.mpr
      ⟨p.symm x,mem_univ _,p.apply_symm_apply x⟩⟩
  have b : points f (H.comap p) univ = points f H univ :=
    (points_map hf H p.toEmbedding univ).symm.trans (congrArg (points f H) a)
  cases c <;> simp [opt,hc,b,not_lt_of_ge hh] at h

end
end DysonSix.Search
