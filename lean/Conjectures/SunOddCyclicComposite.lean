import Conjectures.SunEvenPrimeCycles

/-!
# Sun 21.130 for every subset of an odd cyclic group

The weave dichotomy is used without a large-gap hypothesis. Periods of two
and four are handled by lifting cycles. In the other case two additional
prefix permutations force reduction to a single omission.
-/

open SunCyclicSums SunEvenPrime

namespace SunOddCyclic

section

variable {u : ℕ → ℤ} {F : ℤ} {t : ℕ}

set_option maxHeartbeats 3000000 in
/-- The two additional tests, one for each possible eighth increment. -/
private lemma eighth (b : Blocked u F t) (p : ∀ i, 0 < H u i)
    (ht : 8 ≤ t) (hf : F = S u t + H u 0)
    (h1 : H u 1 = H u 0)
    (h2 : H u 2 = H u 0)
    (h3 : H u 3 = 2 * H u 0)
    (h4 : H u 4 = H u 0)
    (h5 : H u 5 = H u 0)
    (h6 : H u 6 = H u 0)
    (h7 : H u 7 = 2 * H u 0)
    (h8 : H u 8 = H u 0 ∨ H u 8 = 2 * H u 0) : False := by
  have g := p 0
  have high : S u 8 < F := by
    have := (rise p).monotone ht
    omega
  rcases h8 with h8|h8
  · apply b 8 ht ([2,3,0,1,8,9,4,5,6,7,10].map u)
    refine ⟨(show List.Perm ([2,3,0,1,8,9,4,5,6,7,10] : List ℕ)
      (List.range 11) by decide).map u,rfl,rfl,?_,?_⟩
    · norm_num [List.nodup_cons, links, H] at g h1 h2 h3 h4 h5 h6 h7 h8 ⊢
      omega
    · intro z hz
      norm_num [links, S, H] at g high h1 h2 h3 h4 h5 h6 h7 h8 hz ⊢
      omega
  · apply b 8 ht ([2,1,0,5,4,7,8,9,6,3,10].map u)
    refine ⟨(show List.Perm ([2,1,0,5,4,7,8,9,6,3,10] : List ℕ)
      (List.range 11) by decide).map u,rfl,rfl,?_,?_⟩
    · norm_num [List.nodup_cons, links, H] at g h1 h2 h3 h4 h5 h6 h7 h8 ⊢
      omega
    · intro z hz
      norm_num [links, S, H] at g high h1 h2 h3 h4 h5 h6 h7 h8 hz ⊢
      omega

set_option maxHeartbeats 1500000 in
/-- A doubled gap before the large jump must be at position three. -/
private lemma narrow (b : Blocked u F t) (p : ∀ i, 0 < H u i) (ht : 1 ≤ t)
    (hf : F = S u t + H u 0) (last : H u t = 2 * H u 0)
    (binary : ∀ j ≤ t, H u j = H u 0 ∨ H u j = 2 * H u 0)
    (apart : ∀ j, j+2 ≤ t → H u j = 2 * H u 0 → H u (j+2) ≠ 2 * H u 0) :
    ∀ j < t, j ≠ 3 → H u j = H u 0 := by
  induction t using Nat.strong_induction_on generalizing u with
  | h t ih =>
    have g := p 0
    have sh := prefix_shape b p ht hf g (by omega)
    intro j jt ne
    by_cases small : j < 3
    · exact sh.first j jt small
    have tl : 5 ≤ t := by omega
    have h1 := sh.first 1 (by omega) (by omega)
    have h2 := sh.first 2 (by omega) (by omega)
    have h3 := binary 3 (by omega)
    have h4 : H u 4 = H u 0 := by
      by_contra ng
      have hh := test2541036 b p (by omega) hf h1 h2
      have a4 := binary 4 (by omega)
      have a3 : H u 3 = 2 * H u 0 := by omega
      have hh5 := test23016547 b p tl hf h1 h2 a3 (by omega)
      have a5 := binary 5 tl
      exact apart 3 tl a3 (by change H u 5 = 2 * H u 0; omega)
    let v := fun i => u (4+i)
    have hv (i : ℕ) : H v i = H u (4+i) := rfl
    have hv0 : H v 0 = H u 0 := h4
    have hs : S v (t-4) = S u t := by
      change S u (4+(t-4)) = _
      rw [show 4+(t-4)=t by omega]
    have sub : ∀ k < t-4, k ≠ 3 → H v k = H v 0 := by
      apply ih (t-4) (by omega) (shift p b tl (by omega) h1 h2 h4)
        (fun i => p (4+i)) (by omega)
      · rw [hv0,hs]; exact hf
      · rw [hv0,hv,show 4+(t-4)=t by omega,last]
      · intro k hk
        rw [hv0,hv]
        exact binary _ (by omega)
      · intro k hk
        rw [hv0,hv,hv,← Nat.add_assoc]
        exact apart _ (by omega)
    by_cases seven : j = 7
    · subst j
      have h5 : H u 5 = H u 0 := (sub 1 (by omega) (by omega)).trans hv0
      have h6 : H u 6 = H u 0 := (sub 2 (by omega) (by omega)).trans hv0
      rcases h3 with e|e
      · have := test2105438769 b p (by omega) hf h1 h2 e h4 h5 h6
        omega
      rcases binary 7 (by omega) with e7 | e7
      · exact e7
      exact (eighth b p jt hf h1 h2 e h4 h5 h6 e7 (binary 8 jt)).elim
    have h := (sub (j-4) (by omega) (by omega)).trans hv0
    rwa [hv,show 4+(j-4)=j by omega] at h

end

section

/-- Single deletion: Beals, Gallian, Headley & Jungreis, Thm 7.3.
One half walks by -2 modulo 2r (using representatives 1,...,2r),
then comes its negative modulo 2r+1. Index 2r repeats 0. -/
private def beals (r i : ℕ) : ℤ :=
  if i < r then
    (r : ℤ) - 2*i + (if 2*i < r then 0 else (2:ℤ)*r)
  else if i < 2*r then
    (r : ℤ) + 1 + 2*((i:ℤ)-r) - (if 2*(i-r) < r then 0 else (2:ℤ)*r)
  else r

private lemma beals_range {i r : ℕ} (hi : i < 2*r) :
    1 ≤ beals r i ∧ beals r i ≤ (2:ℤ)*r := by
  unfold beals
  split_ifs <;> omega

private lemma beals_inj {i j r : ℕ} (hi : i < 2*r) (hj : j < 2*r)
    (e : beals r i = beals r j) : i = j := by
  unfold beals at e
  split_ifs at e <;> omega

private def total (r i : ℕ) := beals r i + beals r (i+1)

private def residue (r i : ℕ) : ℤ :=
  if total r i < (2:ℤ)*r+1 then total r i else total r i - ((2:ℤ)*r+1)

private lemma residue_bound {r i : ℕ} (hr : 2 ≤ r) (hi : i < 2*r) :
    0 ≤ residue r i ∧ residue r i < ((2*r+1:ℕ) : ℤ) := by
  have bi := beals_range hi
  have bj : 1 ≤ beals r (i+1) ∧ beals r (i+1) ≤ (2:ℤ)*r := by
    by_cases h : i+1 < 2*r
    · exact beals_range h
    · unfold beals; split_ifs <;> omega
  unfold residue total
  split <;> omega

set_option maxHeartbeats 2500000 in
private lemma residue_inj {r i j : ℕ} (hr : 2 ≤ r) (hi : i < 2*r) (hj : j < 2*r)
    (e : residue r i = residue r j) : i = j := by
  have shape (k : ℕ) (hk : k < 2*r) :
      (k+1 < r ∧ 2*k+2 < r ∧ residue r k = (2:ℤ)*r - 2 - 4*k) ∨
      (k+1 < r ∧ 2*k < r ∧ r ≤ 2*k+2 ∧
        residue r k = (if 2*k+2 = r then 1 else (2:ℤ)*r)) ∨
      (k+1 < r ∧ r ≤ 2*k ∧ residue r k = (4:ℤ)*r - 3 - 4*k) ∨
      (k+1 = r ∧ residue r k = 2) ∨
      (r ≤ k ∧ k+1 < 2*r ∧ 2*k+2 < 3*r ∧ residue r k = (3:ℤ) + 4*((k:ℤ)-r)) ∨
      (r ≤ k ∧ k+1 < 2*r ∧ 2*k < 3*r ∧ 3*r ≤ 2*k+2 ∧
        residue r k = (if 2*k+2 = 3*r then (2:ℤ)*r else 1)) ∨
      (r ≤ k ∧ k+1 < 2*r ∧ 3*r ≤ 2*k ∧ residue r k = (4:ℤ) + 4*k - 6*r) ∨
      (k+1 = 2*r ∧ residue r k = (2:ℤ)*r-1) := by
    have repr (x : ℕ) :
        (x < r ∧ 2*x < r ∧ beals r x = (r:ℤ)-2*x) ∨
        (x < r ∧ r ≤ 2*x ∧ beals r x = (3:ℤ)*r-2*x) ∨
        (r ≤ x ∧ x < 2*r ∧ 2*x < 3*r ∧ beals r x = (2:ℤ)*x+1-r) ∨
        (r ≤ x ∧ x < 2*r ∧ 3*r ≤ 2*x ∧ beals r x = (2:ℤ)*x+1-3*r) ∨
        (2*r ≤ x ∧ beals r x = r) := by
      unfold beals
      split_ifs <;> omega
    have a := repr k
    have b := repr (k+1)
    rcases lt_trichotomy (k+1) r with h|h|h
    · by_cases s : 2*k+2 < r
      · exact Or.inl ⟨h,s,by unfold residue total; omega⟩
      by_cases t : 2*k < r
      · exact Or.inr (.inl ⟨h,t,by omega,by unfold residue total; omega⟩)
      exact Or.inr (.inr (.inl ⟨h,by omega,by unfold residue total; omega⟩))
    · exact Or.inr (.inr (.inr (.inl ⟨h,by unfold residue total; omega⟩)))
    right; right; right; right
    by_cases q : k+1 = 2*r
    · exact Or.inr (.inr (.inr ⟨q,by unfold residue total; omega⟩))
    by_cases s : 2*k+2 < 3*r
    · exact Or.inl ⟨by omega,by omega,s,by unfold residue total; omega⟩
    by_cases t : 2*k < 3*r
    · exact Or.inr (.inl ⟨by omega,by omega,t,by omega,by unfold residue total; omega⟩)
    exact Or.inr (.inr (.inl ⟨by omega,by omega,by omega,by unfold residue total; omega⟩))
  have a := shape i hi
  have b := shape j hj
  rcases a with a|a|a|a|a|a|a|a <;> rcases b with b|b|b|b|b|b|b|b <;> omega

private lemma beals_edges {r i j : ℕ} (hr : 2 ≤ r) (hi : i < 2*r) (hj : j < 2*r)
    (e : (beals r i : ZMod (2*r+1)) + beals r (i+1) =
      (beals r j : ZMod (2*r+1)) + beals r (j+1)) : i = j := by
  have eq (k : ℕ) : (residue r k : ZMod (2*r+1)) = (beals r k : ZMod (2*r+1)) + beals r (k+1) := by
    have hz : (((2:ℤ)*r+1 : ℤ) : ZMod (2*r+1)) = 0 := by
      exact_mod_cast ZMod.natCast_self (2*r+1)
    unfold residue
    split <;> simp only [Int.cast_sub,hz,sub_zero,total,Int.cast_add]
  apply residue_inj hr hi hj
  apply short_inj (p := 2*r+1) (residue_bound hr hi).1 (by simpa using (residue_bound hr hi).2)
    (residue_bound hr hj).1 (by simpa using (residue_bound hr hj).2)
  rw [eq,eq,e]

end

section

variable {p n r : ℕ} {a : ℕ → ℤ} {A : Finset (ZMod p)}

private lemma half {m : ℕ} (odd : Odd (m : ℤ)) :
    ∃ k : ℕ, (k : ZMod m)*2 = 1 := by
  obtain ⟨z,h⟩ := odd
  let k := (z+1).toNat
  have eq : k*2 = m+1 := by unfold k; omega
  have := congrArg (fun x : ℕ => (x : ZMod m)) eq
  exact ⟨k,by simpa using this⟩

private lemma cancel_two {m : ℕ} (odd : Odd (m : ℤ)) {x y : ZMod m}
    (h : 2*x = 2*y) : x = y := by
  obtain ⟨k,e⟩ := half odd
  have := congrArg (fun u : ZMod m => (k : ZMod m) * u) h
  simpa only [← mul_assoc, e, one_mul] using this

/-- A period of d in the circular gaps gives d complete classes modulo b. -/
private structure Blocks (A : Finset (ZMod p)) (d l b : ℕ) (x : ℕ → ZMod p)
    (f : ZMod p →+* ZMod b) : Prop where
  odd : Odd (p : ℤ)
  baseOdd : Odd (b : ℤ)
  size : 2 < A.card
  card : A.card = l*d
  modEq : p = l*b
  basePos : 0 < b
  ker : f b = 0
  sep : ∀ i < d, ∀ j < d, f (x i) = f (x j) → i = j
  mem : ∀ i < d, ∀ k < l, x i + k*(b : ZMod p) ∈ A

variable {d l b : ℕ} {x : ℕ → ZMod p} {f : ZMod p →+* ZMod b}

private lemma blocks (q : OddFrame p n r a) (card : A.card = n)
    (base : ∀ i < n, (a i : ZMod p) ∈ A)
    (hd : 0 < d) (nl : n = l*d) (period : ∀ i, gap a (i+d) = gap a i) :
    ∃ b x f, Blocks A d l b x f := by
  have size := q.size
  have nn := q.half
  let b := (a d-a 0).toNat
  have h := q.inc hd
  have bp : 0 < b := by unfold b; omega
  have be : (b : ℤ) = a d - a 0 := by unfold b; omega
  have step (i : ℕ) : a (i+d) = a i + b := by
    induction i with
    | zero => simp; omega
    | succ i ih =>
      have e := period i
      unfold gap at e
      rw [show i.succ+d=i+d+1 by omega]
      omega
  have shift (i k : ℕ) : a (i+k*d) = a i + (k:ℤ)*b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,step,ih]
      push_cast; ring
  have pb : p = l*b := by
    have e := shift 0 l
    rw [← nl,q.roll] at e
    have z : (p : ℤ) = (l:ℤ)*b := by omega
    exact_mod_cast z
  have dvd : b ∣ p := ⟨l,by rw [mul_comm,pb]⟩
  let f := ZMod.castHom dvd (ZMod b)
  have po : Odd p := by
    obtain ⟨t,ht⟩ := q.odd
    rw [Nat.odd_iff]; omega
  have bo : Odd (b : ℤ) := by
    obtain ⟨t,ht⟩ := po.of_dvd_nat dvd
    exact ⟨t,by omega⟩
  refine ⟨b,fun i => (a i : ZMod p),f,q.odd,bo,by omega,card.trans nl,pb,bp,
    by rw [map_natCast,ZMod.natCast_self],?_,?_⟩
  · intro i hi j hj e
    rw [map_intCast,map_intCast] at e
    apply q.inc.injective
    have := q.inc hi; have := q.inc hj
    exact short_inj (q.inc.monotone (Nat.zero_le i)) (by omega)
      (q.inc.monotone (Nat.zero_le j)) (by omega) e
  · intro i hi k hk
    have bd : i+k*d < n := by
      have := Nat.mul_le_mul_right d hk
      rw [Nat.succ_mul] at this
      omega
    simpa only [shift,Int.cast_add,Int.cast_mul,Int.cast_natCast] using base _ bd

namespace Blocks

variable (q : Blocks A d l b x f)
include q

private lemma uq {u v : ℕ} (hu : u < l) (hv : v < l)
    (e : u*(b : ZMod p) = v*(b : ZMod p)) : u = v := by
  have ub := Nat.mul_lt_mul_of_pos_right hu q.basePos
  have vb := Nat.mul_lt_mul_of_pos_right hv q.basePos
  rw [← q.modEq] at ub vb
  have h : ((↑(u*b) : ℤ) : ZMod p) = ((↑(v*b) : ℤ) : ZMod p) := by simpa using e
  have eq : ((u*b : ℕ) : ℤ) = (v*b : ℕ) :=
    short_inj (d := 0) (by omega) (by omega) (by omega) (by omega) h
  exact Nat.eq_of_mul_eq_mul_right q.basePos (Int.ofNat_inj.mp eq)

end Blocks

set_option maxHeartbeats 1600000 in
/-- Run through the two classes with opposite steps. -/
private lemma two_classes (q : Blocks A 2 l b x f) : HasCycle A := by
  have card : A.card = 2*l := q.card.trans (Nat.mul_comm _ _)
  have size := q.size
  have ll : 1 < l := by omega
  let X := x 0
  let Y := x 1
  let B : ZMod p := b
  have zero : f B = 0 := q.ker
  have ne : f X ≠ f Y := fun e => (by have := q.sep 0 (by decide) 1 (by decide) e; omega)
  let v (i : ℕ) := if i < l then X + i*B else
    if i < 2*l then Y + (↑(2*l-1-i) : ZMod p)*B else X
  have mem (i : ℕ) (hi : i < 2*l) : v i ∈ A := by
    unfold v
    rw [ite_eq_left hi]
    split
    · exact q.mem 0 (by decide) i (by omega)
    · exact q.mem 1 (by decide) _ (by omega)
  have inj (i : ℕ) (hi : i < 2*l) (j : ℕ) (hj : j < 2*l) (e : v i = v j) : i = j := by
    unfold v at e
    rw [ite_eq_left hi,ite_eq_left hj] at e
    split at e <;> split at e
    · exact q.uq (by omega) (by omega) (add_left_cancel e)
    · exact (ne (by simpa only [map_add,map_mul,zero,mul_zero,add_zero] using congrArg f e)).elim
    · exact (ne (by simpa only [map_add,map_mul,zero,mul_zero,add_zero] using congrArg f e.symm)).elim
    · have h := q.uq (u := 2*l-1-i) (v := 2*l-1-j) (by omega) (by omega) (add_left_cancel e)
      omega
  have form (i : ℕ) (hi : i < 2*l) :
      (i+1 < l ∧ v i + v (i+1) = X+X+B+2*((i:ZMod p)*B)) ∨
      (i+1 = l ∧ v i + v (i+1) = X+Y+2*((↑(l-1):ZMod p)*B)) ∨
      (l ≤ i ∧ i+1 < 2*l ∧ v i + v (i+1) = Y+Y+B+2*((↑(2*l-2-i):ZMod p)*B)) ∨
      (i+1 = 2*l ∧ v i + v (i+1) = X+Y) := by
    unfold v
    rcases lt_trichotomy (i+1) l with h|h|h
    · left
      refine ⟨h,?_⟩
      rw [ite_eq_left (show i < l by omega),ite_eq_left h,Nat.cast_succ]; ring
    · right; left
      refine ⟨h,?_⟩
      rw [ite_eq_left (show i < l by omega),ite_eq_right (not_lt.mpr h.ge),
        ite_eq_left (show i+1 < 2*l by omega),show 2*l-1-(i+1)=l-1 by omega,
        show i=l-1 by omega]; ring
    rw [ite_eq_right (show ¬i < l by omega),ite_eq_left hi,ite_eq_right (not_lt.mpr h.le)]
    by_cases h' : i+1 < 2*l
    · right; right; left
      refine ⟨by omega,h',?_⟩
      rw [ite_eq_left h',show 2*l-1-(i+1)=2*l-2-i by omega,
        show 2*l-1-i=2*l-2-i+1 by omega,Nat.cast_succ]; ring
    · right; right; right
      refine ⟨by omega,?_⟩
      rw [ite_eq_right h',show 2*l-1-i=0 by omega]; simp [add_comm]
  have edges (i : ℕ) (hi : i < 2*l) (j : ℕ) (hj : j < 2*l)
      (e : v i + v (i+1) = v j + v (j+1)) : i = j := by
    have d1 : f X + f X ≠ f X + f Y := fun h => ne (add_left_cancel h)
    have d2 : f Y + f Y ≠ f X + f Y := fun h => ne (add_right_cancel h.symm)
    have d3 : f X + f X ≠ f Y + f Y :=
      fun h => ne (cancel_two q.baseOdd (by simpa only [two_mul] using h))
    have endNe : 2*((↑(l-1):ZMod p)*B) ≠ 0 := by
      intro h
      have hh := cancel_two q.odd (x := (↑(l-1):ZMod p)*B)
        (y := (↑(0:ℕ):ZMod p)*B) (by simpa using h)
      have := q.uq (u := l-1) (v := 0) (by omega) (by omega) hh
      omega
    rcases form i hi with ⟨u,ei⟩|⟨u,ei⟩|⟨u,h,ei⟩|⟨u,ei⟩ <;>
      rcases form j hj with ⟨w,ej⟩|⟨w,ej⟩|⟨w,k,ej⟩|⟨w,ej⟩ <;>
      rw [ei,ej] at e
    all_goals try omega
    all_goals
      have he := congrArg f e
      simp only [map_add,map_mul,zero,mul_zero,add_zero] at he
    all_goals try exact (d1 he).elim
    all_goals try exact (d1 he.symm).elim
    all_goals try exact (d2 he).elim
    all_goals try exact (d2 he.symm).elim
    all_goals try exact (d3 he).elim
    all_goals try exact (d3 he.symm).elim
    · exact q.uq (by omega) (by omega) (cancel_two q.odd (add_left_cancel e))
    · exact (endNe (add_left_cancel (e.trans (add_zero _).symm))).elim
    · have := q.uq (u := 2*l-2-i) (v := 2*l-2-j) (by omega) (by omega)
        (cancel_two q.odd (add_left_cancel e))
      omega
    · exact (endNe (add_left_cancel (e.symm.trans (add_zero _).symm))).elim
  unfold HasCycle
  rw [card]
  exact ⟨by omega,v,SunEvenPrime.enumerate card v mem inj,
    by simp [v,show 0 < l by omega,show ¬2*l < l by omega],
    fun i hi j hj => edges i hi j hj⟩

/-- Among the three pair partitions, at most one is balanced.
Use that partition for the diagonals. -/
private lemma four_order (z : ℕ → ZMod b) (odd : Odd (b : ℤ))
    (inj : ∀ i < 4, ∀ j < 4, z i = z j → i = j) :
    ∃ o : ℕ → ℕ, (∀ i < 4, o i < 4) ∧
      (∀ i < 4, ∀ j < 4, o i = o j → i = j) ∧
      (∀ i < 4, ∀ j < 4,
        z (o i) + z (o ((i+1)%4)) = z (o j) + z (o ((j+1)%4)) → i = j) := by
  have pick : ∃ o : ℕ → ℕ, (∀ i < 4, o i < 4) ∧
      (∀ i < 4, ∀ j < 4, o i = o j → i = j) ∧
      z (o 0) + z (o 1) ≠ z (o 2) + z (o 3) ∧
      z (o 1) + z (o 2) ≠ z (o 3) + z (o 0) := by
    have ne (i j : ℕ) (hi : i < 4) (hj : j < 4) (h : i ≠ j) :
        2*z i ≠ 2*z j := fun e => h (inj i hi j hj (cancel_two odd e))
    by_cases h : z 0 + z 1 = z 2 + z 3
    · let o (i : ℕ) := if i=1 then 2 else if i=2 then 1 else i
      refine ⟨o,?_,?_,?_,?_⟩
      · intro i hi; unfold o; split_ifs <;> omega
      · intro i hi j hj; unfold o; split_ifs <;> omega
      · change z 0 + z 2 ≠ z 1 + z 3
        intro e
        apply ne 0 3 (by decide) (by decide) (by decide); linear_combination h + e
      · change z 2 + z 1 ≠ z 3 + z 0
        intro e
        apply ne 1 3 (by decide) (by decide) (by decide); linear_combination h + e
    by_cases e : z 1 + z 2 = z 3 + z 0
    · let o (i : ℕ) := if i=2 then 3 else if i=3 then 2 else i
      refine ⟨o,?_,?_,?_,?_⟩
      · intro i hi; unfold o; split_ifs <;> omega
      · intro i hi j hj; unfold o; split_ifs <;> omega
      · change z 0 + z 1 ≠ z 3 + z 2
        rwa [add_comm (z 3)]
      · change z 1 + z 3 ≠ z 2 + z 0
        intro k
        apply ne 1 0 (by decide) (by decide) (by decide); linear_combination e + k
    exact ⟨id,fun _ i => i,fun _ _ _ _ k => k,h,e⟩
  obtain ⟨o,bd,io,h,e⟩ := pick
  refine ⟨o,bd,io,?_⟩
  have a : z (o 0) ≠ z (o 2) := fun eq => by
    have := io 0 (by decide) 2 (by decide) (inj _ (bd _ (by decide)) _ (bd _ (by decide)) eq)
    omega
  have c : z (o 1) ≠ z (o 3) := fun eq => by
    have := io 1 (by decide) 3 (by decide) (inj _ (bd _ (by decide)) _ (bd _ (by decide)) eq)
    omega
  intro i hi j hj eq
  interval_cases i <;> interval_cases j <;> norm_num at eq ⊢
  all_goals first
    | exact h eq
    | exact h eq.symm
    | exact e eq
    | exact e eq.symm
    | apply a; linear_combination eq
    | apply a; linear_combination -eq
    | apply c; linear_combination eq
    | apply c; linear_combination -eq

set_option maxHeartbeats 800000 in
private lemma four_classes (q : Blocks A 4 l b x f) : HasCycle A := by
  obtain ⟨o,bd,io,sums⟩ := four_order (fun i => f (x i)) q.baseOdd q.sep
  have card : A.card = 4*l := q.card.trans (Nat.mul_comm _ _)
  let v (i : ℕ) := x (o (i%4)) + (↑(i/4) : ZMod p)*b
  have fv (i : ℕ) : f (v i) = f (x (o (i%4))) := by
    simp only [v,map_add,map_mul,q.ker,mul_zero,add_zero]
  have next (i : ℕ) : v (i+1) =
      x (o ((i%4+1)%4)) + (↑(i/4) : ZMod p)*b +
      (if i%4 = 3 then (b : ZMod p) else 0) := by
    unfold v
    rw [show (i+1)%4 = (i%4+1)%4 by omega]
    split
    · rw [show (i+1)/4=i/4+1 by omega,Nat.cast_succ]; ring
    · rw [show (i+1)/4=i/4 by omega,add_zero]
  have mem (i : ℕ) (hi : i < 4*l) : v i ∈ A :=
    q.mem _ (bd _ (by omega)) _ (by omega)
  have inj (i : ℕ) (hi : i < 4*l) (j : ℕ) (hj : j < 4*l) (e : v i = v j) : i = j := by
    have he := congrArg f e
    rw [fv,fv] at he
    have ij : i%4 = j%4 :=
      io _ (by omega) _ (by omega) (q.sep _ (bd _ (by omega)) _ (bd _ (by omega)) he)
    unfold v at e
    rw [ij] at e
    have := q.uq (u := i/4) (v := j/4) (by omega) (by omega) (add_left_cancel e)
    omega
  have edges (i : ℕ) (hi : i < 4*l) (j : ℕ) (hj : j < 4*l)
      (e : v i + v (i+1) = v j + v (j+1)) : i = j := by
    have he := congrArg f e
    simp only [map_add,fv,show (i+1)%4=(i%4+1)%4 by omega,
      show (j+1)%4=(j%4+1)%4 by omega] at he
    have ij : i%4=j%4 := sums _ (by omega) _ (by omega) he
    rw [next,next] at e
    unfold v at e
    rw [ij] at e
    have := q.uq (u := i/4) (v := j/4) (by omega) (by omega)
      (cancel_two q.odd (by linear_combination e))
    omega
  have last : v (4*l) = v 0 := by
    have endEq : (l : ZMod p)*b = 0 := by
      rw [← Nat.cast_mul,← q.modEq,ZMod.natCast_self]
    simp only [v,show 4*l%4=0 by omega,show 4*l/4=l by omega,endEq]
    simp
  unfold HasCycle
  rw [card]
  exact ⟨card ▸ q.size,v,SunEvenPrime.enumerate card v mem inj,last,fun i hi j hj => edges i hi j hj⟩

private lemma periodic (q : OddFrame p n r a) (card : A.card = n)
    (base : ∀ i < n, (a i : ZMod p) ∈ A)
    (period : ∀ i, gap a (i + idx r (r-1)) = gap a i) : HasCycle A := by
  have hn := q.half; have hr := q.size
  let k := idx r (r-1)
  have step (i : ℕ) : gap a (i+k+k+k+k) = gap a i := by
    unfold k
    rw [period,period,period,period]
  by_cases par : r%2 = 0
  · have four (i : ℕ) : gap a (i+4) = gap a i := by
      have h := step (i+4)
      rw [show i+4+k+k+k+k=i+n+n+n by unfold k idx; split <;> omega,
        q.gap_roll,q.gap_roll,q.gap_roll] at h
      exact h.symm
    obtain ⟨b,x,f,z⟩ := blocks (l := n/4) q card base (by decide) (by omega) four
    exact four_classes z
  · have two (i : ℕ) : gap a (i+2) = gap a i := by
      have h := step (i+2)
      rw [show i+2+k+k+k+k=i+n by unfold k idx; split <;> omega,q.gap_roll] at h
      exact h.symm
    obtain ⟨b,x,f,z⟩ := blocks (l := r) q card base (by decide) (by omega) two
    exact two_classes z

end

section

variable {p n r : ℕ} {a : ℕ → ℤ} {A : Finset (ZMod p)} {g : ℤ}

/-- Coordinate-free information extracted from gaps of lengths g and 2g. -/
private structure Grid (A : Finset (ZMod p)) (g : ℤ) : Prop where
  pos : 0 < g
  pair : ∃ z : ℤ, (z : ZMod p) ∈ A ∧ ((z+g : ℤ) : ZMod p) ∈ A
  common : ∀ z w : ℤ, (z : ZMod p) ∈ A → (w : ZMod p) ∈ A → g ∣ w-z
  step : ∀ x ∈ A, x + (g : ZMod p) ∈ A ∨ x + 2*(g : ZMod p) ∈ A

/-- Sorted enumeration started at the first vertex of a step-one cut. -/
private structure Line (A : Finset (ZMod p)) (n : ℕ) (g : ℤ) (a : ℕ → ℤ) : Prop where
  pos : 0 < g
  len : 0 < n
  card : A.card = n
  inc : StrictMono a
  roll : ∀ i, a (i+n) = a i + p
  mem : ∀ i, (a i : ZMod p) ∈ A
  first : gap a 0 = g
  gaps : ∀ i, gap a i = g ∨ gap a i = 2*g

private lemma line (q : OddFrame p n r a) (card : A.card = n)
    (base : ∀ i < n, (a i : ZMod p) ∈ A)
    {i t : ℕ} (h : Pinch (cut a r i) n t) :
    Line A n (H (cut a r i) 0) (fun k => a (i+k)) := by
  have hn := q.half; have hr := q.size
  have all (j : ℕ) : (a j : ZMod p) ∈ A := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j < n
      · exact base j hj
      rw [← show j-n+n=j by omega,q.roll]
      simpa using ih _ (by omega : j-n < j)
  refine ⟨q.cut_pos i 0,by omega,card,
    fun j k hjk => q.inc (show i+j < i+k by omega),?_,fun j => all _,?_,?_⟩
  · intro j; rw [← Nat.add_assoc,q.roll]
  · rw [h_cut]; rfl
  · intro j
    have e : gap (fun k => a (i+k)) j = gap a (i+j) := by
      simp only [gap,Nat.add_assoc]
    rw [e]
    have per : Function.Periodic (fun k => gap a (i+k)) n :=
      fun k => by simpa only [Nat.add_assoc] using q.gap_roll (i+k)
    have z : gap a (i+j%n) = gap a (i+j) := per.map_mod_nat j
    rw [← z]
    obtain ⟨w,hw,eq⟩ : ∃ w < n, idx r w = j%n := by
      have := Nat.mod_lt j (show 0 < n by omega)
      by_cases sm : j%n < r
      · exact ⟨2*(j%n), by omega,by unfold idx; split <;> omega⟩
      · exact ⟨2*(j%n-r)+1, by omega,by unfold idx; split <;> omega⟩
    rw [← eq,← h_cut]
    exact h.binary w hw

namespace Line

variable (q : Line A n g a)
include q

private lemma enum (i : ℕ) : Set.BijOn (fun j => (a (i+j) : ZMod p))
    (Set.Iio n) (↑A : Set (ZMod p)) := by
  apply SunEvenPrime.enumerate q.card _ (fun j _ => q.mem _)
  intro j hj k hk e
  have bd (l : ℕ) (hl : l < n) : a i ≤ a (i+l) ∧ a (i+l) < a i + p :=
    ⟨q.inc.monotone (by omega),by rw [← q.roll]; exact q.inc (by omega)⟩
  have := short_inj (bd _ hj).1 (bd _ hj).2 (bd _ hk).1 (bd _ hk).2 e
  exact Nat.add_left_cancel (q.inc.injective this)

private lemma hole (i : ℕ) (big : gap a i = 2*g) :
    (a i : ZMod p) + (g : ZMod p) ∉ A := by
  intro mem
  obtain ⟨j,hj,e⟩ := (q.enum i).surjOn mem
  change j < n at hj
  change (a (i+j) : ZMod p) = (a i : ZMod p) + g at e
  rw [← Int.cast_add] at e
  have gp := q.pos
  have up : a (i+1) ≤ a i + p := by
    have := q.len
    rw [← q.roll]; exact q.inc.monotone (by omega)
  unfold gap at big
  have z := short_inj (d := a i) (q.inc.monotone (by omega))
    (by rw [← q.roll]; exact q.inc (by omega)) (by omega) (by omega) e
  by_cases h : j = 0
  · rw [h,Nat.add_zero] at z; omega
  have := q.inc.monotone (show i+1 ≤ i+j by omega)
  omega

private lemma grid : Grid A g := by
  have dv (j : ℕ) : g ∣ a j - a 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have d : g ∣ a (j+1) - a j := by
        change g ∣ gap a j
        rcases q.gaps j with e|e
        · exact ⟨1,by simpa using e⟩
        · exact ⟨2,by rw [mul_comm]; exact e⟩
      rw [show a (j+1)-a 0 = (a (j+1)-a j)+(a j-a 0) by omega]
      exact dvd_add d ih
  have dp : g ∣ (p : ℤ) := by
    have h := dv (0+n)
    rw [q.roll,add_sub_cancel_left] at h; exact h
  have all (z : ℤ) (hz : (z : ZMod p) ∈ A) : g ∣ z - a 0 := by
    obtain ⟨j,_,e⟩ := (q.enum 0).surjOn hz
    have d := dvd_trans dp ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp e)
    rw [show z-a 0=z-a (0+j)+(a (0+j)-a 0) by omega]
    exact dvd_add d (dv _)
  refine ⟨q.pos,⟨a 0,q.mem 0,?_⟩,?_,?_⟩
  · have e := q.first
    change a 1 - a 0 = g at e
    rw [show a 0+g=a 1 by omega]; exact q.mem _
  · intro z w hz hw
    rw [show w-z=(w-a 0)-(z-a 0) by omega]
    exact dvd_sub (all _ hw) (all _ hz)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := (q.enum 0).surjOn hx
    rcases q.gaps (0+j) with h|h
    · left
      unfold gap at h
      simpa only [show a (0+j+1) = a (0+j) + g by omega,Int.cast_add] using q.mem (0+j+1)
    · right
      unfold gap at h
      simpa only [show a (0+j+1) = a (0+j) + 2*g by omega,Int.cast_add,Int.cast_mul,
        Int.cast_ofNat] using q.mem (0+j+1)

end Line

private lemma pinched [NeZero p] (odd : Odd (p : ℤ)) (card : A.card = n)
    (hn : n = 2*r) (hr : 2 ≤ r) (bad : ¬ HasCycle A) :
    ∃ (a : ℕ → ℤ) (i t : ℕ), OddFrame p n r a ∧ (∀ j < n, (a j : ZMod p) ∈ A) ∧
      Pinch (cut a r i) n t := by
  subst hn
  have le : A.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ A
  have lt : 2*r < p := by obtain ⟨k,h⟩ := odd; omega
  obtain ⟨a,q,base,_⟩ := sorted_lifts A card hr lt odd (z := 0) (fun _ _ => Nat.zero_le _)
  rcases q.dichotomy (q.bad card base bad) with per|⟨i,t,h⟩
  · exact (bad (periodic q card base per)).elim
  exact ⟨a,i,t,q,base,h⟩

namespace Grid

private lemma near (q : Grid A g) (x : ZMod p) (hx : x ∈ A) (k : ℕ) :
    x + k*(g:ZMod p) ∈ A ∨ x + k*(g:ZMod p) + g ∈ A := by
  induction k with
  | zero => left; simpa
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    rcases ih with h|h
    · rw [add_assoc _ (g:ZMod p),← two_mul]
      exact q.step _ h
    · exact .inl h

/-- Invariant spacing unit under invertible changes of coordinates. -/
private lemma factor {B : Finset (ZMod p)} {d : ℤ}
    (q : Grid A g) (z : Grid B d) (k w : ℕ)
    (kw : (k : ZMod p)*w = 1) (map : ∀ x ∈ A, (k : ZMod p)*x ∈ B) :
    d ∣ g := by
  obtain ⟨x,hx,hy⟩ := q.pair
  have e : ((((k : ℤ) * x + k*g) : ℤ) : ZMod p) = (k:ZMod p)*((x+g : ℤ) : ZMod p) := by
    push_cast; ring
  have d1 := z.common ((k:ℤ)*x) ((k:ℤ)*x+k*g)
    (by simpa using map _ hx) (by rw [e]; exact map _ hy)
  rw [add_sub_cancel_left] at d1
  have d2 : d ∣ (p:ℤ) := by
    obtain ⟨u,hu,_⟩ := z.pair
    have := z.common u (u+p) hu (by simpa using hu)
    rwa [add_sub_cancel_left] at this
  have dp := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k:ℤ)*w-1) p).mp (by simp [kw])
  have d3 := dvd_mul_of_dvd_left (dvd_trans d2 dp) g
  have d4 := dvd_mul_of_dvd_left d1 (w:ℤ)
  rw [show g=(k*g)*w-((k:ℤ)*w-1)*g by ring]
  exact dvd_sub d4 d3

end Grid

private lemma rotateGrid [NeZero p] (odd : Odd (p : ℤ)) (card : A.card = n)
    (hn : n = 2*r) (hr : 2 ≤ r) (bad : ¬ HasCycle A)
    (q : Grid A g) (k w : ℕ) (kw : (k : ZMod p)*w = 1) :
    Grid (A.image (fun x => (k : ZMod p)*x)) g := by
  let f (z : ZMod p) := (k:ZMod p)*z
  let h (z : ZMod p) := (w:ZMod p)*z
  have inv (z : ZMod p) : h (f z) = z := by
    unfold h f
    rw [← mul_assoc,mul_comm (w:ZMod p),kw,one_mul]
  let B := A.image f
  have cb : B.card = A.card := Finset.card_image_of_injective A (Function.LeftInverse.injective inv)
  have map (z : ZMod p) (hz : z ∈ B) : h z ∈ A := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rwa [inv]
  have nb : ¬ HasCycle B := by
    intro hit
    unfold HasCycle at hit
    rw [cb] at hit
    obtain ⟨s,v,hv,hc,he⟩ := hit
    have inj : Function.Injective h := by
      have right (z : ZMod p) : f (h z) = z := by
        unfold h f
        rw [← mul_assoc,kw,one_mul]
      exact Function.LeftInverse.injective right
    apply bad
    refine ⟨s,h ∘ v,SunEvenPrime.enumerate rfl _
      (fun i hi => map _ (hv.mapsTo hi))
      (fun i hi j hj e => hv.injOn hi hj (inj e)),congrArg h hc,?_⟩
    intro i hi j hj e
    apply he hi hj
    apply inj
    simpa only [Function.comp_apply,h,mul_add] using e
  obtain ⟨a,i,t,hf,base,hp⟩ := pinched odd (cb.trans card) hn hr nb
  have z := (line hf (cb.trans card) base hp).grid
  have d1 := q.factor z k w kw (fun x hx => Finset.mem_image_of_mem f hx)
  have d2 := z.factor q w k ((mul_comm _ _).trans kw) map
  have eq := le_antisymm (Int.le_of_dvd q.pos d1) (Int.le_of_dvd z.pos d2)
  rwa [← eq]

/-- Holes at distance 2g or 4g would become consecutive after scaling. -/
private lemma forces [NeZero p] (odd : Odd (p : ℤ)) (card : A.card = n)
    (hn : n = 2*r) (hr : 2 ≤ r) (bad : ¬ HasCycle A) (q : Grid A g)
    {x : ZMod p} (hx : x ∈ A) (hole : x + (g:ZMod p) ∉ A) (w : ℕ)
    (hw : w = 2 ∨ w = 4) : x + g + (w:ZMod p)*g ∈ A := by
  obtain ⟨j,hj⟩ := half odd
  obtain ⟨k,kw⟩ : ∃ k : ℕ, (k : ZMod p)*w = 1 := by
    rcases hw with rfl|rfl
    · exact ⟨j,by simpa using hj⟩
    · refine ⟨j*j,?_⟩
      push_cast
      rw [show (j:ZMod p)*j*4 = ((j:ZMod p)*2)*((j:ZMod p)*2) by ring,hj,one_mul]
  let f (z : ZMod p) := (k:ZMod p)*z
  let B := A.image f
  have inject : Function.Injective f := by
    apply Function.LeftInverse.injective (g := fun z => (w:ZMod p)*z)
    intro z
    change (w:ZMod p)*((k:ZMod p)*z) = z
    rw [← mul_assoc,mul_comm (w:ZMod p),kw,one_mul]
  have back (y : ZMod p) (m : f y ∈ B) : y ∈ A := by
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp m
    rwa [← inject e]
  have rot : Grid B g := rotateGrid odd card hn hr bad q k w kw
  have a := rot.near (f x) (Finset.mem_image_of_mem f hx) k
  rcases a with h|h
  · exact (hole (back _ (by simpa only [f,mul_add] using h))).elim
  · apply back
    simpa only [f,mul_add,← mul_assoc,kw,one_mul] using h

end

section

variable {p n r : ℕ} {a : ℕ → ℤ} {A : Finset (ZMod p)} {g : ℤ}

private lemma pull {z w : ℤ} (pos : 0 < g) (eq : (p:ℤ) = (n:ℤ)*g)
    (e : ((z*g : ℤ) : ZMod p) = ((w*g : ℤ) : ZMod p)) :
    (z : ZMod n) = w := by
  obtain ⟨k,h⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp e
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mpr
  rw [eq] at h
  refine ⟨k,mul_right_cancel₀ pos.ne' ?_⟩
  linear_combination h

/-- Starting just after the doubled gap, the other n-1 steps have size g. -/
private lemma interval (q : Line A n g a) (eq : (p:ℤ) = ((n+1:ℕ):ℤ)*g)
    {i : ℕ} (big : gap a i = 2*g) (j : ℕ) (lo : 0 < j) (hi : j ≤ n) :
    a (i+j) = a i + g + (j:ℤ)*g := by
  have gp := q.pos
  have lower (x k : ℕ) : a x + (k:ℤ)*g ≤ a (x+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have s := q.gaps (x+k)
      unfold gap at s
      rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]
      omega
  have before := lower (i+1) (j-1)
  have after := lower (i+j) (n-j)
  rw [show i+1+(j-1)=i+j by omega,Nat.cast_sub lo,Nat.cast_one,sub_mul,one_mul] at before
  rw [show i+j+(n-j)=i+n by omega,q.roll,Nat.cast_sub hi,sub_mul] at after
  rw [Nat.cast_succ,add_mul,one_mul] at eq
  unfold gap at big
  omega

private lemma one_gap (q : Line A (2*r) g a) (hr : 2 ≤ r)
    (eq : (p:ℤ) = ((2*r+1:ℕ):ℤ)*g) {i : ℕ} (big : gap a i = 2*g) :
    HasCycle A := by
  let c : ZMod p := ((a i + g : ℤ) : ZMod p)
  let v (k : ℕ) := c + ((beals r k * g : ℤ) : ZMod p)
  have mv (k : ℕ) (hk : k < 2*r) : v k = (a (i+(beals r k).toNat) : ZMod p) := by
    have := beals_range hk
    rw [interval q eq big _ (by omega) (by omega),Int.toNat_of_nonneg (by omega),
      Int.cast_add]
  have mem (k : ℕ) (hk : k < 2*r) : v k ∈ A := by rw [mv _ hk]; exact q.mem _
  have inj (j : ℕ) (hj : j < 2*r) (k : ℕ) (hk : k < 2*r) (e : v j = v k) : j = k := by
    have h := pull q.pos eq (z := beals r j) (w := beals r k) (add_left_cancel e)
    have := beals_range hj
    have := beals_range hk
    apply beals_inj hj hk
    exact short_inj (d := 0) (by omega) (by omega) (by omega) (by omega) h
  have edges (j : ℕ) (hj : j < 2*r) (k : ℕ) (hk : k < 2*r)
      (e : v j + v (j+1) = v k + v (k+1)) : j = k := by
    apply beals_edges hr hj hk
    rw [← Int.cast_add,← Int.cast_add]
    apply pull q.pos eq
    unfold v at e
    simp only [add_mul, Int.cast_add]
    linear_combination e
  have close : v (2*r) = v 0 := by
    have h : beals r (2*r) = beals r 0 := by unfold beals; split_ifs <;> omega
    unfold v; rw [h]
  unfold HasCycle
  rw [q.card]
  exact ⟨by omega,v,SunEvenPrime.enumerate q.card v mem inj,close,
    fun j hj k hk => edges j hj k hk⟩

end

section

variable {p n r : ℕ} {a : ℕ → ℤ} {A : Finset (ZMod p)} {g : ℤ}

private lemma far [NeZero p] (odd : Odd (p:ℤ)) (hn : n = 2*r) (hr : 2 ≤ r)
    (bad : ¬ HasCycle A) (q : Line A n g a)
    {i j : ℕ} (h : gap a i = 2*g) (k : gap a j = 2*g)
    (dist : a j = a i + 2*g ∨ a j = a i + 4*g) : False := by
  have aux (w : ℕ) (hw : w = 2 ∨ w = 4) (e : a j = a i + (w:ℤ)*g) : False := by
    have := forces odd q.card hn hr bad q.grid (q.mem i) (q.hole i h) w hw
    apply q.hole j k
    rw [e,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_right_comm]
    exact this
  rcases dist with d|d
  · exact aux 2 (Or.inl rfl) (by simpa using d)
  · exact aux 4 (Or.inr rfl) (by simpa using d)

/-- Sum an increment word with a single possible additional two. -/
private lemma word {u : ℕ → ℤ} {t : ℕ}
    (ev : n%2 = 0) (tn : t < n) (odd : Odd (S u n - S u 0))
    (big : H u t = 2*g) (e : ℕ)
    (shape : ∀ j < n, j ≠ t → H u j = g ∨ (j = e ∧ H u j = 2*g)) :
    S u n - S u 0 = ((n+1:ℕ):ℤ)*g := by
  have count (k : ℕ) (hk : k ≤ n) :
      S u k - S u 0 = (k:ℤ)*g + (if t < k then g else 0) +
        (if e < k ∧ e ≠ t ∧ H u e = 2*g then g else 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := ih (by omega)
      have v : (k=t ∧ H u k = 2*g) ∨ (k≠t ∧ H u k = g) ∨
          (k=e ∧ k≠t ∧ H u k = 2*g) := by
        by_cases eq : k=t
        · exact .inl ⟨eq,eq.symm ▸ big⟩
        rcases shape k hk eq with a|⟨a,b⟩
        · exact .inr (.inl ⟨eq,a⟩)
        · exact .inr (.inr ⟨a,eq,b⟩)
      rw [sdiff,Nat.cast_succ,add_mul,one_mul]
      by_cases a : k=e
      · subst k; split_ifs at h ⊢ <;> omega
      · split_ifs at h ⊢ <;> omega
  have v := count n le_rfl
  rw [ite_eq_left tn] at v
  rw [Nat.cast_succ,add_mul,one_mul]
  split at v
  · obtain ⟨z,hz⟩ := odd
    have even : (n:ℤ)*g = 2*(((n/2:ℕ):ℤ)*g) := by
      rw [← mul_assoc,show (2:ℤ)*((n/2:ℕ):ℤ)=n by omega]
    omega
  · omega

set_option maxHeartbeats 1300000 in
private lemma collapse [NeZero p] (card : A.card = n)
    (q : OddFrame p n r a) (base : ∀ j < n, (a j : ZMod p) ∈ A)
    (bad : ¬ HasCycle A) {i t : ℕ} (pin : Pinch (cut a r i) n t) :
    (p:ℤ) = ((n+1:ℕ):ℤ) * H (cut a r i) 0 := by
  let u := cut a r i
  let v := mirror u n
  let g := H u 0
  let y (k : ℕ) := a (i+k)
  have l : Line A n g y := line q card base pin
  have gp := l.pos
  have hn := q.half; have hr := q.size
  have tn := pin.tn; have nt := pin.nt
  have pos : ∀ j, 0 < H u j := q.cut_pos i
  have jump : H u t = 2*g := pin.jump
  have hv : H v 0 = g := pin.same.symm
  have rev (j : ℕ) (hj : j < n) : H v j = H u (n-1-j) := mirror_gap j hj
  have ht (j : ℕ) : H u j = gap y (idx r j) := by
    unfold u y
    rw [h_cut]
    simp only [gap,Nat.add_assoc]
  have binary (j : ℕ) (hj : j < n) : H u j = g ∨ H u j = 2*g := pin.binary _ hj
  have pair (j : ℕ) (hj : j+2 < n) (h : H u j = 2*g) (k : H u (j+2) = 2*g) :
      False := by
    rw [ht] at h
    rw [ht,show idx r (j+2) = idx r j+1 by unfold idx; split <;> split <;> omega] at k
    exact far q.odd hn hr bad l h k (.inl (by unfold gap at h; omega))
  have left : ∀ j < t, j ≠ 3 → H u j = g :=
    narrow pin.left pos (by omega) rfl jump (fun j hj => binary j (by omega))
      (fun j hj => pair j (by omega))
  let w := n-1-t
  have ww : n=t+w+1 := by unfold w; omega
  have right : ∀ j < w, j ≠ 3 → H v j = g := by
    rw [← hv]
    apply narrow pin.right (mirror_pos pos n) (by omega) rfl
    · rw [hv,rev _ (by omega),show n-1-w=t by omega,jump]
    · intro j hj
      rw [hv,rev _ (by omega)]; exact binary _ (by omega)
    · intro j hj
      rw [hv,rev _ (by omega),rev _ (by omega)]
      intro h k
      apply pair (n-1-(j+2)) (by omega) k
      rwa [show n-1-(j+2)+2=n-1-j by omega]
  have after (j : ℕ) (jt : t < j) (jn : j < n) (hj : j ≠ n-4) : H u j = g := by
    have := right (n-1-j) (by omega) (by omega)
    rwa [rev _ (by omega),show n-1-(n-1-j)=j by omega] at this
  have lone (h : 3 < t) (h3 : H u 3 = 2*g) (lt : t < n-4) (e : H u (n-4) = 2*g) :
      False := by
    have s := left 1 (by omega) (by decide)
    have z := after (n-2) (by omega) (by omega) (by omega)
    rw [ht,show idx r 3=r+1 by unfold idx; split <;> omega] at h3
    rw [ht,show idx r (n-4)=r-2 by unfold idx; split <;> omega] at e
    rw [ht,show idx r 1=r by simp [idx]] at s
    rw [ht,show idx r (n-2)=r-1 by unfold idx; split <;> omega] at z
    apply far q.odd hn hr bad l e h3
    right
    unfold gap at s z e
    rw [show r-2+1=r-1 by omega] at e
    rw [show r-1+1=r by omega] at z
    omega
  have span : S u n - S u 0 = (p:ℤ) := by unfold u; rw [q.span,add_sub_cancel_left]
  change (p:ℤ) = ((n+1:ℕ):ℤ)*g
  rw [← span]
  have od : Odd (S u n - S u 0) := span.symm ▸ q.odd
  by_cases extra : 3 < t ∧ H u 3 = 2*g
  · apply word (by omega) (by omega) od jump 3
    intro j hj jt
    rcases binary j hj with h|h
    · exact Or.inl h
    by_cases small : j < t
    · exact .inr ⟨by by_contra he; have := left j small he; omega,h⟩
    have ej : j = n-4 := by
      by_contra he
      have := after j (by omega) hj he
      omega
    subst j
    exact (lone extra.1 extra.2 (by omega) h).elim
  · apply word (by omega) (by omega) od jump (n-4)
    intro j hj jt
    rcases binary j hj with h|h
    · exact Or.inl h
    by_cases small : j < t
    · have ej : j=3 := by by_contra he; have := left j small he; omega
      subst j
      exact (extra ⟨small,h⟩).elim
    exact .inr ⟨by by_contra he; have := after j (by omega) hj he; omega,h⟩

end

/-- Sun 21.130 for the whole odd cyclic case, including composite orders. -/
theorem odd_cyclic {p : ℕ} (odd : Odd p) (A : Finset (ZMod p)) (size : 2 < A.card) :
    HasCycle A := by
  let : NeZero p := ⟨odd.pos.ne'⟩
  rcases Nat.even_or_odd A.card with ⟨r,card⟩|o
  · rw [← two_mul] at card
    have hr : 2 ≤ r := by omega
    have od : Odd (p:ℤ) := by obtain ⟨k,hk⟩ := odd; exact ⟨k,by omega⟩
    by_contra bad
    obtain ⟨a,i,t,q,base,h⟩ := pinched od card rfl hr bad
    have l := line q card base h
    have eq := collapse card q base bad h
    have jump := h.jump
    rw [h_cut] at jump
    apply bad
    apply one_gap l hr eq (i := idx r t)
    simpa only [gap,Nat.add_assoc] using jump
  · exact cyclic_odd A size o

section

/-- The order also lifts through any additive homomorphism separating the subset. -/
theorem of_projection {G : Type*} [AddCommGroup G] {p : ℕ} (odd : Odd p)
    (A : Finset G) (f : G →+ ZMod p) (size : 2 < A.card)
    (inj : Set.InjOn f (↑A : Set G)) : HasCycle A := by
  let B := A.image f
  have card : B.card = A.card := Finset.card_image_of_injOn inj
  have right : ∀ z : ZMod p, ∃ x : G, z ∈ B → x ∈ A ∧ f x = z := by
    intro z
    by_cases h : z ∈ B
    · obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
      exact ⟨x, fun _ => ⟨hx,e⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose g hg using right
  have bj : Set.BijOn g (↑B : Set (ZMod p)) (↑A : Set G) := by
    refine ⟨fun z hz => (hg z hz).1,?_,?_⟩
    · intro z hz w hw e
      exact (hg _ hz).2.symm.trans ((congrArg f e).trans (hg _ hw).2)
    · intro x hx
      have h : f x ∈ B := Finset.mem_image_of_mem f hx
      exact ⟨f x,h,inj (hg _ h).1 hx (hg _ h).2⟩
  have h := odd_cyclic odd B (by omega)
  unfold HasCycle at h
  rw [card] at h
  obtain ⟨_,v,hv,hc,he⟩ := h
  have eq (i : ℕ) (hi : i ≤ A.card) : f (g (v i)) = v i := by
    rcases hi.eq_or_lt with ei|lt
    · rw [ei,hc]
      exact (hg _ (hv.mapsTo (show 0 < A.card by omega))).2
    exact (hg _ (hv.mapsTo lt)).2
  refine ⟨size,g ∘ v,bj.comp hv,congrArg g hc,?_⟩
  intro i hi j hj e
  apply he hi hj
  change i < A.card at hi
  change j < A.card at hj
  have k := congrArg f e
  simp only [Function.comp_apply,map_add,eq i hi.le,eq (i+1) hi,eq j hj.le,eq (j+1) hj] at k
  exact k

end

end SunOddCyclic
