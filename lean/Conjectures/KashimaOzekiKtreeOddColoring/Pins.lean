import Conjectures.KashimaOzekiKtreeOddColoring.Rules
import Conjectures.KashimaOzekiKtreeOddColoring.Sweep

/-! The two-face test can avoid forming most products. For a face missing i,
a shield P lists possible obstructions at the center when the k-1 overlapping
vertices receive arbitrary exterior masks. It then suffices for the other
face to give two options at i which do not run into this shield. -/

namespace KashimaOzekiKtreeOddColoring.Check
variable {k i j : ℕ} {S T P : Words} {D : Menu}

def block (k x : ℕ) := lane k x k ^^^ (2^k-1)

def guardAux (k : ℕ) (P : Words) : ℕ → List ℕ → Words → Bool
  | _, _, [] => false
  | 0, _, _::_ => true
  | n+1, I, x::xs => I.all fun i =>
    (i == k && P.contains (block k x)) ||
    guardAux k P n (I.erase i) (xs.filter fun y => lane k y i != lane k x i)

theorem guardAux_ok {I : List ℕ} {n} (b : ℕ → Mask k) (hn : I.length ≤ n)
    (hp : ∀ x ∈ S, block k x ∈ P → b k + read x k ≠ 0)
    (h : guardAux k P n I S = true) :
    ∃ x ∈ S, ∀ i ∈ I, b i + read x i ≠ 0 := by
  induction n generalizing I S with
  | zero =>
    cases S with
    | nil => simp [guardAux] at h
    | cons x xs =>
      have : I = [] := by simpa using hn
      exact ⟨x, by simp, by simp [this]⟩
  | succ n ih =>
    cases S with
    | nil => simp [guardAux] at h
    | cons x xs =>
      by_cases good : ∀ i ∈ I, b i + read x i ≠ 0
      · exact ⟨x, by simp, good⟩
      push Not at good
      obtain ⟨i,hi,he⟩ := good
      rw [guardAux,List.all_eq_true] at h
      have hh := h i hi
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hh
      rcases hh with ⟨rfl,hx⟩|hh
      · exact (hp _ (by simp) hx he).elim
      obtain ⟨y,hy,hy'⟩ := ih (I := I.erase i)
        (by rw [List.length_erase_of_mem hi]; omega)
        (fun z hz => hp _ (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1)) hh
      obtain ⟨hy,hne⟩ := List.mem_filter.mp hy
      refine ⟨y,List.mem_cons_of_mem _ hy,fun j hj => ?_⟩
      by_cases ji : j = i
      · subst j
        intro he'
        exact (bne_iff_ne.mp hne) (lane_iff.mpr (add_left_cancel (he'.trans he.symm)))
      exact hy' j ((List.mem_erase_of_ne ji).mpr hj)

def shield (k i : ℕ) (P S : Words) :=
  guardAux k P k ((List.range (k+1)).erase i) (band k i S)

def turn (k : ℕ) (u : Bool) (x : ℕ) := if u then flip k (k+1) x else x
def either (k : ℕ) (u : Bool) : Pal k :=
  if u then Equiv.swap (hub k) (spare k) else Equiv.refl _

theorem turn_ok (hk : k ≤ 5) (u : Bool) (x : ℕ) (i : Fin k) :
    read (turn k u x) i = liftPal (either k u) (read x i) := by
  cases u
  · rfl
  · exact flip_read hk x (hub k) (spare k) i.isLt.le

def outlet (k _i : ℕ) (u : Bool) (x : ℕ) := turn k u (x ^^^ stamps k)

theorem clear_center (x y : ℕ) :
    lane k (x ^^^ y) k = 2^k-1 ↔ block k x = lane k y k := by
  have h : lane k (x ^^^ y) k = lane k x k ^^^ lane k y k := by
    apply Nat.eq_of_testBit_eq
    intro w
    simp [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor]
    cases decide (w < k+2) <;> simp
  rw [h,block]
  constructor
  · rintro e
    rw [← e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · rintro e
    rw [← e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem shield_ok (hk : k ≤ 5) (hi : i < k) (h : shield k i P S)
    {y} (hy : lane k y k ∉ P) (u : Bool) (b : Rows k)
    (hb : b ⟨i,hi⟩ + read (outlet k i u y) i ≠ 0) :
    ∃ x ∈ band k i S, ∃ z ∈ finish k (x ^^^ y), ∀ j, b j + sig z j ≠ 0 := by
  let e := liftPal (either k u)
  let a := fun l => if h : l < k then e.symm (b ⟨l,h⟩) + read (y ^^^ stamps k) l
    else roots + read y k
  have cen (x) : a k + read x k ≠ 0 ↔ lane k (x ^^^ y) k ≠ 2^k-1 := by
    have low : 2^k-1 < 2^(k+2) := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : k ≤ k+2)
      have := Nat.two_pow_pos k
      omega
    have hzero : lane k (2^k-1) 0 = 2^k-1 := by simp [lane,Nat.mod_eq_of_lt low]
    simp only [a,lt_self_iff_false,↓reduceDIte,add_assoc,add_comm (read (k := k) y k),
      ← read_xor,no_pair,← full_read hk]
    constructor
    · intro hd he
      apply hd
      have eq : read (k := k) (lane k (x ^^^ y) k) 0 = read (x ^^^ y) k := by
        funext c; simp [lane,read,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
      rw [he] at eq
      exact eq.symm
    · exact fun hn he => hn ((lane_zero_eq he).trans hzero)
  obtain ⟨x,hx,ax⟩ := guardAux_ok a (by
    rw [List.length_erase_of_mem (List.mem_range.mpr (by omega : i < k+1))]
    simp) (fun x _ hx => (cen x).mpr fun he => hy ((clear_center x y).mp he ▸ hx)) h
  have win (l) (hl : l < k+1) (ne : l ≠ i) :=
    ax l ((List.mem_erase_of_ne ne).mpr (List.mem_range.mpr hl))
  have ok := (cen x).mp (win k (by omega) (by omega))
  refine ⟨x,hx,outlet k i u (x ^^^ y),?_,fun j => ?_⟩
  · cases u <;> simp [finish,ok,outlet,turn]
  rw [sig,outlet,turn_ok hk, Nat.xor_assoc,read_xor]
  by_cases ji : j.val = i
  · subst i
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    have hh := (lift_read hk r j).2 j
    rw [hh]
    simp only [↓reduceIte,zero_add]
    rw [outlet, turn_ok hk _ _ (⟨j.val,hi⟩ : Fin k)] at hb
    exact hb
  have H := win j.val (by omega) ji
  simp only [a,j.isLt,↓reduceDIte] at H
  have H' := (map_ne_zero_iff e e.injective).mpr H
  rw [map_add,map_add,AddEquiv.apply_symm_apply,add_assoc,add_comm (e (read (y ^^^ stamps k) j))] at H'
  rw [map_add]
  exact H'

def exits (k i : ℕ) (P T : Words) := T.flatMap fun y =>
  if P.contains (lane k y k) then [] else [outlet k i false y, outlet k i true y]

def twoExits (k i : ℕ) (P T : Words) :=
  match exits k i P T with
  | [] => false
  | z::zs => zs.any fun w => lane k z i != lane k w i

theorem exits_ok (hk : k ≤ 5) (hi : i < k) (hD : [0] ∈ D)
    (hs : shield k i P S) (ht : twoExits k i P T) :
    Fits k D (branch k (prod (band k i S) T)) := by
  refine ⟨_,hD,fun b _ => ?_⟩
  have hl : ∃ z ∈ exits k i P T, b ⟨i,hi⟩ + read z i ≠ 0 := by
    unfold twoExits at ht
    split at ht
    · contradiction
    next z zs he =>
      rw [he]
      obtain ⟨w,hw,hn⟩ := List.any_eq_true.mp ht
      by_cases hz : b ⟨i,hi⟩ + read z i = 0
      · exact ⟨w,by simp [hw],fun eq => bne_iff_ne.mp hn (lane_iff.mpr (add_left_cancel (hz.trans eq.symm)))⟩
      exact ⟨z,by simp,hz⟩
  obtain ⟨z,hz,hb⟩ := hl
  obtain ⟨y,hy,hzy⟩ := List.mem_flatMap.mp hz
  split at hzy
  · contradiction
  next h =>
    have hy' : lane k y k ∉ P := by simpa using h
    have g : ∃ u, z = outlet k i u y := by
      simp at hzy
      exact hzy.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    obtain ⟨u,rfl⟩ := g
    obtain ⟨x,hx,v,hv,hv'⟩ := shield_ok hk hi hs hy' u b hb
    exact ⟨_,List.mem_flatMap.mpr ⟨_,mem_prod.mpr ⟨_,hx,_,hy,rfl⟩,hv⟩,hv'⟩


abbrev Pin := Words × List Words
abbrev Pins := List Pin

def tracks (X : Pins) := X.map Prod.fst
def armed (k : ℕ) (u : Pin) :=
  (List.range k).all fun i => shield k i (u.2[i]!) u.1

def testPair (k i j : ℕ) (D : Menu) (u : Pin) (t : Words) :=
  twoExits k i u.2[i]! (band k j t) ||
    reduces k D (branch k (prod (band k i u.1) (band k j t)))

def screen (k : ℕ) (D Y : Menu) (u : Pin) :=
  (List.range k).all fun i => (List.range k).all fun j => i == j ||
    Y.all (testPair k i j D u)

theorem screen_ok {X : Pins} {Y : Menu} (hk : k ≤ 5) (hD : [0] ∈ D)
    (hs : X.all (armed k)) (ht : X.all (screen k D Y))
    (hi : i < k) (hj : j < k) (ne : i ≠ j) :
    Pairs k i j D (tracks X) Y := by
  intro s h t hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  have ha := List.all_eq_true.mp (List.all_eq_true.mp hs u hu) i (List.mem_range.mpr hi)
  have he := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ht u hu)
    i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true,beq_iff_eq,ne,false_or] at he
  have := List.all_eq_true.mp he t hy
  simp only [testPair,Bool.or_eq_true] at this
  exact this.elim (exits_ok hk hi hD ha) reduces_ok

def kills (k : ℕ) (S : Words) :=
  clearAll k k (prod S [0,(leaf k)[0]! ^^^ (leaf k)[1]!])

theorem kills_ok (hD : [0] ∈ D) (hs : kills k S) (ht : active k T) :
    Fits k D (prod S T) := by
  simp only [active,Bool.and_eq_true] at ht
  exact ((clear_ok hs).trans (Translates.refl.prod (spread_ok ht.1.2))).fits hD

end KashimaOzekiKtreeOddColoring.Check


namespace KashimaOzekiKtreeOddColoring.Check

def both (k : ℕ) (D W : Menu) :=
  (List.range k).all fun i => (List.range k).all fun j => !(decide (i < j)) ||
    two k i j D W W

def certify {k : ℕ} (geo : Geometry k) (L M : Menu) (E R : Pins)
    (act : (L ++ M ++ (tracks E ++ tracks R)).all (active k))
    (ends : ([0] :: (L ++ M ++ (tracks E ++ tracks R))).all (terminal k))
    (kill : (tracks R).all (kills k))
    (merge : joins k ([0] :: (L ++ M ++ (tracks E ++ tracks R))) (L ++ M ++ tracks E) (L ++ M ++ tracks E))
    (solo : one k ([0] :: (L ++ M ++ (tracks E ++ tracks R))) (L ++ M ++ (tracks E ++ tracks R)))
    (double : both k ([0] :: (L ++ M ++ (tracks E ++ tracks R))) (L ++ M))
    (armor : (E ++ R).all (armed k))
    (duo : (E ++ R).all (screen k ([0] :: (L ++ M ++ (tracks E ++ tracks R)))
      (L ++ M ++ (tracks E ++ tracks R))))
    (fans : (M ++ (tracks E ++ tracks R)).all (trySweep k))
    (small : tails k ([0] :: (L ++ M ++ (tracks E ++ tracks R))) L) : Closure k := by
  have hk := geo.1
  let W := L ++ M
  let Y := tracks E ++ tracks R
  let A := W ++ Y
  let D := [0] :: A
  have emp : [0] ∈ D := List.mem_cons_self
  have ac (s) (hs : s ∈ A) := List.all_eq_true.mp act s hs
  have sub (s) (hs : s ∈ A) : s ∈ W ++ tracks E ∨ s ∈ tracks R := by
    simpa only [A,Y,List.mem_append,or_assoc] using hs
  have merge' : Merges k D A A := by
    intro s hs t ht
    rcases sub s hs with hx|hz
    · rcases sub t ht with hx'|hz'
      · exact joins_ok merge _ hx _ hx'
      exact (kills_ok emp (List.all_eq_true.mp kill _ hz') (ac s hs)).swap
    exact kills_ok emp (List.all_eq_true.mp kill _ hz) (ac t ht)
  have pair (i j) (hi : i < k) (hj : j < k) (ne : i ≠ j) :
      Pairs k i j D Y A := by
    have := screen_ok hk emp armor duo hi hj ne
    simpa only [A,W,Y,tracks,List.map_append] using this
  refine via_rules hk A L act ends merge' (one_ok solo) ?_ ?_ small
  · intro i j ij hj s hs t ht
    have hi := ij.trans hj
    rcases List.mem_append.mp hs with hw|hy
    · rcases List.mem_append.mp ht with hw'|hy'
      · have hb := List.all_eq_true.mp (List.all_eq_true.mp double i (List.mem_range.mpr hi))
          j (List.mem_range.mpr hj)
        simp only [ij,decide_true,Bool.not_true,Bool.false_or] at hb
        exact two_ok hb s hw t hw'
      exact branch_swap (pair j i hj hi (Ne.symm ij.ne) _ hy' _ hs)
    exact pair i j hi hj ij.ne _ hy _ ht
  · intro s hs hz
    apply trySweep_ok geo
    apply List.all_eq_true.mp fans
    simpa only [A,W,Y,List.mem_append,hz,false_or] using hs

end KashimaOzekiKtreeOddColoring.Check
