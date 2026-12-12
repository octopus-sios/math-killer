import Conjectures.KashimaOzekiKtreeOddColoring.Check

/-! Sufficient local tests. A translation of a set of bag signatures is just as
useful as the set itself against *unrestricted* exterior tuples. This permits
testing a few factors of a large product, including translated subsets of factors.
-/

namespace KashimaOzekiKtreeOddColoring.Check
abbrev Words := List ℕ
abbrev Menu := List Words
variable {k n : ℕ} {S T U : Words} {D : Menu}

theorem mem_prod {x} : x ∈ prod S T ↔ ∃ s ∈ S, ∃ t ∈ T, s ^^^ t = x := by
  simp [prod]

def Fits (k : ℕ) (D : Menu) (S : Words) : Prop :=
  ∃ Y ∈ D, ∀ b : Rows k, (∃ s ∈ family Y, ∀ i, b i + s i ≠ 0) →
    ∃ x ∈ S, ∀ i, b i + sig x i ≠ 0

def Free (k n : ℕ) (S : Words) := ∀ b : ℕ → Mask k, ∃ x ∈ S, ∀ i < n, b i + read x i ≠ 0

def hard (k : ℕ) : ℕ → List ℕ → Words → Bool
  | _, _, [] => false
  | 0, _, _::_ => true
  | n+1, I, x::xs => I.all fun i =>
    let a := lane k x i
    hard k n (I.erase i) (xs.filter fun y => lane k y i != a)

theorem hard_ok {I : List ℕ} (b : ℕ → Mask k) (hn : I.length ≤ n)
    (h : hard k n I S = true) :
    ∃ x ∈ S, ∀ i ∈ I, b i + read x i ≠ 0 := by
  induction n generalizing I S with
  | zero =>
    cases S with
    | nil => simp [hard] at h
    | cons x xs =>
      have : I = [] := by simpa using hn
      exact ⟨x, by simp, by simp [this]⟩
  | succ n ih =>
    cases S with
    | nil => simp [hard] at h
    | cons x xs =>
      by_cases good : ∀ i ∈ I, b i + read x i ≠ 0
      · exact ⟨x, by simp, good⟩
      push Not at good
      obtain ⟨i,hi,he⟩ := good
      rw [hard,List.all_eq_true] at h
      obtain ⟨y,hy,hy'⟩ := ih (I := I.erase i)
        (by rw [List.length_erase_of_mem hi]; omega) (h i hi)
      obtain ⟨hy,hne⟩ := List.mem_filter.mp hy
      refine ⟨y,List.mem_cons_of_mem _ hy,fun j hj => ?_⟩
      by_cases ji : j = i
      · subst j
        intro he'
        exact (bne_iff_ne.mp hne) (lane_iff.mpr (add_left_cancel (he'.trans he.symm)))
      exact hy' j ((List.mem_erase_of_ne ji).mpr hj)

def clearAll (k n : ℕ) := hard k n (List.range n)

theorem clear_ok (h : clearAll k n S) : Free k n S := by
  intro b
  simpa using hard_ok b (by simp : (List.range n).length ≤ n) h

theorem reduces_ok (h : reduces k D S) : Fits k D S := by
  obtain ⟨Y,hY,simY⟩ := List.any_eq_true.mp h
  exact ⟨Y,hY,sim_ok simY⟩

theorem Fits.refl (h : S ∈ D) : Fits k D S := by
  refine ⟨S,h,?_⟩
  rintro b ⟨_,⟨x,hx,rfl⟩,hb⟩
  exact ⟨x,hx,hb⟩

theorem Free.fits (h : Free k k S) (hD : [0] ∈ D) : Fits k D S := by
  refine ⟨_,hD,fun b _ => ?_⟩
  obtain ⟨x,hx,hb⟩ := h (fun i => if h : i < k then b ⟨i,h⟩ else 0)
  exact ⟨x,hx,fun i => by simpa [sig] using hb i.val i.isLt⟩

theorem Free.branchFits (hk : k ≤ 5) (h : Free k (k+1) S) (hD : [0] ∈ D) :
    Fits k D (branch k S) := by
  refine ⟨_,hD,fun b _ => ?_⟩
  obtain ⟨x,hx,hb⟩ := h (fun i => if h : i < k then b ⟨i,h⟩ + dot (hub k) else roots)
  have hn : (lane k x k == 2^k-1) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro he
    have hh : read (k := k) (lane k x k) 0 = read x k := by
      funext c; simp [lane,read,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    rw [he, full_read hk] at hh
    exact (no_pair _ _).mp (hb k (by omega)) (by simp [hh])
  refine ⟨x ^^^ stamps k,List.mem_flatMap.mpr ⟨x,hx,by simp [finish,hn]⟩, fun i => ?_⟩
  rw [sig,read_xor,stamp_read hk,add_comm (read x i.val),← add_assoc]
  simpa using hb i.val (by omega)

def Translates (S T : Words) := ∃ d : ℕ, ∀ y ∈ T, d ^^^ y ∈ S

theorem Translates.refl : Translates S S := ⟨0,fun _ h => by simpa⟩

theorem Translates.prod (h : Translates S T) {P Q : Words} (g : Translates P Q) :
    Translates (Check.prod S P) (Check.prod T Q) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a ^^^ b,fun t ht => ?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp ht
  exact mem_prod.mpr ⟨_,ha x hx,_,hb y hy,by ac_rfl⟩

theorem Free.trans (h : Free k n T) (g : Translates S T) : Free k n S := by
  obtain ⟨d,hd⟩ := g
  intro b
  obtain ⟨x,hx,he⟩ := h (fun i => b i + read d i)
  exact ⟨_,hd x hx,fun i hi => by rw [read_xor,← add_assoc]; exact he _ hi⟩

def spread (d : ℕ) (S : Words) := S.any fun x => S.contains (x ^^^ d)
theorem spread_ok {d} (h : spread d S) : Translates S [0,d] := by
  obtain ⟨x,hx,he⟩ := List.any_eq_true.mp h
  exact ⟨x,fun y hy => by
    simp at hy
    rcases hy with rfl|rfl <;> simp_all⟩

def band (k i : ℕ) (X : Words) := X.map (lift k i)

/-- The pivot word in a leaf; both free colors are possible. -/
def leaf (k : ℕ) : Words := [stamps k % (2^(8*k)), stamps (k+1) % (2^(8*k))]
def delta (k i : ℕ) := lift k i (leaf k)[0]! ^^^ lift k i (leaf k)[1]!

def active (k : ℕ) (X : Words) := !X.isEmpty &&
  spread ((leaf k)[0]! ^^^ (leaf k)[1]!) X &&
  (List.range k).all fun i => spread (delta k i) (band k i X)

theorem nonempty_of_active (h : active k S) : ∃ t, t ∈ S := by
  cases S <;> simp_all [active]
theorem band_active (h : active k S) {i : ℕ} (hi : i < k) :
    Translates (band k i S) [0,delta k i] := by
  simp only [active,Bool.and_eq_true] at h
  exact spread_ok (List.all_eq_true.mp h.2 _ (List.mem_range.mpr hi))


theorem Fits.mono (h : Fits k D S) (hs : S ⊆ T) : Fits k D T := by
  obtain ⟨Y,hY,hy⟩ := h
  refine ⟨Y,hY,fun b hb => ?_⟩
  obtain ⟨x,hx,hb⟩ := hy b hb
  exact ⟨x,hs hx,hb⟩

theorem Fits.of_branch (h : Fits k D (branch k S)) (hs : S ⊆ T) :
    Fits k D (branch k T) := by
  apply h.mono
  intro x hx
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨_,hs hy,hx⟩

theorem prod_comm_sub : prod S T ⊆ prod T S := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hx
  exact mem_prod.mpr ⟨_,hb,_,ha,Nat.xor_comm _ _⟩

theorem Fits.swap (h : Fits k D (prod S T)) : Fits k D (prod T S) := h.mono prod_comm_sub

theorem branch_swap (h : Fits k D (branch k (prod S T))) :
    Fits k D (branch k (prod T S)) := h.of_branch prod_comm_sub

theorem prod_zero (X : Words) : prod [0] X = X := by simp [prod]
theorem zero_prod_sub : S ⊆ prod S [0] := by
  intro x hx
  exact mem_prod.mpr ⟨x,hx,0,by simp,by simp⟩

theorem prod_mono (h : S ⊆ T) : prod U S ⊆ prod U T := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hx
  exact mem_prod.mpr ⟨a,ha,b,h hb,rfl⟩

def stack (k : ℕ) (F : ℕ → Words) : List ℕ → Words
  | [] => [0]
  | i::I => prod (band k i (F i)) (stack k F I)

theorem stack_perm {I J : List ℕ} (h : I.Perm J) (F : ℕ → Words) :
    stack k F I ⊆ stack k F J := by
  induction h with
  | nil => exact List.Subset.refl _
  | cons _ _ ih => exact prod_mono ih
  | trans _ _ ih ih' => exact fun _ hx => ih' (ih hx)
  | swap =>
    intro x hx
    rw [stack,stack] at hx ⊢
    obtain ⟨a,ha,y,hy,rfl⟩ := mem_prod.mp hx
    obtain ⟨b,hb,z,hz,rfl⟩ := mem_prod.mp hy
    exact mem_prod.mpr ⟨_,hb,_,mem_prod.mpr ⟨_,ha,_,hz,rfl⟩,by ac_rfl⟩

theorem stack_nonempty {F : ℕ → Words} {I : List ℕ} (hF : ∀ i ∈ I, active k (F i)) :
    ∃ x, x ∈ stack k F I := by
  induction I with
  | nil => exact ⟨0,by simp [stack]⟩
  | cons i I ih =>
    obtain ⟨x,hx⟩ := ih (fun j hj => hF _ (by simp [hj]))
    obtain ⟨u,hu⟩ := nonempty_of_active (hF i (by simp))
    exact ⟨_,mem_prod.mpr ⟨_,List.mem_map.mpr ⟨_,hu,rfl⟩,_,hx,rfl⟩⟩

def TestsThree (k : ℕ) (S : Words) : Prop :=
  ∀ i j l : ℕ, i < k → j < k → l < k → i ≠ j → i ≠ l → j ≠ l →
    Free k (k+1) (prod (band k i S) (prod [0,delta k j] [0,delta k l]))

theorem fan {F : ℕ → Words} {I : List ℕ} (hI : I.Sublist (List.range k))
    (hF : ∀ i ∈ I, active k (F i)) (h : 3 ≤ I.length)
    {i} (hi : i ∈ I) (ht : TestsThree k (F i)) :
    Free k (k+1) (stack k F I) := by
  have pm := List.perm_cons_erase hi
  have sz := List.length_erase_of_mem hi
  generalize he : I.erase i = J at pm sz
  rcases J with _ | ⟨j,_|⟨l,L⟩⟩
  · simp at sz; omega
  · simp at sz; omega
  have nd := pm.nodup_iff.mp (List.nodup_range.sublist hI)
  have bd (x) (hx : x ∈ i::j::l::L) : x < k :=
    List.mem_range.mp (hI.subset (pm.symm.subset hx))
  have act (x) (hx : x ∈ i::j::l::L) := hF x (pm.symm.subset hx)
  have hi' := bd i (by simp)
  have hj := bd j (by simp)
  have hl := bd l (by simp)
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  obtain ⟨d,hd⟩ := stack_nonempty (I := L) (fun x hx => act x (by simp [hx]))
  apply (ht i j l hi' hj hl nd.1.1 nd.1.2.1 nd.2.1.1).trans
  obtain ⟨a,ha⟩ := band_active (act j (by simp)) hj
  obtain ⟨b,hb⟩ := band_active (act l (by simp)) hl
  refine ⟨a ^^^ b ^^^ d,fun x hx => stack_perm pm.symm F ?_⟩
  obtain ⟨u,hu,y,hy,rfl⟩ := mem_prod.mp hx
  obtain ⟨v,hv,z,hz,rfl⟩ := mem_prod.mp hy
  exact mem_prod.mpr ⟨_,hu,_,mem_prod.mpr ⟨_,ha _ hv,_,mem_prod.mpr
    ⟨_,hb _ hz,_,hd,rfl⟩,rfl⟩,by ac_rfl⟩

def three (k : ℕ) (S : Words) := (List.range k).all fun i =>
  (List.range k).all fun j => (List.range k).all fun l =>
    i == j || i == l || j == l ||
    clearAll k (k+1) (prod (band k i S) (prod [0,delta k j] [0,delta k l]))

theorem three_ok (h : three k S) : TestsThree k S := by
  simp only [three,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq] at h
  intro i j l hi hj hl ij il jl
  apply clear_ok
  simpa [ij,il,jl] using h i hi j hj l hl

theorem lift_zero (k i) : lift k i 0 = 0 := by simp [lift,line,flip,lane]

theorem stack_comb (F : Fin k → Words) :
    stack k (fun i => if h : i < k then F ⟨i,h⟩ else [0])
      ((List.range k).filter (fun i => (if h : i < k then F ⟨i,h⟩ else [0]) != [0])) =
    atBag k F := by
  unfold atBag
  generalize List.range k = I
  induction I with
  | nil => rfl
  | cons i I ih =>
    by_cases h : i < k
    · by_cases e : F ⟨i,h⟩ = [0]
      · simp [comb,h,e,ih,lift_zero,prod_zero]
      simp [comb,h,e,stack,band,ih]
    simp [comb,h,ih]


def walk (k : ℕ) (D W : Menu) : List ℕ → Words → Bool
  | [], X => reduces k D (branch k X)
  | i::I, X => W.all fun Y => walk k D W I (prod X (band k i Y))

theorem associate : prod (prod S T) U ⊆ prod S (prod T U) := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_prod.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hy
  exact mem_prod.mpr ⟨_,ha,_,mem_prod.mpr ⟨_,hb,_,hz,rfl⟩,by ac_rfl⟩

theorem walk_ok {W : Menu} {I : List ℕ} {F : ℕ → Words} (h : walk k D W I S)
    (hF : ∀ i ∈ I, F i ∈ W) : Fits k D (branch k (prod S (stack k F I))) := by
  induction I generalizing S with
  | nil =>
    apply (reduces_ok h).of_branch
    exact zero_prod_sub
  | cons i I ih =>
    rw [walk] at h
    exact (ih (List.all_eq_true.mp h _ (hF i (by simp))) (fun j hj => hF j (by simp [hj]))).of_branch associate

def tails (k : ℕ) (D W : Menu) :=
  (List.range k).sublists.all fun I =>
    I.length == 1 || I.length == 2 || walk k D W I [0]

def Pairs (k i j : ℕ) (D X Y : Menu) :=
  ∀ s ∈ X, ∀ t ∈ Y, Fits k D (branch k (prod (band k i s) (band k j t)))

def Merges (k : ℕ) (D X Y : Menu) :=
  ∀ s ∈ X, ∀ t ∈ Y, Fits k D (prod s t)

theorem Merges.swap {X Y} (h : Merges k D X Y) : Merges k D Y X :=
  fun _ hs _ ht => (h _ ht _ hs).swap

def two (k i j : ℕ) (D X Y : Menu) :=
  X.all fun s => Y.all fun t => reduces k D (branch k (prod (band k i s) (band k j t)))

theorem two_ok {i j X Y} (h : two k i j D X Y) : Pairs k i j D X Y :=
  fun s hs t ht => reduces_ok (List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht)

def one (k : ℕ) (D X : Menu) := X.all fun s =>
  (List.range k).all fun i => reduces k D (branch k (band k i s))

def Satisfies (k : ℕ) (D A : Menu) :=
  ∀ X ∈ A, ∀ i < k, Fits k D (branch k (band k i X))

theorem one_ok {X} (h : one k D X) : Satisfies k D X :=
  fun s hs i hi => reduces_ok (List.all_eq_true.mp (List.all_eq_true.mp h s hs) i (List.mem_range.mpr hi))

def joins (k : ℕ) (D X Y : Menu) := X.all fun s => Y.all fun t => reduces k D (prod s t)
theorem joins_ok {X Y} (h : joins k D X Y) : Merges k D X Y :=
  fun s hs t ht => reduces_ok (List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht)

theorem active_cases {A W : Menu} (hk : k ≤ 5) (hD : [0] ∈ D)
    (ha : A.all (active k)) (single : Satisfies k D A)
    (pair : ∀ i j, i < j → j < k → Pairs k i j D A A)
    (triple : ∀ S ∈ A, S ∉ W → TestsThree k S) (small : tails k D W)
    (F : ℕ → Words) (I : List ℕ) (hs : I.Sublist (List.range k)) (mem : ∀ i ∈ I, F i ∈ A) :
    Fits k D (branch k (stack k F I)) := by
  have act (i) (hi : i ∈ I) := List.all_eq_true.mp ha _ (mem i hi)
  have bd (i) (hi : i ∈ I) := List.mem_range.mp (hs.subset hi)
  by_cases sz : I.length = 1 ∨ I.length = 2
  · rcases I with _|⟨i,_|⟨j,_|⟨l,L⟩⟩⟩
    · simp at sz
    · have h := single _ (mem i (by simp)) i (bd i (by simp))
      apply h.of_branch
      exact zero_prod_sub
    · have ij : i < j := by
        have h := List.pairwise_lt_range.sublist hs
        simpa using h
      have h := pair i j ij (bd j (by simp)) _ (mem i (by simp)) _ (mem j (by simp))
      apply h.of_branch
      apply prod_mono
      exact zero_prod_sub
    simp at sz
  by_cases light : ∀ i ∈ I, F i ∈ W
  · have t := List.all_eq_true.mp small I (List.mem_sublists.mpr hs)
    simp only [Bool.or_eq_true,beq_iff_eq] at t
    simpa [prod_zero] using walk_ok (t.resolve_left sz) light
  push Not at light
  obtain ⟨i,hi,hw⟩ := light
  exact (fan hs act (by have := List.length_pos_of_mem hi; omega) hi
    (triple _ (mem i hi) hw)).branchFits hk hD

def build (hk : k ≤ 5) (T : List (List ℕ)) (empty : [0] ∈ T)
    (ends : T.all (terminal k)) (siblings : Merges k T T T)
    (single : ∀ F : Fin k → List ℕ, (∀ i, F i ∈ T) → Fits k T (branch k (atBag k F))) :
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
    obtain ⟨Y,hY,simY⟩ := single F hF
    obtain ⟨Z,hZ,simZ⟩ := siblings X hX Y hY
    refine ⟨family Z,⟨Z,hZ,rfl⟩,fun b hb => ?_⟩
    obtain ⟨z,hz,hb'⟩ := simZ b hb
    simp only [prod,List.mem_flatMap,List.mem_map] at hz
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    have hy : ∀ i, (b i + sig u i) + sig v i ≠ 0 := by
      simpa only [sig,read_xor,← add_assoc] using hb'
    obtain ⟨w,hw,hw'⟩ := simY (fun i => b i + sig u i) ⟨_,⟨v,hv,rfl⟩,hy⟩
    rw [← show (fun i => family (F i)) = K from funext he]
    exact open_of_words hk ne hu hw (by simpa only [sig,read_xor,← add_assoc] using hw')

def via_rules (hk : k ≤ 5) (A W : Menu)
    (act : A.all (active k)) (ends : ([0] :: A).all (terminal k))
    (merges : Merges k ([0] :: A) A A)
    (single : Satisfies k ([0] :: A) A)
    (pair : ∀ i j, i < j → j < k → Pairs k i j ([0] :: A) A A)
    (triple : ∀ S ∈ A, S ∉ W → TestsThree k S)
    (small : tails k ([0] :: A) W) : Closure k := by
  let D := [0] :: A
  have siblings : Merges k D D D := by
    rintro s hs t ht
    rcases List.mem_cons.mp hs with rfl|hs
    · rw [prod_zero]; exact Fits.refl ht
    rcases List.mem_cons.mp ht with rfl|ht
    · apply Fits.swap; rw [prod_zero]; exact Fits.refl (List.mem_cons_of_mem _ hs)
    exact merges s hs t ht
  have single' (F : Fin k → Words) (hf : ∀ i, F i ∈ D) :
      Fits k D (branch k (atBag k F)) := by
    rw [← stack_comb]
    refine active_cases hk (List.mem_cons_self) act single pair triple small _ _ List.filter_sublist ?_
    intro i hi
    obtain ⟨hi,ne⟩ := List.mem_filter.mp hi
    have lt := List.mem_range.mp hi
    simp [lt] at ne ⊢
    exact (List.mem_cons.mp (hf ⟨i,lt⟩)).resolve_left ne
  exact build hk D List.mem_cons_self ends siblings single'


end KashimaOzekiKtreeOddColoring.Check
