import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Tauto

set_option maxHeartbeats 1500000

/-! # Large five-cuts in a smallest permutation snark of order 6 modulo 8

Theorem `five_cut` uses arbitrary cyclic orders of distinct common spoke
labels, and arbitrary side assignments on the two cycles.
It is proved via `unbalanced_five_cut` in split coordinates.

Split coordinates: a shore has two paths, with the longer path listed first.
Labels in their lists are the names of the spokes; 0 is the cut spoke.
In joining two shores the second one is turned upside down. -/

namespace PermutationSnark

inductive C | r | g | b deriving DecidableEq
instance : Fintype C where
  elems := {C.r,C.g,C.b}
  complete := by intro x; cases x <;> simp
open C

def Tri (x y z : C) : Prop := x ≠ y ∧ y ≠ z ∧ z ≠ x

instance (a c d : C) : Decidable (Tri a c d) := by unfold Tri; infer_instance

def third : C → C → C
  | r,g | g,r => b
  | r,b | b,r => g
  | _,_ => r

-- The case g,b (or b,g) also returns r.
-- The colours at successive vertices must satisfy Tri. Given an
-- incoming rim colour and a list of spoke colours, check that the path
-- can be traversed to the prescribed outgoing rim colour.
def walk (x : C) : List C → C → Bool
  | [], y => x == y
  | z :: l, y => x != z && walk (third x z) l y

-- Boundary positions 1,2,3,4,5 respectively, local to the pole.
inductive I | A | B | D | F | S deriving DecidableEq
instance : Fintype I where
  elems := {I.A,I.B,I.D,I.F,I.S}
  complete := by intro x; cases x <;> simp
open I
def row {α : Type} (a b c d s : α) : I → α
  | A => a
  | B => b
  | D => c
  | F => d
  | S => s

structure Pole where
  long : List ℕ
  short : List ℕ
  perm : long.Perm (0 :: short)
  uniq : long.Nodup

def size (P : Pole) := P.short.length
def Fits (P : Pole) (w : I → C) : Prop :=
  ∃ z : ℕ → C, z 0 = w S ∧ walk (w A) (P.long.map z) (w B) ∧ walk (w D) (P.short.map z) (w F)

def across (flip : Bool) (w : I → C) :=
  if flip then row (w F) (w D) (w A) (w B) (w S)
  else row (w D) (w F) (w A) (w B) (w S)

-- Glue A,B to D,F and D,F to A,B, with the option to
-- reverse the latter pair. Only spoke 0 is shared.
def Joint (P Q : Pole) (flip : Bool := false) : Prop :=
  ∃ w, Fits P w ∧ Fits Q (across flip w)

-- Delete the first two vertices of Q's long path (those incident with its
-- first edge). Rim and spoke colours at their former positions are free.
def AfterDeletion (P Q : Pole) (f : Bool) : Prop :=
  ∃ w, Fits P w ∧ ∃ (z : ℕ → C) (x : C), z 0 = w S ∧
    walk x ((Q.long.drop 2).map z) (across f w B) ∧ walk (w A) (Q.short.map z) (w B)

def SmallerNoncritical (n : ℕ) : Prop :=
  ∃ (P Q : Pole) (f : Bool), 2 ≤ Q.long.length ∧ 3 ≤ size P + size Q + 1 ∧
    size P + size Q + 1 < n ∧ (size P + size Q + 1) % 4 = 1 ∧
    ¬ Joint P Q f ∧ ¬ AfterDeletion P Q f

def Minimum (n : ℕ) : Prop :=
  ∀ (P Q : Pole) (f : Bool), 3 ≤ size P + size Q + 1 →
    size P + size Q + 1 < n → (size P + size Q + 1) % 4 = 3 → Joint P Q f

/-! ### Kempe chains, via an edge list of links -/
-- Rim edges (including end edges) numbered from zero on each path,
-- and spoke edges indexed by name.
inductive E | t (i : ℕ) | u (i : ℕ) | s (i : ℕ) deriving DecidableEq
open E
abbrev Link := E × E

def hit (x y : E) : ℕ := if x = y then 1 else 0
def degree (x : E) : List Link → ℕ
  | [] => 0
  | (a,c)::l => hit x a + hit x c + degree x l

def Closed (L : List Link) (h : E → Bool) : Prop :=
  ∀ v ∈ L, h v.1 = h v.2

-- Remove one link at the start; orient it either way.
theorem peel {L : List Link} {x : E} (hx : degree x L = 1) :
    ∃ (y : E) (M : List Link), x ≠ y ∧ M.length < L.length ∧
      (∀ i, degree i L = hit i x + hit i y + degree i M) ∧
      ∀ h, Closed M h → h x = h y → Closed L h := by
  induction L with
  | nil => simp [degree] at hx
  | cons v L ih =>
    obtain ⟨a,c⟩ := v
    rw [degree] at hx
    by_cases ha : x = a
    · subst a
      have hc : x ≠ c := by rintro rfl; simp [hit] at hx; omega
      refine ⟨c,L,hc,by simp,fun _ => rfl,?_⟩
      simp [Closed]; grind
    by_cases hc : x = c
    · subst c
      refine ⟨a,L,ha,by simp,fun i => by rw [degree, Nat.add_comm (hit i a)],?_⟩
      simp [Closed]; grind
    simp [hit, ha, hc] at hx
    obtain ⟨y,M,ne,lt,d,w⟩ := ih hx
    refine ⟨y,(a,c)::M,ne,by simpa using lt,fun i => ?_,?_⟩
    · rw [degree, degree, d]; omega
    · intro h hc' eq v hv
      rcases List.mem_cons.mp hv with e|e
      · subst v; exact hc' _ List.mem_cons_self
      · exact w h (fun u hu => hc' u (List.mem_cons_of_mem _ hu)) eq v e

def Ends (L : List Link) (x a c d : E) : Prop :=
  ∀ i, (degree i L = if i = x ∨ i = a ∨ i = c ∨ i = d then 1 else 0) ∨
    (i ≠ x ∧ i ≠ a ∧ i ≠ c ∧ i ≠ d ∧ degree i L = 2)

theorem chain (L : List Link) (x a c d : E) (en : Ends L x a c d)
    (xa : x ≠ a) (xc : x ≠ c) (xd : x ≠ d)
    (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d) :
    ∃ h, Closed L h ∧ h x = true ∧
      (h a = true ∧ h c = false ∧ h d = false ∨
       h a = false ∧ h c = true ∧ h d = false ∨
       h a = false ∧ h c = false ∧ h d = true) := by
  obtain ⟨y,M,xy,lt,deg,join⟩ := peel (L:=L) (x:=x) (by have := en x; grind)
  have dx : degree x M = 0 := by
    have := en x; rw [deg] at this; unfold hit at this; grind
  by_cases done : y = a ∨ y = c ∨ y = d
  · have dy : degree y M = 0 := by
      have := en y; rw [deg] at this; unfold hit at this; grind
    refine ⟨fun i => decide (i = x ∨ i = y),join _ ?_ (by simp),by simp,by grind⟩
    have no : ∀ (i : E) (v : Link), degree i M = 0 → v ∈ M → i ≠ v.1 ∧ i ≠ v.2 := by
      clear * - M
      intro i v; induction M with
      | nil => simp
      | cons p M ih =>
        obtain ⟨j,k⟩ := p
        simp [degree,hit]; grind
    intro v hv
    have := no x v dx hv
    have := no y v dy hv
    grind
  have en' : Ends M y a c d := by
    intro i
    have := en i; rw [deg] at this
    unfold hit at this
    grind
  obtain ⟨h,hh,hy,hend⟩ := chain M y a c d en' (by tauto) (by tauto) (by tauto) ac ad cd
  refine ⟨fun i => if i = x then true else h i, join _ ?_ (by grind), by simp, by grind⟩
  have no : ∀ v ∈ M, x ≠ v.1 ∧ x ≠ v.2 := by
    clear * - M x dx
    induction M with
    | nil => simp
    | cons p M ih =>
      obtain ⟨j,k⟩ := p
      simp [degree,hit] at dx; simp; grind
  unfold Closed at *
  grind
termination_by L.length

/-! Each vertex contributes one link, joining the green and blue edges. -/
def link (f : E → C) (x y z : E) : Link :=
  if f x = r then (y,z) else if f y = r then (x,z) else (x,y)

def edges (f : E → C) (T : ℕ → E) (i : ℕ) : List ℕ → List Link
 | [] => []
 | j::l => link f (T i) (s j) (T (i+1)) :: edges f T (i+1) l

def trace (f : E → C) (T : ℕ → E) (i : ℕ) : List ℕ → Prop
 | [] => True
 | j::l => Tri (f (T i)) (f (s j)) (f (T (i+1))) ∧ trace f T (i+1) l

theorem tri_iff (x y z : C) : Tri x y z ↔ x ≠ y ∧ third x y = z := by
  cases x <;> cases y <;> cases z <;> decide

theorem walked {f : E → C} {T : ℕ → E} {i : ℕ} {l : List ℕ} (ht : trace f T i l) :
    walk (f (T i)) (l.map (f ∘ s)) (f (T (i+l.length))) := by
  induction l generalizing i with
  | nil => simp [walk]
  | cons j l ih =>
    rw [trace,tri_iff] at ht
    simpa [walk,ht.1.1,ht.1.2,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih ht.2

-- The stream of rim colours, continued arbitrarily off the path.
def stream (a : C) (z : ℕ → C) : List ℕ → ℕ → C
 | [], _ => a
 | _::_, 0 => a
 | j::l, i+1 => stream (third a (z j)) z l i

theorem stream_zero (a : C) (z : ℕ → C) (l : List ℕ) : stream a z l 0 = a := by
  cases l <;> rfl

theorem streamed {a d : C} {z : ℕ → C} {f : E → C} {T : ℕ → E} {i : ℕ} {l : List ℕ}
    (hs : ∀ j, f (s j) = z j) (hx : ∀ j, f (T (i+j)) = stream a z l j)
    (h : walk a (l.map z) d) : trace f T i l ∧ f (T (i+l.length)) = d := by
  induction l generalizing i a with
  | nil =>
    have e := hx 0
    simp [stream] at e
    simpa [walk,trace,e] using h
  | cons j l ih =>
    simp [walk] at h
    obtain ⟨hl,hd⟩ := ih (i:=i+1) (fun n => by
      rw [show i+1+n = i+(n+1) by omega,hx,stream]) h.2
    have e := hx 0
    simp [stream_zero] at e
    rw [trace]
    refine ⟨⟨?_,hl⟩,by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hd⟩
    rw [tri_iff,e,hs,hx]
    simpa [stream,stream_zero] using h.1

def boundary (P : Pole) := row (t 0) (t P.long.length) (u 0) (u P.short.length) (s 0)
def valid (P : Pole) (f : E → C) := trace f t 0 P.long ∧ trace f u 0 P.short

theorem fits_iff {P : Pole} {w : I → C} :
    Fits P w ↔ ∃ f, valid P f ∧ f ∘ boundary P = w := by
  constructor
  · rintro ⟨z,hz,h1,h2⟩
    let f : E → C
      | t i => stream (w A) z P.long i
      | u i => stream (w D) z P.short i
      | s i => z i
    obtain ⟨h3,h4⟩ := streamed (i:=0) (f:=f) (T:=t) (fun _ => rfl) (by simp [f]) h1
    obtain ⟨h5,h6⟩ := streamed (i:=0) (f:=f) (T:=u) (fun _ => rfl) (by simp [f]) h2
    simp only [Nat.zero_add] at h4 h6
    refine ⟨f,⟨h3,h5⟩,?_⟩
    funext j
    cases j <;> first | exact h4 | exact h6 | exact hz | simp [boundary,row,f,stream_zero]
  · rintro ⟨f,⟨h1,h2⟩,rfl⟩
    refine ⟨f ∘ s,rfl,?_,?_⟩
    · simpa only [Nat.zero_add, Function.comp_apply, boundary, row] using walked h1
    · simpa only [Nat.zero_add, Function.comp_apply, boundary, row] using walked h2

theorem link_deg {f : E → C} {x y z : E} (h : Tri (f x) (f y) (f z)) (v : E) :
    hit v (link f x y z).1 + hit v (link f x y z).2 =
      if f v = r then 0 else hit v x + hit v y + hit v z := by
  have red : ∀ a c d, Tri a c d → a = r ∨ c = r ∨ d = r := by decide
  have := red _ _ _ h
  unfold Tri at h
  unfold link hit
  split_ifs <;> simp_all

-- Count all incidences at an edge of the two paths.
def rim (v : E) (T : ℕ → E) (i : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => hit v (T i) + hit v (T (i+1)) + rim v T (i+1) n

def sp (v : E) : List ℕ → ℕ
 | [] => 0
 | j::l => hit v (s j) + sp v l

theorem deg_path {f : E → C} {T : ℕ → E} {i : ℕ} {l : List ℕ} (h : trace f T i l) (v : E) :
    degree v (edges f T i l) = if f v = r then 0 else rim v T i l.length + sp v l := by
  induction l generalizing i with
  | nil => simp [edges,degree,rim,sp]
  | cons j l ih =>
    rw [trace] at h
    rw [edges]
    change hit v (link _ _ _ _).1 + hit v (link _ _ _ _).2 + _ = _
    rw [link_deg h.1,ih h.2,List.length_cons,rim,sp]
    split <;> omega

theorem rim_in (n i j : ℕ) (T : ℕ → E) (h : Function.Injective T) :
    rim (T j) T i n = (if i ≤ j ∧ j < i+n then 1 else 0) + (if i < j ∧ j ≤ i+n then 1 else 0) := by
  induction n generalizing i with
  | zero => rw [rim]; split_ifs <;> omega
  | succ n ih =>
    rw [rim,ih]
    simp only [hit,h.eq_iff]
    split_ifs <;> omega

theorem rim_out (n i : ℕ) (v : E) (T : ℕ → E) (h : ∀ j, v ≠ T j) : rim v T i n = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [rim,ih,hit,h]

theorem sp_out (l : List ℕ) (v : E) (h : ∀ j, v ≠ s j) : sp v l = 0 := by
  induction l <;> simp_all [sp,hit]

theorem sp_in (l : List ℕ) (i : ℕ) (h : l.Nodup) : sp (s i) l = if i ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [sp]
  | cons j l ih =>
    simp only [List.nodup_cons] at h
    simp [sp,ih h.2,hit]
    grind

def links (P : Pole) (f : E → C) := edges f t 0 P.long ++ edges f u 0 P.short

theorem total {P : Pole} {f : E → C} (h : valid P f) (v : E) :
    degree v (links P f) = if f v = r then 0 else
      (rim v t 0 P.long.length + sp v P.long) + (rim v u 0 P.short.length + sp v P.short) := by
  have app (a b : List Link) : degree v (a ++ b) = degree v a + degree v b := by
    induction a with
    | nil => simp [degree]
    | cons p a ih => cases p; simp [degree,ih,Nat.add_assoc]
  rw [links,app,deg_path h.1,deg_path h.2]
  split <;> simp

theorem lens {P : Pole} (hs : 4 ≤ size P) : 0 < P.short.length ∧ 0 < P.long.length := by
  have h := P.perm.length_eq
  simp at h
  unfold size at hs
  omega

theorem inj {P : Pole} (hs : 4 ≤ size P) : Function.Injective (boundary P) := by
  obtain ⟨hl,hr⟩ := lens hs
  intro i j
  cases i <;> cases j <;> simp only [boundary,row] <;> grind

theorem boundary_degree {P : Pole} (hs : 4 ≤ size P) {f : E → C} (h : valid P f) (v : E) :
    (degree v (links P f) = 1 ↔ f v ≠ r ∧ ∃ i, v = boundary P i) ∧ degree v (links P f) ≤ 2 := by
  have he : (∃ i, v = boundary P i) ↔
      v = t 0 ∨ v = t P.long.length ∨ v = u 0 ∨ v = u P.short.length ∨ v = s 0 := by
    constructor
    · rintro ⟨i,rfl⟩; cases i <;> simp [boundary,row]
    · rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨A,rfl⟩
      · exact ⟨B,rfl⟩
      · exact ⟨D,rfl⟩
      · exact ⟨F,rfl⟩
      · exact ⟨S,rfl⟩
  rw [total h,he]
  obtain ⟨hl,hr⟩ := lens hs
  cases v with
  | t i =>
    rw [rim_in _ _ _ _ (by intro a b; simp),rim_out _ _ _ u (by simp),
        sp_out _ _ (by simp),sp_out _ _ (by simp)]
    simp; split_ifs <;> grind
  | u i =>
    rw [rim_out _ _ _ t (by simp),rim_in _ _ _ _ (by intro a b; simp),
        sp_out _ _ (by simp),sp_out _ _ (by simp)]
    simp; split_ifs <;> grind
  | s i =>
    have hnd := P.perm.nodup_iff.mp P.uniq
    simp only [List.nodup_cons] at hnd
    rw [rim_out _ _ _ t (by simp),rim_out _ _ _ u (by simp),
        sp_in _ _ P.uniq,sp_in _ _ hnd.2]
    simp [P.perm.mem_iff]; split_ifs <;> grind

def swap : C → C | r => r | g => b | b => g

def paint (f : E → C) (h : E → Bool) (x : E) := if h x then swap (f x) else f x

theorem preserve {f : E → C} {h : E → Bool} {T : ℕ → E} {i : ℕ} {l : List ℕ}
    (ht : trace f T i l) (hc : Closed (edges f T i l) h) : trace (paint f h) T i l := by
  have local_swap : ∀ (x y z : C) (a c d : Bool), Tri x y z →
      (if x = r then c = d else if y = r then a = d else a = c) →
      Tri (if a then swap x else x) (if c then swap y else y) (if d then swap z else z) := by
    decide
  induction l generalizing i with
  | nil => trivial
  | cons j l ih =>
    rw [trace] at ht ⊢
    rw [edges] at hc
    exact ⟨local_swap _ _ _ _ _ _ ht.1 (by
        have := hc _ List.mem_cons_self
        unfold link at this; split_ifs at * <;> exact this),
      ih ht.2 (fun p hp => hc p (List.mem_cons_of_mem _ hp))⟩

def word (i j k : I) : C := if k = i then r else if k = j then g else b
def has (P : Pole) (i j : I) := Fits P (word i j)

theorem recolour {P : Pole} {w : I → C} (hw : Fits P w) (g' : C → C) (hg : Function.Injective g') :
    Fits P (g' ∘ w) := by
  obtain ⟨f,⟨h1,h2⟩,rfl⟩ := fits_iff.mp hw
  have ok {T : ℕ → E} {i : ℕ} {l : List ℕ} (ht : trace f T i l) : trace (g' ∘ f) T i l := by
    induction l generalizing i with
    | nil => trivial
    | cons j l ih =>
      rw [trace] at ht ⊢
      exact ⟨by simpa [Tri,hg.eq_iff] using ht.1, ih ht.2⟩
  exact fits_iff.mpr ⟨g' ∘ f,⟨ok h1,ok h2⟩,rfl⟩

theorem symm {P : Pole} {i j : I} (ne : i ≠ j) (h : has P i j) : has P j i := by
  let ex : C → C | r => g | g => r | b => b
  have he : Function.Injective ex := by intro x y; cases x <;> cases y <;> decide
  have hw : word j i = ex ∘ word i j := by
    funext k
    simp only [Function.comp_apply,word]
    split_ifs <;> first | rfl | grind
  unfold has
  rw [hw]
  exact recolour h ex he

-- Hold the red singleton i fixed. Swap green and blue on the chain
-- from the green singleton j to one of the three blue positions.
theorem kempe {P : Pole} (hs : 4 ≤ size P) {i j : I} (ne : i ≠ j) (hm : has P i j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ has P i k := by
  obtain ⟨f,hf,hw⟩ := fits_iff.mp hm
  obtain ⟨a,c,d,dist,cover⟩ : ∃ a c d : I,
      (i ≠ a ∧ i ≠ c ∧ i ≠ d ∧ j ≠ a ∧ j ≠ c ∧ j ≠ d ∧ a ≠ c ∧ a ≠ d ∧ c ≠ d) ∧
        ∀ x : I, x = i ∨ x = j ∨ x = a ∨ x = c ∨ x = d := by
    revert ne
    -- All five labels, with the two specified ones first.
    exact (by decide : ∀ i j : I, i ≠ j → ∃ a c d : I,
      (i ≠ a ∧ i ≠ c ∧ i ≠ d ∧ j ≠ a ∧ j ≠ c ∧ j ≠ d ∧ a ≠ c ∧ a ≠ d ∧ c ≠ d) ∧
        ∀ x : I, x = i ∨ x = j ∨ x = a ∨ x = c ∨ x = d) i j
  let p := boundary P
  have val (x) : f (p x) = word i j x := congrFun hw x
  have en : Ends (links P f) (p j) (p a) (p c) (p d) := by
    intro v
    obtain ⟨eq,le⟩ := boundary_degree hs hf v
    have mem : (f v ≠ r ∧ ∃ x, v = boundary P x) ↔ v = p j ∨ v = p a ∨ v = p c ∨ v = p d := by
      constructor
      · rintro ⟨hv,x,rfl⟩
        rcases cover x with rfl|rfl|rfl|rfl|rfl
        · exact False.elim (hv (by simpa [word,p] using val x))
        all_goals simp [p]
      · rintro (rfl|rfl|rfl|rfl)
        all_goals refine ⟨by rw [val]; simp [word]; grind, _,rfl⟩
    rw [mem] at eq
    grind
  have ii {x y : I} (hn : x ≠ y) : p x ≠ p y := (inj hs).ne hn
  obtain ⟨h,hc,hj,he⟩ := chain _ _ _ _ _ en (ii dist.2.2.2.1)
    (ii dist.2.2.2.2.1) (ii dist.2.2.2.2.2.1) (ii dist.2.2.2.2.2.2.1)
    (ii dist.2.2.2.2.2.2.2.1) (ii dist.2.2.2.2.2.2.2.2)
  have vf : valid P (paint f h) :=
    ⟨preserve hf.1 (fun v hv => hc v (List.mem_append_left _ hv)),
     preserve hf.2 (fun v hv => hc v (List.mem_append_right _ hv))⟩
  obtain ⟨k,ki,kj,key⟩ : ∃ k, k ≠ i ∧ k ≠ j ∧
      ∀ x, x ≠ i → (h (p x) = true ↔ x = j ∨ x = k) := by
    rcases he with he|he|he
    · exact ⟨a,by grind,by grind,by
        intro x hx
        have := cover x
        grind⟩
    · exact ⟨c,by grind,by grind,by
        intro x hx
        have := cover x
        grind⟩
    · exact ⟨d,by grind,by grind,by
        intro x hx
        have := cover x
        grind⟩
  refine ⟨k,ki,kj,fits_iff.mpr ⟨_,vf,?_⟩⟩
  funext x
  change paint f h (p x) = _
  rw [paint,val]
  simp only [word]
  split_ifs <;> first | rfl | grind

/-! ### Normal forms of boundary colourings -/
def mark (d x : C) : ℕ := if x = d then 0 else 1

def score (d : C) : List C → ℕ
 | [] => 0
 | x::l => mark d x + score d l

theorem score_eq (d : C) {l m : List C} (h : l.Perm m) : score d l = score d m := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [score,ih]
  | swap => simp [score, Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem even_walk (d : C) (x y : C) (l : List C) (h : walk x l y) :
    (mark d x + mark d y + score d l) % 2 = 0 := by
  induction l generalizing x with
  | nil =>
    simp [walk] at h; subst y; rw [score]; omega
  | cons z l ih =>
    simp [walk] at h
    have := ih _ h.2
    have base : ∀ a c e : C, a ≠ c → mark e a + mark e c + mark e (third a c) = 2 := by decide
    have := base x z d h.1
    rw [score]; omega

def parity (w : I → C) (d : C) :=
   (mark d (w A) + mark d (w B) + mark d (w D) + mark d (w F) + mark d (w S)) % 2

theorem even_boundary {P : Pole} {w : I → C} (h : Fits P w) (d : C) : parity w d = 0 := by
  obtain ⟨z,hz,h1,h2⟩ := h
  have p := even_walk d _ _ _ h1
  have q := even_walk d _ _ _ h2
  rw [score_eq d (P.perm.map z),List.map_cons,hz,score] at p
  unfold parity
  omega

def iden (a c x : C) : C := if x = a then r else if x = c then g else b

def normal (w : I → C) (i j : I) := i ≠ j ∧ w i ≠ w j ∧ ∀ k, iden (w i) (w j) (w k) = word i j k
instance (w i j) : Decidable (normal w i j) := by unfold normal; infer_instance

set_option maxHeartbeats 6000000 in
theorem finite_normal : ∀ a c d e f : C, parity (row a c d e f) r = 0 →
    parity (row a c d e f) g = 0 → ∃ i j, normal (row a c d e f) i j := by
  decide +kernel

theorem normalize {P : Pole} {w : I → C} (h : Fits P w) :
    ∃ i j, i ≠ j ∧ ∃ f : C → C, Function.Injective f ∧ f ∘ w = word i j := by
  have eta : row (w A) (w B) (w D) (w F) (w S) = w := by funext x; cases x <;> rfl
  have u := finite_normal (w A) (w B) (w D) (w F) (w S)
  rw [eta] at u
  obtain ⟨i,j,ne,neq,val⟩ := u (even_boundary h r) (even_boundary h g)
  have ik : ∀ a c x y, a ≠ c → iden a c x = iden a c y → x = y := by decide
  exact ⟨i,j,ne,iden (w i) (w j),fun _ _ => ik _ _ _ _ neq,funext val⟩

def turn (f : Bool) : I → I := row D F (if f then B else A) (if f then A else B) S

theorem turn_word (f : Bool) (i j : I) : across f (word i j) = word (turn f i) (turn f j) := by
  funext k
  exact (by decide : ∀ f i j k, across f (word i j) k = word (turn f i) (turn f j) k) f i j k

theorem meet {P Q : Pole} {f : Bool} (h : Joint P Q f) :
    ∃ i j, i ≠ j ∧ has P i j ∧ has Q (turn f i) (turn f j) := by
  obtain ⟨w,hw,hv⟩ := h
  obtain ⟨i,j,hij,g',hg,he⟩ := normalize hw
  refine ⟨i,j,hij,?_,?_⟩
  · rw [has,← he]; exact recolour hw _ hg
  · rw [has,← turn_word,← he]
    have eq : across f (g' ∘ w) = g' ∘ across f w := by funext k; cases k <;> cases f <;> rfl
    rw [eq]; exact recolour hv _ hg

theorem separate {P Q : Pole} (h : ¬ Joint P Q false) {i j : I} (hp : has P i j) :
    ¬ has Q (turn false i) (turn false j) := by
  intro hq
  exact h ⟨_,hp,by rw [turn_word]; exact hq⟩

def alt (a : C) (n : ℕ) := if n % 2 = 0 then a else third a g

theorem uniform (a : C) (ha : a ≠ g) (l : List ℕ) :
    walk a (l.map (fun _ => g)) (alt a l.length) := by
  induction l generalizing a with
  | nil => simp [alt,walk]
  | cons i l ih =>
    have h : third a g ≠ g := by cases a <;> decide
    have eq : alt a (i::l).length = alt (third a g) l.length := by
      rw [List.length_cons]; unfold alt
      have hh : third (third a g) g = a := by cases a <;> first | rfl | contradiction
      rw [hh]; split_ifs <;> first | rfl | omega
    rw [eq]
    simpa [walk,ha] using ih _ h

theorem constants (P : Pole) :
    (size P % 2 = 0 → has P A S ∧ has P B S) ∧ (size P % 2 = 1 → has P D S ∧ has P F S) := by
  have len := P.perm.length_eq
  rw [List.length_cons] at len
  unfold size
  have ub := uniform b (by decide)
  have ur := uniform r (by decide)
  constructor
  · intro hs
    have hl : P.long.length % 2 = 1 := by omega
    have e := ub P.short
    have a := ur P.long
    have c := ub P.long
    simp only [alt,hs,hl,third,ite_true,ite_false,Nat.one_ne_zero] at a c e
    exact ⟨⟨fun _ => g,rfl,a,e⟩,⟨fun _ => g,rfl,c,e⟩⟩
  · intro hs
    have hl : P.long.length % 2 = 0 := by omega
    have e := ub P.long
    have a := ur P.short
    have c := ub P.short
    simp only [alt,hs,hl,third,ite_true,ite_false,Nat.one_ne_zero] at a c e
    exact ⟨⟨fun _ => g,rfl,e,a⟩,⟨fun _ => g,rfl,e,c⟩⟩

/-! ### Small caps and the two noncritical replacements -/
-- Short lengths 0 to 3: caps to test by minimality.
-- Short lengths 1 and 4: candidate witnesses after deletion.
def cap0 : Pole := ⟨[0],[],.refl _,by simp⟩
def cap1 : Pole := ⟨[0,1],[1],.refl _,by simp⟩
def cap2 : Pole := ⟨[1,0,2],[1,2],.swap _ _ _,by simp⟩
def cap3 : Pole := ⟨[2,0,1,3],[1,2,3],by
  apply List.Perm.trans (List.Perm.swap 0 2 _)
  exact .cons _ (.swap _ _ _),by simp⟩
def cap4 : Pole := ⟨[0,3,1,4,2],[1,2,3,4],by
  apply List.Perm.cons
  apply List.Perm.trans (List.Perm.swap 1 3 _)
  apply List.Perm.cons
  apply List.Perm.trans (List.Perm.cons 3 (List.Perm.swap 2 4 []))
  exact .swap _ _ _,by simp⟩

def cap (n : ℕ) := match n with
 | 0 => cap0
 | 1 => cap1
 | 2 => cap2
 | _ => cap3

-- Upper bounds for the singleton pairs, needed only for distinct i,j.
def caps (n : ℕ) (i j : I) :=
  if n = 0 then (i = A ∨ i = B ∨ i = S) ∧ (j = A ∨ j = B ∨ j = S)
  else if n = 1 then (i = A ∨ i = S) ∧ (j = D ∨ j = F) ∨ (j = A ∨ j = S) ∧ (i = D ∨ i = F)
  else if n = 2 then (i = A ∧ (j = D ∨ j = S)) ∨ (i = B ∧ (j = F ∨ j = S)) ∨
        (j = A ∧ (i = D ∨ i = S)) ∨ (j = B ∧ (i = F ∨ i = S)) ∨
        (i = D ∧ j = F) ∨ (i = F ∧ j = D)
  else ((i = A ∨ i = B ∨ i = D) ∧ (j = A ∨ j = B ∨ j = D)) ∨
        ((i = D ∨ i = F ∨ i = S) ∧ (j = D ∨ j = F ∨ j = S))

instance (n : ℕ) (i j : I) : Decidable (caps n i j) := by
  unfold caps
  split_ifs <;> infer_instance

def test (i j : I) (l m : List C) :=
  walk (word i j A) l (word i j B) && walk (word i j D) m (word i j F)

theorem table (n : ℕ) {i j : I} (h : has (cap n) i j) : caps n i j := by
  obtain ⟨z,hz,h1,h2⟩ := h
  have t := Bool.and_eq_true_iff.mpr ⟨h1,h2⟩
  cases n with
  | zero =>
    exact (by decide +kernel : ∀ i j, test i j [word i j S] [] → caps 0 i j)
      i j (by rw [← hz]; exact t)
  | succ n =>
    cases n with
    | zero =>
      exact (by decide +kernel : ∀ i j x, test i j [word i j S,x] [x] → caps 1 i j)
        i j (z 1) (by rw [← hz]; exact t)
    | succ n =>
      cases n with
      | zero =>
        exact (by decide +kernel : ∀ i j x y, test i j [x,word i j S,y] [x,y] → caps 2 i j)
          i j (z 1) (z 2) (by rw [← hz]; exact t)
      | succ n =>
        exact (by decide +kernel : ∀ i j x y v,
          test i j [y,word i j S,x,v] [x,y,v] → caps 3 i j)
          i j (z 1) (z 2) (z 3) (by rw [← hz]; exact t)

-- Deleting the first two vertices only relaxes the colouring constraints.
theorem drop_two {x y : C} {l : List C} (h : walk x l y) : ∃ t, walk t (l.drop 2) y := by
  cases l with
  | nil => exact ⟨x,h⟩
  | cons a l =>
    simp [walk] at h
    cases l with
    | nil => exact ⟨_,h.2⟩
    | cons c l =>
      have v := h.2
      simp only [walk,Bool.and_eq_true] at v
      exact ⟨_,v.2⟩

theorem smaller {P Q : Pole} {f : Bool} {n : ℕ} (length : 2 ≤ Q.long.length)
    (lo : 3 ≤ size P + size Q + 1) (lt : size P + size Q + 1 < n)
    (mod : (size P + size Q + 1) % 4 = 1) (bad : ¬ AfterDeletion P Q f) :
    SmallerNoncritical n := by
  refine ⟨P,Q,f,length,lo,lt,mod,?_,bad⟩
  rintro ⟨w,hw,z,hz,h1,h2⟩
  obtain ⟨x,hx⟩ := drop_two h1
  cases f <;> exact bad ⟨w,hw,z,x,hz,by rw [List.map_drop]; exact hx,h2⟩

def straddle (i j : I) := i = A ∨ i = B ∨ j = A ∨ j = B

theorem restore1 {P : Pole} (h : AfterDeletion P cap1 false) :
    ∃ i j, i ≠ j ∧ has P i j ∧ straddle i j := by
  obtain ⟨w,hw,z,_,_,_,h2⟩ := h
  obtain ⟨i,j,ne,f,hf,eq⟩ := normalize hw
  change walk (w A) [z 1] (w B) = true at h2
  have key : ∀ a c d, walk a [d] c → a ≠ c := by decide
  have neq : word i j A ≠ word i j B := by rw [← eq]; exact hf.ne (key _ _ _ h2)
  refine ⟨i,j,ne,by rw [has,← eq]; exact recolour hw _ hf,?_⟩
  unfold straddle
  unfold word at neq
  grind

-- After deleting the first two long vertices of cap4, the three
-- remaining long vertices and all four short vertices constrain the
-- colours a,c at the short ends and d at the surviving long end.
set_option maxHeartbeats 6000000 in
theorem residual : ∀ a c d x i j k l : C,
    walk x [i,l,j] d → walk a [i,j,k,l] c → a = c ∨ (d ≠ a ∧ d ≠ c) := by
  decide +kernel

theorem restore4 {P : Pole} (flip : Bool) (h : AfterDeletion P cap4 flip) :
    ∃ i j, i ≠ j ∧ has P i j ∧
       (word i j A = word i j B ∨ (across flip (word i j) B ≠ word i j A ∧ across flip (word i j) B ≠ word i j B)) := by
  obtain ⟨w,hw,z,x,_,h1,h2⟩ := h
  obtain ⟨i,j,ne,f,hf,eq⟩ := normalize hw
  have u := residual (w A) (w B) (across flip w B) x (z 1) (z 2) (z 3) (z 4) h1 h2
  exact ⟨i,j,ne,by rw [has,← eq]; exact recolour hw _ hf,by cases flip <;> simpa [← eq,hf.eq_iff,across,row] using u⟩

/-! ### The five-label calculation -/
-- Use one atom per unordered pair. Expand the small propositional
-- arguments explicitly so grind need not instantiate quantifiers.
def up (P : Pole) : I → I → Prop
  | B, A => has P A B
  | D, A => has P A D
  | F, A => has P A F
  | S, A => has P A S
  | D, B => has P B D
  | F, B => has P B F
  | S, B => has P B S
  | F, D => has P D F
  | S, D => has P D S
  | S, F => has P F S
  | i, j => has P i j

theorem ord (P : Pole) (i j : I) : up P i j ↔ has P i j := by
  cases i <;> cases j <;> first | rfl | exact ⟨symm (by decide),symm (by decide)⟩

abbrev Rel := I → I → Prop

def someEdge (H : Rel) (T : Rel) : Prop :=
  (H A B ∧ (T A B ∨ T B A)) ∨
  (H A D ∧ (T A D ∨ T D A)) ∨
  (H A F ∧ (T A F ∨ T F A)) ∨
  (H A S ∧ (T A S ∨ T S A)) ∨
  (H B D ∧ (T B D ∨ T D B)) ∨
  (H B F ∧ (T B F ∨ T F B)) ∨
  (H B S ∧ (T B S ∨ T S B)) ∨
  (H D F ∧ (T D F ∨ T F D)) ∨
  (H D S ∧ (T D S ∨ T S D)) ∨
  (H F S ∧ (T F S ∨ T S F))

theorem extractPair {P : Pole} {T : Rel} (h : ∃ i j, i ≠ j ∧ has P i j ∧ T i j) :
    someEdge (up P) T := by
  obtain ⟨i,j,ne,hp,h⟩ := h
  have hh := (ord P i j).mpr hp
  cases i <;> cases j <;> try contradiction
  all_goals
    unfold someEdge
    repeat' first | (exact ⟨hh, Or.inl h⟩) | (exact ⟨hh, Or.inr h⟩) |
      (exact Or.inl ⟨hh, Or.inl h⟩) | (exact Or.inl ⟨hh, Or.inr h⟩) | right

def noLeaf (H : Rel) : Prop :=
  (H A B → H A D ∨ H A F ∨ H A S) ∧
  (H A D → H A B ∨ H A F ∨ H A S) ∧
  (H A F → H A B ∨ H A D ∨ H A S) ∧
  (H A S → H A B ∨ H A D ∨ H A F) ∧
  (H B A → H B D ∨ H B F ∨ H B S) ∧
  (H B D → H B A ∨ H B F ∨ H B S) ∧
  (H B F → H B A ∨ H B D ∨ H B S) ∧
  (H B S → H B A ∨ H B D ∨ H B F) ∧
  (H D A → H D B ∨ H D F ∨ H D S) ∧
  (H D B → H D A ∨ H D F ∨ H D S) ∧
  (H D F → H D A ∨ H D B ∨ H D S) ∧
  (H D S → H D A ∨ H D B ∨ H D F) ∧
  (H F A → H F B ∨ H F D ∨ H F S) ∧
  (H F B → H F A ∨ H F D ∨ H F S) ∧
  (H F D → H F A ∨ H F B ∨ H F S) ∧
  (H F S → H F A ∨ H F B ∨ H F D) ∧
  (H S A → H S B ∨ H S D ∨ H S F) ∧
  (H S B → H S A ∨ H S D ∨ H S F) ∧
  (H S D → H S A ∨ H S B ∨ H S F) ∧
  (H S F → H S A ∨ H S B ∨ H S D)

theorem leaf {P : Pole} (hs : 4 ≤ size P) : noLeaf (up P) := by
  unfold noLeaf
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro hm
    have hh := (ord P _ _).mp hm
    obtain ⟨k,ki,kj,h⟩ := kempe hs (by decide) hh
    have r := (ord P _ k).mpr h
    cases k <;> first | contradiction | tauto

def separateMasks (H K : Rel) :=
  (H A B → ¬ K (turn false A) (turn false B)) ∧
  (H A D → ¬ K (turn false A) (turn false D)) ∧
  (H A F → ¬ K (turn false A) (turn false F)) ∧
  (H A S → ¬ K (turn false A) (turn false S)) ∧
  (H B D → ¬ K (turn false B) (turn false D)) ∧
  (H B F → ¬ K (turn false B) (turn false F)) ∧
  (H B S → ¬ K (turn false B) (turn false S)) ∧
  (H D F → ¬ K (turn false D) (turn false F)) ∧
  (H D S → ¬ K (turn false D) (turn false S)) ∧
  (H F S → ¬ K (turn false F) (turn false S))

theorem apart {P Q : Pole} (h : ¬ Joint P Q false) : separateMasks (up P) (up Q) := by
  have hh (i j : I) (h1 : up P i j) (h2 : up Q (turn false i) (turn false j)) : False :=
    separate h ((ord P i j).mp h1) ((ord Q _ _).mp h2)
  exact ⟨hh A B,hh A D,hh A F,hh A S,hh B D,hh B F,hh B S,hh D F,hh D S,hh F S⟩

def twice (H : Rel) := someEdge H (fun i j => H (turn true i) (turn true j))

theorem doubled {P : Pole} (h : Joint P P true) : twice (up P) := by
  obtain ⟨i,j,ne,hp,hq⟩ := meet h
  exact extractPair ⟨i,j,ne,hp,(ord _ _ _).mpr hq⟩

def testCaps (H : Rel) (n : ℕ) :=
  someEdge H (fun i j => caps n (turn false i) (turn false j)) ∧
  someEdge H (fun i j => caps n (turn true i) (turn true j)) ∧
  someEdge H (fun i j => caps n (turn true (turn true (turn true i))) (turn true (turn true (turn true j))))

-- For the third test, glue the other way round. The inverse of
-- 1 -> 3 -> 2 -> 4 -> 1 is its cube.

theorem capped {P : Pole} {n N : ℕ} (hm : Minimum N) (lo : 3 ≤ size P + n + 1)
    (lt : size P + n + 1 < N) (mod : (size P + n + 1) % 4 = 3) (sm : n ≤ 3) :
    testCaps (up P) n := by
  have s : size (cap n) = n := by
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl|rfl|rfl|rfl <;> rfl
  have good (f : Bool) := hm P (cap n) f (by omega) (by omega) (by omega)
  obtain ⟨i,j,ne,hp,hq⟩ := meet (good false)
  obtain ⟨a,c,ne',hp',hq'⟩ := meet (good true)
  obtain ⟨v,w,neq,hq'',hp''⟩ := meet (hm (cap n) P true (by omega) (by omega) (by omega))
  have inv (x : I) : turn true (turn true (turn true (turn true x))) = x := by cases x <;> rfl
  refine ⟨extractPair ⟨i,j,ne,hp,table _ hq⟩,extractPair ⟨a,c,ne',hp',table _ hq'⟩,
    extractPair ⟨turn true v,turn true w,?_,hp'',?_⟩⟩
  · intro e; exact neq (by rw [← inv v,e,inv])
  · rw [inv,inv]; exact table _ hq''

def survive (H : Rel) (f : Bool) :=
  someEdge H (fun i j => word i j A = word i j B ∨
    (across f (word i j) B ≠ word i j A ∧ across f (word i j) B ≠ word i j B))

set_option maxHeartbeats 4000000 in
theorem even_logic (P Q : Pole) (p : noLeaf (up P)) (q : noLeaf (up Q))
    (cp : has P A S ∧ has P B S) (cq : has Q A S ∧ has Q B S)
    (sep : separateMasks (up P) (up Q))
    (c2 : testCaps (up P) 2) (c0 : testCaps (up Q) 0)
    (s1 : survive (up P) false) (s2 : survive (up P) true) : False := by
  simp [separateMasks,noLeaf,survive,testCaps,someEdge,up,turn,row,across,word,caps] at p q sep c2 c0 s1 s2
  grind only

set_option maxHeartbeats 4000000 in
theorem odd_logic (P Q : Pole) (p : noLeaf (up P)) (q : noLeaf (up Q))
    (cp : has P D S ∧ has P F S) (cq : has Q D S ∧ has Q F S)
    (sep : separateMasks (up P) (up Q)) (double : twice (up P) ∨ twice (up Q))
    (cc : testCaps (up P) 1 ∧ testCaps (up Q) 1 ∨
      testCaps (up P) 3 ∧ testCaps (up Q) 3 ∧
      someEdge (up P) straddle ∧ someEdge (up Q) straddle) : False := by
  simp [separateMasks,noLeaf,twice,straddle,testCaps,someEdge,up,turn,row,caps] at p q sep double cc
  rcases cc with cc|cc <;> rcases double with dd|dd <;> grind only

theorem even_result {P Q : Pole} (p : 4 ≤ size P) (q : 4 ≤ size Q)
    (r0 : size P % 4 = 0) (r2 : size Q % 4 = 2)
    (snark : ¬ Joint P Q false) (mi : Minimum (size P + size Q + 1)) :
    SmallerNoncritical (size P + size Q + 1) := by
  by_contra hn
  have sv (f : Bool) : survive (up P) f := by
    have cs : size cap4 = 4 := rfl
    have h : AfterDeletion P cap4 f :=
      Classical.byContradiction fun neg => hn (smaller (by decide : 2 ≤ cap4.long.length)
        (by omega) (by omega) (by omega) neg)
    exact extractPair (restore4 f h)
  exact even_logic P Q (leaf p) (leaf q) ((constants P).1 (by omega))
    ((constants Q).1 (by omega)) (apart snark)
    (capped mi (by omega) (by omega) (by omega) (by decide))
    (capped mi (by omega) (by omega) (by omega) (by decide)) (sv false) (sv true)

/-- In split coordinates: in a smallest permutation snark of order six modulo
eight, an unequal five-cut with at least nine vertices on both sides forces
a smaller noncritical permutation snark of order two modulo eight. -/
theorem unbalanced_five_cut (P Q : Pole) (p : 4 ≤ size P) (q : 4 ≤ size Q)
    (neq : size P ≠ size Q) (res : (size P + size Q + 1) % 4 = 3)
    (snark : ¬ Joint P Q false) (mi : Minimum (size P + size Q + 1)) :
    SmallerNoncritical (size P + size Q + 1) := by
  by_cases a : size P % 4 = 0
  · exact even_result p q a (by omega) snark mi
  by_cases b : size Q % 4 = 0
  · have rev : ¬ Joint Q P false := by
      rintro ⟨w,h1,h2⟩
      have e : across false (across false w) = w := by funext i; cases i <;> rfl
      exact snark ⟨_,h2,by rw [e]; exact h1⟩
    rw [Nat.add_comm (size P) (size Q)] at mi ⊢
    exact even_result q p b (by omega) rev mi
  by_contra hn
  have double : twice (up P) ∨ twice (up Q) := by
    rcases lt_or_gt_of_ne neq with h|h
    · exact Or.inl (doubled (mi P P true (by omega) (by omega) (by omega)))
    · exact Or.inr (doubled (mi Q Q true (by omega) (by omega) (by omega)))
  apply odd_logic P Q (leaf p) (leaf q) ((constants P).2 (by omega))
    ((constants Q).2 (by omega)) (apart snark) double
  by_cases r1 : size P % 4 = 1
  · left
    exact ⟨capped mi (by omega) (by omega) (by omega) (by decide),
      capped mi (by omega) (by omega) (by omega) (by decide)⟩
  right
  have sv (T : Pole) (h : T = P ∨ T = Q) : someEdge (up T) straddle := by
    have cs : size cap1 = 1 := rfl
    have col : AfterDeletion T cap1 false :=
      Classical.byContradiction fun neg => hn (smaller (by decide : 2 ≤ cap1.long.length)
        (by rcases h with rfl|rfl <;> omega)
        (by rcases h with rfl|rfl <;> omega)
        (by rcases h with rfl|rfl <;> omega) neg)
    exact extractPair (restore1 col)
  exact ⟨capped mi (by omega) (by omega) (by omega) (by decide),
    capped mi (by omega) (by omega) (by omega) (by decide),
    sv P (Or.inl rfl), sv Q (Or.inr rfl)⟩

/-! ### Two ordered cycles with an arbitrary perfect matching

Each vertex is indexed by the name of its spoke. In each list the edges
of the cycle run from each item to the next, including last to first.
To colour, choose one colour per spoke; at every vertex, the incoming
rim colour and spoke colour force the outgoing rim colour (tri_iff).
After deleting the first two consecutive vertices of the second cycle,
its remaining path has free end colours. Spokes formerly incident with
the deleted vertices impose constraints only on the first cycle.
-/

def Rims (a b : List ℕ) : Prop := 3 ≤ a.length ∧ a.Nodup ∧ a.Perm b

def Ring (a : List ℕ) (z : ℕ → C) := ∃ x, walk x (a.map z) x

def Colourable (a b : List ℕ) := ∃ z, Ring a z ∧ Ring b z

def Deleted (a b : List ℕ) :=
  ∃ z, Ring a z ∧ ∃ x y, walk x ((b.drop 2).map z) y

-- n denotes rim length, so order is 2*n. We require that every
-- smaller candidate in the missing residue is colourable.
def FirstAt (n : ℕ) : Prop :=
  ∀ a b, Rims a b → a.length < n → a.length % 4 = 3 → Colourable a b

-- A noncritical witness in the known residue. The specific pair
-- whose removal leaves it uncolourable is part of these coordinates.
def WitnessBelow (n : ℕ) : Prop :=
  ∃ a b, Rims a b ∧ a.length < n ∧ a.length % 4 = 1 ∧ ¬ Colourable a b ∧ ¬ Deleted a b

theorem walk_append {x y : C} {a b : List C} :
    walk x (a ++ b) y ↔ ∃ z, walk x a z ∧ walk z b y := by
  induction a generalizing x with
  | nil => simp [walk]
  | cons c a ih => simp only [List.cons_append, walk, Bool.and_eq_true, bne_iff_ne, ih]; grind

theorem backwards {x y : C} {a : List C} (h : walk x a y) : walk y a.reverse x := by
  induction a generalizing x with
  | nil => simp [walk] at h; simp [walk,h]
  | cons c a ih =>
    simp [walk] at h
    rw [List.reverse_cons, walk_append]
    refine ⟨_, ih h.2, ?_⟩
    exact (by decide : ∀ i j : C, i ≠ j → walk (third i j) [j] i) _ _ h.1

theorem walk_reverse {x y : C} {a : List C} : walk x a.reverse y ↔ walk y a x := by
  exact ⟨fun h => by simpa using backwards h, backwards⟩

theorem ring_append {z : ℕ → C} {a b : List ℕ} :
    Ring (a ++ b) z ↔ ∃ x y, walk x (a.map z) y ∧ walk y (b.map z) x := by
  simp only [Ring,List.map_append,walk_append]

-- Relabel the two poles apart, keeping the cut spoke shared.
def leftId (i : ℕ) := 2*i
def rightId (i : ℕ) := if i = 0 then 0 else 2*i+1

def oriented (f : Bool) (a : List ℕ) := if f then a else a.reverse

def top (P Q : Pole) := P.long.map leftId ++ (Q.short.map rightId).reverse
def bottom (P Q : Pole) (f : Bool) := Q.long.map rightId ++ oriented f (P.short.map leftId)

theorem top_length (P Q : Pole) : (top P Q).length = size P + size Q + 1 := by
  have := P.perm.length_eq
  simp [top,size] at *
  omega

theorem top_perm (P Q : Pole) (f : Bool) : (top P Q).Perm (bottom P Q f) := by
  have a : (P.long.map leftId).Perm (0 :: P.short.map leftId) := P.perm.map _
  have b : (Q.long.map rightId).Perm (0 :: Q.short.map rightId) := Q.perm.map _
  have c : (oriented f (P.short.map leftId)).Perm (P.short.map leftId) := by
    cases f
    · exact List.reverse_perm _
    · exact .refl _
  have h := a.append (List.reverse_perm (Q.short.map rightId))
  apply h.trans
  apply List.Perm.trans _ (b.append c).symm
  rw [List.cons_append,List.cons_append]
  exact .cons _ List.perm_append_comm

theorem top_nodup (P Q : Pole) : (top P Q).Nodup := by
  have pa := P.uniq.map (show Function.Injective leftId by intro i j; unfold leftId; omega)
  have hn := List.nodup_cons.mp (Q.perm.nodup_iff.mp Q.uniq)
  have qb := hn.2.map (show Function.Injective rightId by
    intro i j h; unfold rightId at h; split_ifs at h <;> omega)
  rw [top,List.nodup_append]
  refine ⟨pa,by simpa using qb,?_⟩
  intro i hi j hj eq
  subst j
  rw [List.mem_reverse] at hj
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hj
  have vn : v ≠ 0 := by rintro rfl; exact hn.1 hv
  simp [leftId,rightId,vn] at eq
  omega

theorem joint_of_rings {P Q : Pole} {f : Bool}
    (h : Colourable (top P Q) (bottom P Q f)) : Joint P Q f := by
  obtain ⟨z,h,k⟩ := h
  obtain ⟨x,y,h1,h2⟩ := ring_append.mp h
  obtain ⟨u,v,k1,k2⟩ := ring_append.mp k
  rw [List.map_reverse, walk_reverse] at h2
  simp only [List.map_map] at h1 h2 k1
  cases f
  · simp only [oriented, Bool.false_eq_true, ite_false, List.map_reverse, walk_reverse, List.map_map] at k2
    exact ⟨row x y u v (z 0), ⟨z ∘ leftId,rfl,h1,k2⟩, ⟨z ∘ rightId,rfl,k1,h2⟩⟩
  · simp only [oriented, ite_true, List.map_map] at k2
    exact ⟨row x y v u (z 0), ⟨z ∘ leftId,rfl,h1,k2⟩, ⟨z ∘ rightId,rfl,k1,h2⟩⟩

theorem deletion_of_rings {P Q : Pole} {f : Bool} (len : 2 ≤ Q.long.length)
    (h : Deleted (top P Q) (bottom P Q f)) : AfterDeletion P Q f := by
  obtain ⟨z,h,x,y,k⟩ := h
  obtain ⟨u,v,h1,h2⟩ := ring_append.mp h
  rw [List.map_reverse, walk_reverse] at h2
  rw [bottom,List.drop_append_of_le_length (by simpa using len), List.map_append, walk_append] at k
  obtain ⟨c,k1,k2⟩ := k
  simp only [List.map_map] at h1 h2
  rw [← List.map_drop, List.map_map] at k1
  cases f
  · simp only [oriented, Bool.false_eq_true, ite_false, List.map_reverse, walk_reverse, List.map_map] at k2
    exact ⟨row u v y c (z 0), ⟨z ∘ leftId,rfl,h1,k2⟩, z ∘ rightId,x,rfl,k1,h2⟩
  · simp only [oriented, ite_true, List.map_map] at k2
    exact ⟨row u v c y (z 0), ⟨z ∘ leftId,rfl,h1,k2⟩, z ∘ rightId,x,rfl,k1,h2⟩

theorem minimum_of_first {n : ℕ} (hm : FirstAt n) : Minimum n := by
  intro P Q f lo lt md
  rw [← top_length] at lo lt md
  exact joint_of_rings (hm _ _ ⟨lo,top_nodup P Q,top_perm P Q f⟩ lt md)

theorem witness_of_smaller {n : ℕ} (h : SmallerNoncritical n) : WitnessBelow n := by
  obtain ⟨P,Q,f,len,lo,lt,md,h1,h2⟩ := h
  rw [← top_length] at lo lt md
  exact ⟨_,_,⟨lo,top_nodup P Q,top_perm P Q f⟩,lt,md,
    fun hc => h1 (joint_of_rings hc), fun hd => h2 (deletion_of_rings len hd)⟩

/-! ### Counting cut edges

The two Boolean functions on spoke names give the sides of each vertex.
Count transitions around each cycle and disagreements on the spokes.
-/

def step (x y : Bool) : ℕ := if x = y then 0 else 1

def travel (c : ℕ → Bool) (x y : Bool) : List ℕ → ℕ
  | [] => step x y
  | i :: l => step x (c i) + travel c (c i) y l

def rimCut (c : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | i :: l => travel c (c i) (c i) l

def crossing (c d : ℕ → Bool) (a : List ℕ) := a.filter (fun i => c i != d i)

def boundarySize (a b : List ℕ) (c d : ℕ → Bool) :=
  rimCut c a + rimCut d b + (crossing c d a).length

def countSide (c : ℕ → Bool) (a : List ℕ) (x : Bool) :=
  (a.filter fun i => c i == x).length

def shoreSize (a b : List ℕ) (c d : ℕ → Bool) (x : Bool) :=
  countSide c a x + countSide d b x

def OneSide (c : ℕ → Bool) (x : Bool) (a : List ℕ) := ∀ i ∈ a, c i = x

theorem travel_even (c : ℕ → Bool) (x y : Bool) (a : List ℕ) :
    travel c x y a % 2 = step x y := by
  induction a generalizing x with
  | nil => rw [travel]; unfold step; split <;> decide
  | cons i l ih =>
    rw [travel]
    have := ih (c i)
    unfold step at *
    cases x <;> cases y <;> cases h : c i <;> simp [h] at * <;> omega

theorem rim_even (c : ℕ → Bool) (a : List ℕ) : rimCut c a % 2 = 0 := by
  cases a <;> simp [rimCut, travel_even, step]

theorem uniform_of_zero {c : ℕ → Bool} {a : List ℕ} (h : rimCut c a = 0) :
    ∃ x, OneSide c x a := by
  have aux {x : Bool} (l : List ℕ) (e : travel c x x l = 0) : OneSide c x l := by
    induction l with
    | nil => simp [OneSide]
    | cons i l ih =>
      rw [travel] at e
      by_cases z : c i = x
      · simp [z,step] at e
        have := ih e
        simp [OneSide] at *; grind
      · rw [step, ite_eq_right (Ne.symm z)] at e; omega
  cases a with
  | nil => exact ⟨true,by simp [OneSide]⟩
  | cons i l =>
    have u := aux (x:=c i) l h
    exact ⟨c i,by simpa [OneSide] using u⟩

theorem one_change {c : ℕ → Bool} {x y : Bool} {a : List ℕ} (h : travel c x y a = 1) :
    ∃ u v, a = u ++ v ∧ OneSide c x u ∧ OneSide c y v := by
  induction a with
  | nil => exact ⟨[],[],rfl,by simp [OneSide],by simp [OneSide]⟩
  | cons i a ih =>
    rw [travel] at h
    by_cases z : c i = x
    · simp [step,z] at h
      obtain ⟨u,v,e,hu,hv⟩ := ih h
      exact ⟨i::u,v,by simp [e],by simpa [OneSide,z] using hu,hv⟩
    rw [step, ite_eq_right (Ne.symm z)] at h
    have h : travel c (c i) y a = 0 := by omega
    have eq := travel_even c (c i) y a
    have hy : c i = y := by rw [h] at eq; unfold step at eq; split at eq <;> grind
    refine ⟨[],i::a,rfl,by simp [OneSide],?_⟩
    have e : rimCut c (i::a) = 0 := by rw [rimCut,hy]; rwa [hy] at h
    obtain ⟨w,hw⟩ := uniform_of_zero e
    have := hw i List.mem_cons_self
    rwa [show w = y by grind] at hw

theorem two_changes {c : ℕ → Bool} {x : Bool} {a : List ℕ} (h : travel c x x a = 2) :
    ∃ u v w, a = u ++ v ++ w ∧ OneSide c x u ∧ OneSide c (!x) v ∧ OneSide c x w := by
  induction a with
  | nil => simp [travel,step] at h
  | cons i a ih =>
    rw [travel] at h
    by_cases z : c i = x
    · simp [step,z] at h
      obtain ⟨u,v,w,e,hu,hv,hw⟩ := ih h
      exact ⟨i::u,v,w,by simp [e],by simpa [OneSide,z] using hu,hv,hw⟩
    have iz : c i = (!x) := by cases x <;> cases h : c i <;> grind
    have ht : travel c (c i) x a = 1 := by rw [step,ite_eq_right (Ne.symm z)] at h; omega
    obtain ⟨u,v,e,hu,hv⟩ := one_change ht
    rw [iz] at hu
    exact ⟨[],i::u,v,by simp [e],by simp [OneSide],by simpa [OneSide,iz] using hu,hv⟩

theorem rotate_ring {z : ℕ → C} {a b : List ℕ} (h : Ring (a ++ b) z) : Ring (b ++ a) z := by
  obtain ⟨x,y,h1,h2⟩ := ring_append.mp h
  exact ring_append.mpr ⟨y,x,h2,h1⟩

structure Arcs (c : ℕ → Bool) (x : Bool) (a u v : List ℕ) : Prop where
  perm : a.Perm (u ++ v)
  ring : ∀ z, Ring (u ++ v) z → Ring a z
  first : OneSide c x u
  second : OneSide c (!x) v

theorem arcs {c : ℕ → Bool} {a : List ℕ} (h : rimCut c a = 2) (x : Bool) :
    ∃ u v, Arcs c x a u v := by
  cases a with
  | nil => simp [rimCut] at h
  | cons i a =>
    rw [rimCut] at h
    obtain ⟨u,v,w,e,hu,hv,hw⟩ := two_changes h
    subst a
    have key : Arcs c (c i) (i::(u ++ v ++ w)) (w ++ (i::u)) v := by
      change Arcs _ _ (((i::u) ++ v) ++ w) _ _
      refine ⟨?_,?_,?_,hv⟩
      · rw [List.append_assoc w]; exact List.perm_append_comm
      · intro z hz; rw [List.append_assoc w] at hz; exact rotate_ring hz
      · simp [OneSide] at *; grind
    by_cases z : c i = x
    · exact ⟨_,_,z ▸ key⟩
    have y : x = (!c i) := by cases x <;> cases e : c i <;> grind
    rw [y]
    exact ⟨v,w ++ (i::u),key.perm.trans List.perm_append_comm,
      fun z h => key.ring z (rotate_ring h),key.second,by simpa using key.first⟩

theorem small_if_uniform {a b : List ℕ} {c d : ℕ → Bool} {x : Bool}
    (h : a.Perm b) (e : OneSide c x a) :
    shoreSize a b c d (!x) = (crossing c d a).length := by
  unfold shoreSize countSide crossing
  rw [← (h.filter (fun i => d i == (!x))).length_eq]
  clear h
  induction a with
  | nil => rfl
  | cons i a ih =>
    have ei := e i List.mem_cons_self
    have eh := ih (fun j hj => e j (List.mem_cons_of_mem _ hj))
    cases x <;> cases z : d i <;> simp [ei,z] at * <;> omega

theorem cut_shape {a b : List ℕ} {c d : ℕ → Bool}
    (hp : a.Perm b) (cut : boundarySize a b c d = 5)
    (big : ∀ x, 9 ≤ shoreSize a b c d x) :
    rimCut c a = 2 ∧ rimCut d b = 2 ∧ (crossing c d a).length = 1 := by
  unfold boundarySize at cut
  have h : rimCut c a ≠ 0 := by
    intro he
    obtain ⟨x,hx⟩ := uniform_of_zero he
    have := small_if_uniform (d:=d) hp hx
    have := big (!x)
    omega
  have k : rimCut d b ≠ 0 := by
    intro he
    obtain ⟨x,hx⟩ := uniform_of_zero he
    have v := small_if_uniform (d:=c) hp.symm hx
    have sw : crossing d c b = crossing c d b := by
      have symm : (fun i => d i != c i) = (fun i => c i != d i) := by
        funext i; cases d i <;> cases c i <;> rfl
      unfold crossing; rw [symm]
    rw [sw,show (crossing c d b).length = (crossing c d a).length from
      (hp.symm.filter _).length_eq] at v
    have := big (!x)
    unfold shoreSize at *
    omega
  have := rim_even c a
  have := rim_even d b
  omega

theorem in_first {a u v : List ℕ} {c : ℕ → Bool} {x : Bool}
    (h : Arcs c x a u v) (i : ℕ) : i ∈ u ↔ i ∈ a ∧ c i = x := by
  rw [h.perm.mem_iff,List.mem_append]
  have := h.first i
  have := h.second i
  cases x <;> grind

theorem in_second {a u v : List ℕ} {c : ℕ → Bool} {x : Bool}
    (h : Arcs c x a u v) (i : ℕ) : i ∈ v ↔ i ∈ a ∧ c i ≠ x := by
  rw [h.perm.mem_iff,List.mem_append]
  have := h.first i
  have := h.second i
  cases x <;> grind

theorem counts {a u v : List ℕ} {c : ℕ → Bool} {x : Bool}
    (h : Arcs c x a u v) :
    countSide c a x = u.length ∧ countSide c a (!x) = v.length := by
  have e (b : Bool) : countSide c a b =
      (u.filter (fun i => c i == b)).length + (v.filter (fun i => c i == b)).length := by
    unfold countSide
    rw [(h.perm.filter _).length_eq,List.filter_append,List.length_append]
  rw [e,e]
  have p := h.first
  have q := h.second
  unfold OneSide at p q
  have e1 : u.filter (fun i => c i == x) = u := List.filter_eq_self.mpr (by intro i hi; simp [p i hi])
  have e2 : v.filter (fun i => c i == (!x)) = v := List.filter_eq_self.mpr (by intro i hi; simp [q i hi])
  have e3 : u.filter (fun i => c i == (!x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi; rw [p i hi]; cases x <;> decide
  have e4 : v.filter (fun i => c i == x) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi; rw [q i hi]; cases x <;> decide
  simp [e1,e2,e3,e4]

theorem cut_perm {a b u v w y : List ℕ} {c d : ℕ → Bool} {x : Bool} {j : ℕ}
    (hp : a.Perm b) (ha : a.Nodup) (h : Arcs c x a u v) (k : Arcs d (!x) b w y)
    (hj : j ∈ a) (cj : c j = x) (dj : d j = (!x))
    (unique : ∀ i ∈ a, i ≠ j → c i = d i) : u.Perm (j :: y.reverse) := by
  have nd := List.nodup_append.mp (h.perm.nodup_iff.mp ha)
  have nb := List.nodup_append.mp (k.perm.nodup_iff.mp (hp.nodup_iff.mp ha))
  have jy : j ∉ y := fun hy => ((in_second k j).mp hy).2 dj
  have hn : (j :: y.reverse).Nodup := by simp [jy,nb.2.1]
  apply (List.perm_ext_iff_of_nodup nd.1 hn).mpr
  intro i
  rw [in_first h,List.mem_cons,List.mem_reverse,in_second k,← hp.mem_iff]
  have := unique i
  cases x <;> cases e : d i <;> grind

-- Conversely, normalize the single crossing spoke to label 0.
def label (j i : ℕ) := if i = j then 0 else i+1

def side (u y : List ℕ) (j : ℕ) (hp : u.Perm (j :: y.reverse)) (hu : u.Nodup) : Pole :=
  ⟨u.map (label j), y.reverse.map (label j), by
    have := hp.map (label j)
    rwa [List.map_cons, show label j j = 0 by simp [label]] at this,
   hu.map (by intro i l h; unfold label at h; split_ifs at h <;> omega)⟩

theorem side_size {u y j hp hu} : size (side u y j hp hu) = y.length := by
  simp [size,side]

theorem glue {a b u v w y : List ℕ} {c d : ℕ → Bool} {x : Bool} {j : ℕ}
    (h : Arcs c x a u v) (k : Arcs d (!x) b w y)
    (p : u.Perm (j :: y.reverse)) (q : w.Perm (j :: v.reverse)) (hu : u.Nodup) (hw : w.Nodup)
    (good : Joint (side u y j p hu) (side w v j q hw) false) :
    Colourable a b := by
  obtain ⟨r,⟨z,z0,h1,h2⟩,t,t0,h3,h4⟩ := good
  let Z (i : ℕ) : C := if i ∈ u then z (label j i) else t (label j i)
  have eu : u.map Z = u.map (z ∘ label j) := by
    apply List.map_congr_left; intro i hi; simp [Z,hi]
  have ev : v.map Z = v.map (t ∘ label j) := by
    apply List.map_congr_left
    intro i hi
    have ne := ((in_second h i).mp hi).2
    have notin : i ∉ u := fun h' => ne (((in_first h i).mp h').2)
    simp [Z,notin]
  have ey : y.map Z = y.map (z ∘ label j) := by
    apply List.map_congr_left
    intro i hi
    have mem : i ∈ u := p.mem_iff.mpr (by simp [hi])
    simp [Z,mem]
  have ew : w.map Z = w.map (t ∘ label j) := by
    apply List.map_congr_left
    intro i hi
    have := q.mem_iff.mp hi
    simp only [List.mem_cons,List.mem_reverse] at this
    rcases this with e|e
    · have eq : z 0 = t 0 := z0.trans t0.symm
      simp [Z,e,label,eq]
    · have ne := ((in_second h i).mp e).2
      have notin : i ∉ u := fun h' => ne (((in_first h i).mp h').2)
      simp [Z,notin]
  simp only [side,List.map_map,List.map_reverse, walk_reverse] at h1 h2 h3 h4
  refine ⟨Z,h.ring Z ?_,k.ring Z ?_⟩
  · rw [ring_append,eu,ev]
    exact ⟨r A,r B,h1,h4⟩
  · rw [ring_append,ew,ey]
    exact ⟨r D,r F,h3,h2⟩

/-- Two arbitrary cyclic orders of the same distinct spoke labels. For
*any vertex partition* count all cut edges. A smallest permutation snark
in the missing residue with a large unbalanced five-cut implies a smaller
permutation snark in the other residue still uncolourable on removal of
two consecutive vertices of its second cycle. -/
theorem five_cut (a b : List ℕ) (c d : ℕ → Bool) (graph : Rims a b)
    (res : a.length % 4 = 3) (snark : ¬ Colourable a b) (mi : FirstAt a.length)
    (cut : boundarySize a b c d = 5)
    (big : ∀ x, 9 ≤ shoreSize a b c d x)
    (neq : shoreSize a b c d true ≠ shoreSize a b c d false) :
    WitnessBelow a.length := by
  obtain ⟨_,ha,hp⟩ := graph
  obtain ⟨hc,hd,len⟩ := cut_shape hp cut big
  obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp len
  have key (i : ℕ) : (i ∈ a ∧ c i ≠ d i) ↔ i = j := by
    simpa [crossing] using (show i ∈ crossing c d a ↔ i = j by rw [hj]; simp)
  have ji := (key j).mpr rfl
  let x := c j
  have dj : d j = (!x) := by unfold x; cases e : c j <;> cases f : d j <;> grind
  have un (i) (hi : i ∈ a) (z : i ≠ j) : c i = d i := by
    exact Classical.byContradiction fun ne => z ((key i).mp ⟨hi,ne⟩)
  obtain ⟨u,v,h⟩ := arcs hc x
  obtain ⟨w,y,k⟩ := arcs hd (!x)
  have p := cut_perm hp ha h k ji.1 rfl dj un
  have q := cut_perm hp.symm (hp.nodup_iff.mp ha) k (by simpa using h : Arcs c (!(!x)) a u v)
    (hp.mem_iff.mp ji.1) dj (by simp [x]) (fun i hi z => (un i (hp.mem_iff.mpr hi) z).symm)
  have hu := (List.nodup_append.mp (h.perm.nodup_iff.mp ha)).1
  have hw := (List.nodup_append.mp (k.perm.nodup_iff.mp (hp.nodup_iff.mp ha))).1
  let P := side u y j p hu
  let Q := side w v j q hw
  have up : u.length = y.length + 1 := by simpa using p.length_eq
  have wq : w.length = v.length + 1 := by simpa using q.length_eq
  have sp : size P = y.length := side_size
  have sq : size Q = v.length := side_size
  have n : size P + size Q + 1 = a.length := by
    have := h.perm.length_eq
    rw [List.length_append] at this
    omega
  have left : shoreSize a b c d x = 2 * size P + 1 := by
    have e := (counts k).2
    rw [Bool.not_not] at e
    unfold shoreSize
    rw [(counts h).1,e]; omega
  have right : shoreSize a b c d (!x) = 2 * size Q + 1 := by
    unfold shoreSize
    rw [(counts h).2,(counts k).1]; omega
  have l := big x
  have r := big (!x)
  have ne : shoreSize a b c d x ≠ shoreSize a b c d (!x) := by
    cases x <;> first | exact neq | exact Ne.symm neq
  apply witness_of_smaller
  rw [← n]
  exact unbalanced_five_cut P Q (by omega) (by omega) (by omega) (by omega)
    (fun col => snark (glue h k p q hu hw col)) (by rw [n]; exact minimum_of_first mi)

/-! ### Uncrossing

For this corollary we take as explicit inputs the size lower bound and
the boundary lower bound on large sets (see the last section of PROOF).
Neither is used in the theorem above. -/

abbrev Part := ℕ → Bool
def both (c e : Part) : Part := fun i => c i && e i
def either (c e : Part) : Part := fun i => c i || e i
def other (c : Part) : Part := fun i => !c i

theorem sub_step : ∀ x y v w : Bool,
    step (x && v) (y && w) + step (x || v) (y || w) ≤ step x y + step v w := by
  decide

theorem sub_rim (a : List ℕ) (c e : Part) :
    rimCut (both c e) a + rimCut (either c e) a ≤ rimCut c a + rimCut e a := by
  have aux (l : List ℕ) (x y v w : Bool) :
      travel (both c e) (x && v) (y && w) l + travel (either c e) (x || v) (y || w) l ≤
      travel c x y l + travel e v w l := by
    induction l generalizing x v with
    | nil => exact sub_step x y v w
    | cons i l ih =>
      have := sub_step x (c i) v (e i)
      have := ih (c i) (e i)
      simp only [travel,both,either] at *
      omega
  cases a with
  | nil => exact Nat.le_refl _
  | cons i l => exact aux l (c i) (c i) (e i) (e i)

theorem sub_spoke (a : List ℕ) (c d e f : Part) :
    (crossing (both c e) (both d f) a).length + (crossing (either c e) (either d f) a).length ≤
    (crossing c d a).length + (crossing e f a).length := by
  have aux (i : ℕ) (l : List ℕ) (u v : Part) :
      (crossing u v (i :: l)).length = step (u i) (v i) + (crossing u v l).length := by
    cases h : u i <;> cases k : v i <;> simp [crossing,step,h,k,Nat.add_comm]
  induction a with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    simp only [aux]
    have := sub_step (c i) (d i) (e i) (f i)
    unfold both either at *
    omega

theorem complement_size (a : List ℕ) (c : Part) :
    countSide c a true + countSide c a false = a.length ∧
    countSide (other c) a true = countSide c a false := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    cases h : c i <;> simp [countSide,other,h] at * <;> omega

theorem complement_rim (a : List ℕ) (c : Part) : rimCut (other c) a = rimCut c a := by
  have aux (l : List ℕ) (x y : Bool) : travel (other c) (!x) (!y) l = travel c x y l := by
    induction l generalizing x with
    | nil => cases x <;> cases y <;> rfl
    | cons i l ih =>
      have s : step (!x) (!(c i)) = step x (c i) := by cases x <;> cases c i <;> rfl
      rw [travel,travel]
      exact congrArg₂ Nat.add s (ih (c i))
  cases a with
  | nil => rfl
  | cons i l => exact aux l (c i) (c i)

theorem complement_cut (a b : List ℕ) (c d : Part) :
    boundarySize a b (other c) (other d) = boundarySize a b c d := by
  have eq : (fun i => other c i != other d i) = (fun i => c i != d i) := by
    funext i; unfold other; cases c i <;> cases d i <;> rfl
  rw [boundarySize,boundarySize,complement_rim,complement_rim,crossing,crossing,eq]

theorem overlap (a : List ℕ) (c e : Part) :
    countSide (both c e) a true + countSide (either c e) a true =
      countSide c a true + countSide e a true ∧
    countSide (both c e) a true + countSide (both c (other e)) a true = countSide c a true ∧
    countSide (both c e) a true ≤ countSide e a true ∧
    (countSide (both c e) a true = countSide c a true →
     countSide (both c e) a true = countSide e a true → ∀ i ∈ a, c i = e i) := by
  induction a with
  | nil => simp [countSide]
  | cons i l ih =>
    cases h : c i <;> cases k : e i <;>
      simp [countSide,both,either,other,h,k] at * <;> grind

def Large (a b : List ℕ) (c d : Part) :=
  boundarySize a b c d = 5 ∧ ∀ x, 9 ≤ shoreSize a b c d x

theorem unique_cut (a b : List ℕ) (c d e f : Part) (graph : Rims a b)
    (res : a.length % 4 = 3) (snark : ¬ Colourable a b) (mi : FirstAt a.length)
    (order : 17 ≤ a.length)
    (conn : ∀ u v, (∀ x, 9 ≤ shoreSize a b u v x) → 5 ≤ boundarySize a b u v)
    (critical : ¬ WitnessBelow a.length) (X : Large a b c d) (Y : Large a b e f) :
    ((∀ i ∈ a, c i = e i) ∧ (∀ i ∈ b, d i = f i)) ∨
    ((∀ i ∈ a, c i = !e i) ∧ (∀ i ∈ b, d i = !f i)) := by
  have len := graph.2.2.length_eq
  have total (u v : Part) :
      shoreSize a b u v true + shoreSize a b u v false = 2 * a.length := by
    have := (complement_size a u).1
    have := (complement_size b v).1
    unfold shoreSize
    omega
  have half (u v : Part) (h : Large a b u v) : shoreSize a b u v true = a.length := by
    have := total u v
    by_cases z : shoreSize a b u v true = shoreSize a b u v false
    · omega
    exact False.elim (critical (five_cut a b u v graph res snark mi h.1 h.2 z))
  have p := half c d X
  have q := half e f Y
  have agree (u v : Part) (h : Large a b u v)
      (enough : 9 ≤ shoreSize a b (both c u) (both d v) true) :
      (∀ i ∈ a, c i = u i) ∧ (∀ i ∈ b, d i = v i) := by
    have r := half u v h
    obtain ⟨o1,z1,l1,k1⟩ := overlap a c u
    obtain ⟨o2,z2,l2,k2⟩ := overlap b d v
    have := total (both c u) (both d v)
    have := total (either c u) (either d v)
    have big : ∀ x, 9 ≤ shoreSize a b (both c u) (both d v) x := by
      unfold shoreSize at *
      intro x; cases x <;> omega
    have big' : ∀ x, 9 ≤ shoreSize a b (either c u) (either d v) x := by
      unfold shoreSize at *
      intro x; cases x <;> omega
    have cut : boundarySize a b (both c u) (both d v) = 5 := by
      have := conn _ _ big
      have := conn _ _ big'
      have := X.1
      have := h.1
      have := sub_rim a c u
      have := sub_rim b d v
      have := sub_spoke a c d u v
      unfold boundarySize at *
      omega
    have eq := half _ _ ⟨cut,big⟩
    unfold shoreSize at *
    exact ⟨k1 (by omega) (by omega),k2 (by omega) (by omega)⟩
  by_cases enough : 9 ≤ shoreSize a b (both c e) (both d f) true
  · exact Or.inl (agree e f Y enough)
  right
  have rev : Large a b (other e) (other f) := by
    refine ⟨by rw [complement_cut]; exact Y.1,?_⟩
    have := total (other e) (other f)
    have := total e f
    have := (complement_size a e).2
    have := (complement_size b f).2
    unfold shoreSize at *
    intro x; cases x <;> omega
  refine agree (other e) (other f) rev ?_
  have := (overlap a c e).2.1
  have := (overlap b d f).2.1
  unfold shoreSize at *
  omega

end PermutationSnark
