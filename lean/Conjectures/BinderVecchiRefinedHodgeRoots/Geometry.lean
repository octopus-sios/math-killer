import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A rank-four geometry without a line-packing hypothesis.
K has order p². Over the base K regarded as the graph x ↦ x^p, use
walls (above base lines), graphs with one new point at infinity, chimneys
(above a single base point, plus a new point) and triples with ≥ 2 new points. -/
namespace BinderVecchiRefinedHodgeRoots.Example
noncomputable section
open Classical Function Set
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Pt (K : Type) := (K × K) ⊕ K
abbrev ord {K : Type} (x y : K) : Pt K := .inl (x,y)
abbrev tip {K : Type} (c : K) : Pt K := .inr c

variable {K : Type} [Field K] (f : K →+* K)

def slope (x z : K) := (f z - f x) / (z-x)
def base (s t : K) : Set K := {x | f x = s*x + t}
def through (x z : K) : Set K := base f (slope f x z) (f x - slope f x z*x)
def wall (B : Set K) : Set (Pt K) := {u | ∃ x ∈ B, ∃ y, u = ord x y}
def graph (a b c : K) : Set (Pt K) :=
  {u | u = tip c ∨ ∃ x, u = ord x (a+b*x+c*f x)}
def stack (x c : K) : Set (Pt K) := {u | u = tip c ∨ ∃ y, u = ord x y}

inductive Plane : Set (Pt K) → Prop
| wallP (x z : K) (h : x ≠ z) : Plane (wall (through f x z))
| graphP (a b c : K) : Plane (graph f a b c)
| stackP (x c : K) : Plane (stack x c)
| two (x y c d : K) (h : c ≠ d) : Plane {ord x y, tip c, tip d}
| three (c d e : K) (h : c ≠ d) (i : c ≠ e) (j : d ≠ e) :
    Plane {tip c, tip d, tip e}

@[simp] theorem ord_wall (x y : K) (B : Set K) : ord x y ∈ wall B ↔ x ∈ B := by
  simp [wall, ord, and_assoc]
@[simp] theorem tip_wall (c : K) (B : Set K) : tip c ∉ wall B := by
  simp [wall, tip, ord]
@[simp] theorem ord_graph (x y a b c : K) :
    ord x y ∈ graph f a b c ↔ y = a+b*x+c*f x := by simp [graph, tip, ord]
@[simp] theorem tip_graph (d a b c : K) : tip d ∈ graph f a b c ↔ d = c := by
  simp [graph, tip, ord]
@[simp] theorem ord_stack (x y z c : K) : ord x y ∈ stack z c ↔ x = z := by
  simp [stack, tip, ord]
@[simp] theorem tip_stack (d z c : K) : tip d ∈ stack z c ↔ d = c := by
  simp [stack, tip, ord]

theorem on_through {x z : K} (h : x ≠ z) :
    x ∈ through f x z ∧ z ∈ through f x z := by
  simp only [through, base, mem_setOf_eq, slope]
  constructor <;> field_simp [sub_ne_zero.mpr h.symm] <;> ring

theorem base_unique {x z s t : K} (h : x ≠ z)
    (hx : x ∈ base f s t) (hz : z ∈ base f s t) :
    s = slope f x z ∧ t = f x - slope f x z*x := by
  change f x = _ at hx
  change f z = _ at hz
  have e : s = slope f x z := by
    unfold slope
    rw [eq_div_iff (sub_ne_zero.mpr h.symm)]
    linear_combination hx - hz
  exact ⟨e, by rw [← e, hx]; ring⟩

theorem through_unique {x z u v : K} (h : x ≠ z)
    (hx : x ∈ through f u v) (hz : z ∈ through f u v) :
    through f u v = through f x z := by
  obtain ⟨a,b⟩ := base_unique f h hx hz
  unfold through
  rw [b,a]

/-- A line of ordinary points with distinct abscissae. -/
def line (B : Set K) (a b : K) : Set (Pt K) := {u | ∃ x ∈ B, u = ord x (a+b*x)}
@[simp] theorem ord_line (x y : K) (B : Set K) (a b : K) :
    ord x y ∈ line B a b ↔ x ∈ B ∧ y = a+b*x := by simp [line, ord]
@[simp] theorem tip_line (c : K) (B : Set K) (a b : K) : tip c ∉ line B a b := by
  simp [line, tip, ord]

/-- Pencil with base locus the indicated line. -/
def sheet (s t a b c : K) := graph f (a-c*t) (b-c*s) c

theorem sheet_eq {s t a b x y c : K} :
    ord x y ∈ sheet f s t a b c ↔ y-(a+b*x) = c*(f x-(s*x+t)) := by
  rw [sheet, ord_graph, ← sub_eq_zero, show
    y - (a-c*t+(b-c*s)*x+c*f x) = y-(a+b*x)-c*(f x-(s*x+t)) by ring, sub_eq_zero]

theorem pencil {x z : K} (h : x ≠ z) (a b : K) (H : Set (Pt K))
    (hH : Plane f H) (hx : ord x (a+b*x) ∈ H) (hz : ord z (a+b*z) ∈ H) :
    H = wall (through f x z) ∨ ∃ c, H =
      sheet f (slope f x z) (f x - slope f x z*x) a b c := by
  cases hH with
  | wallP u v _ => exact .inl (congrArg wall (through_unique f h
      ((ord_wall ..).mp hx) ((ord_wall ..).mp hz)))
  | graphP A B c =>
    rw [ord_graph] at hx hz
    right
    refine ⟨c, ?_⟩
    have e : B = b-c*slope f x z := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h.symm)
      unfold slope
      field_simp [sub_ne_zero.mpr h.symm]
      linear_combination hx - hz
    have d : A = a-c*(f x-slope f x z*x) := by
      rw [e] at hx
      linear_combination -hx
    rw [d,e]; rfl
  | stackP u c => simp at hx hz; exact (h (hx.trans hz.symm)).elim
  | two | three => simp [ord,tip] at hx hz <;> grind

/-- All-or-unique trichotomy for triples, with a plane-independent
description of collinearity. -/
def AllOrOne {E : Type} (P : Set E → Prop) (u v w : E) :=
  (∀ H, P H → u ∈ H → v ∈ H → w ∈ H) ∨
    ∃! H, P H ∧ u ∈ H ∧ v ∈ H ∧ w ∈ H

theorem pencil_triple {x z : K} (h : x ≠ z) (a b : K) (w : Pt K) :
    AllOrOne (Plane f) (ord x (a+b*x)) (ord z (a+b*z)) w := by
  let s := slope f x z
  let t := f x - s*x
  obtain ⟨hx,hz⟩ := on_through f h
  have hs (c : K) : Plane f (sheet f s t a b c) ∧
      ord x (a+b*x) ∈ sheet f s t a b c ∧ ord z (a+b*z) ∈ sheet f s t a b c := by
    change f x = s*x+t at hx
    change f z = s*z+t at hz
    exact ⟨.graphP .., by rw [sheet_eq,hx]; simp, by rw [sheet_eq,hz]; simp⟩
  have hp := pencil f h a b
  rcases w with ⟨u,v⟩ | c
  · by_cases hu : u ∈ through f x z
    · have eu : f u = s*u+t := hu
      by_cases hv : v = a+b*u
      · left
        intro H p l r
        rcases hp H p l r with rfl | ⟨d,rfl⟩
        · exact (ord_wall ..).mpr hu
        · exact (sheet_eq f).mpr (by change v - _ = _ * (f u - (s*u+t)); rw [eu,hv]; simp)
      · right
        refine ⟨_, ⟨Plane.wallP x z h, (ord_wall ..).mpr hx,
          (ord_wall ..).mpr hz, (ord_wall ..).mpr hu⟩, ?_⟩
        rintro H ⟨p,l,r,m⟩
        rcases hp H p l r with e | ⟨d,rfl⟩
        · exact e
        have em : v-(a+b*u) = d*(f u-(s*u+t)) := (sheet_eq f).mp m
        rw [eu,sub_self,mul_zero] at em
        exact (hv (sub_eq_zero.mp em)).elim
    · have hn : f u-(s*u+t) ≠ 0 := sub_ne_zero.mpr hu
      let d := (v-(a+b*u))/(f u-(s*u+t))
      right
      refine ⟨sheet f s t a b d, ⟨(hs d).1,(hs d).2.1,(hs d).2.2,
        (sheet_eq f).mpr (div_mul_cancel₀ _ hn).symm⟩, ?_⟩
      rintro H ⟨p,l,r,m⟩
      rcases hp H p l r with rfl | ⟨e,rfl⟩
      · exact (hu ((ord_wall ..).mp m)).elim
      have he : e = d := (eq_div_iff hn).mpr ((sheet_eq f).mp m).symm
      rw [he]
  · right
    refine ⟨sheet f s t a b c, ⟨(hs c).1,(hs c).2.1,(hs c).2.2,
      (tip_graph ..).mpr rfl⟩, ?_⟩
    rintro H ⟨p,l,r,m⟩
    rcases hp H p l r with rfl | ⟨e,rfl⟩
    · exact (tip_wall _ _ m).elim
    rw [← (tip_graph ..).mp m]


theorem interp {x z : K} (h : x ≠ z) (y w : K) :
    ∃ a b, y = a + b*x ∧ w = a + b*z := by
  let b := (w-y)/(z-x)
  exact ⟨y-b*x,b,by ring, by
    have e : b*(z-x) = w-y := div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)
    linear_combination -e⟩

theorem vertical {x y w : K} (h : y ≠ w) (H : Set (Pt K)) (p : Plane f H)
    (l : ord x y ∈ H) (r : ord x w ∈ H) :
    (∃ u v, H = wall (through f u v) ∧ x ∈ through f u v) ∨ ∃ c, H = stack x c := by
  cases p with
  | wallP u v _ => exact .inl ⟨u,v,rfl,(ord_wall ..).mp l⟩
  | graphP => simp at l r; exact (h (l.trans r.symm)).elim
  | stackP u c => simp at l; exact .inr ⟨c, by rw [l]⟩
  | two | three => simp [ord,tip] at l r <;> grind

theorem two_tips {c d : K} (h : c ≠ d) (H : Set (Pt K)) (p : Plane f H)
    (l : tip c ∈ H) (r : tip d ∈ H) :
    ∃ w, H = {w,tip c,tip d} := by
  cases p with
  | wallP => simp at l
  | graphP | stackP => simp at l r; exact (h (l.trans r.symm)).elim
  | two x y _ _ _ =>
    refine ⟨ord x y, ?_⟩
    simp [ord,tip] at l r
    ext; simp [tip] <;> grind
  | three a b e _ _ _ =>
    simp [tip] at l r
    have alt : ∃ w, ({tip a,tip b,tip e} : Set (Pt K)) = {w,tip c,tip d} := by
      by_cases k : c = a ∨ d = a
      · by_cases m : c = b ∨ d = b
        · exact ⟨tip e,by ext; simp [tip] <;> grind⟩
        · exact ⟨tip b,by ext; simp [tip] <;> grind⟩
      · exact ⟨tip a,by ext; simp [tip] <;> grind⟩
    exact alt

theorem unique_tips {c d : K} (h : c ≠ d) {w : Pt K}
    (i : w ≠ tip c) (j : w ≠ tip d) :
    ∃! H, Plane f H ∧ tip c ∈ H ∧ tip d ∈ H ∧ w ∈ H := by
  have hp : Plane f {w,tip c,tip d} := by
    rcases w with ⟨x,y⟩ | e
    · exact .two _ _ _ _ h
    · exact .three _ _ _ (fun k => i (congrArg tip k)) (fun k => j (congrArg tip k)) h
  refine ⟨_,⟨hp, by simp, by simp, by simp⟩, ?_⟩
  rintro H ⟨p,l,r,m⟩
  obtain ⟨u,rfl⟩ := two_tips f h H p l r
  simp [i,j] at m
  rw [m]

theorem unique_tip {x y z w : K} (h : ord x y ≠ ord z w) (c : K) :
    ∃! H, Plane f H ∧ ord x y ∈ H ∧ ord z w ∈ H ∧ tip c ∈ H := by
  by_cases e : x = z
  · subst z
    refine ⟨_,⟨Plane.stackP x c,by simp,by simp,by simp⟩,?_⟩
    rintro H ⟨p,l,r,m⟩
    rcases vertical f (show y ≠ w by intro k; apply h; rw [k]) H p l r with
      ⟨u,v,rfl,_⟩ | ⟨d,rfl⟩
    · simp at m
    rw [← (tip_stack ..).mp m]
  obtain ⟨a,b,rfl,rfl⟩ := interp e y w
  rcases pencil_triple f e a b (tip c) with all | one
  · exact (tip_wall c _ (all _ (.wallP x z e) ((ord_wall ..).mpr (on_through f e).1)
      ((ord_wall ..).mpr (on_through f e).2))).elim
  exact one

theorem triple (u v w : Pt K) (h : u ≠ v) : AllOrOne (Plane f) u v w := by
  by_cases i : w = u
  · subst w; exact .inl (by intros; assumption)
  by_cases j : w = v
  · subst w; exact .inl (by intros; assumption)
  rcases u with ⟨x,y⟩ | a <;> rcases v with ⟨z,t⟩ | b <;> rcases w with ⟨k,l⟩ | c
  · by_cases e : x = z
    · subst z
      by_cases d : x = k
      · subst k
        left
        intro H p L R
        rcases vertical f (show y ≠ t by intro g; apply h; rw [g]) H p L R with
          ⟨u,v,rfl,m⟩ | ⟨c,rfl⟩
        · exact (ord_wall ..).mpr m
        · exact (ord_stack ..).mpr rfl
      obtain ⟨m,n⟩ := on_through f d
      right
      refine ⟨_,⟨Plane.wallP x k d, (ord_wall ..).mpr m,
        (ord_wall ..).mpr m, (ord_wall ..).mpr n⟩, ?_⟩
      rintro H ⟨p,L,R,M⟩
      rcases vertical f (show y ≠ t by intro g; apply h; rw [g]) H p L R with
        ⟨u,v,rfl,A⟩ | ⟨c,rfl⟩
      · rw [through_unique f d A ((ord_wall ..).mp M)]
      · exact (d ((ord_stack ..).mp M).symm).elim
    obtain ⟨A,B,rfl,rfl⟩ := interp e y t
    exact pencil_triple f e A B _
  · exact .inr (unique_tip f h c)
  · right; simpa only [and_assoc, and_left_comm, and_comm] using
      unique_tip f (show ord k l ≠ ord x y from i) b
  · right; simpa only [and_assoc, and_left_comm, and_comm] using
      unique_tips f (show c ≠ b from fun e => j (congrArg tip e))
        (w := ord x y) (by simp [tip,ord]) h
  · right; simpa only [and_assoc, and_left_comm, and_comm] using
      unique_tip f (show ord k l ≠ ord z t from j) a
  · right; simpa only [and_assoc, and_left_comm, and_comm] using
      unique_tips f (show c ≠ a from fun e => i (congrArg tip e))
        (w := ord z t) (Ne.symm j) (Ne.symm h)
  · exact .inr (unique_tips f (show a ≠ b from fun e => h (congrArg tip e)) i j)
  · exact .inr (unique_tips f (show a ≠ b from fun e => h (congrArg tip e)) i j)

theorem covered (u v : Pt K) : ∃ H, Plane f H ∧ u ∈ H ∧ v ∈ H := by
  rcases u with ⟨x,y⟩ | a <;> rcases v with ⟨z,t⟩ | b
  · by_cases d : x = z
    · subst z; exact ⟨_, .stackP x 0, (ord_stack ..).mpr rfl,(ord_stack ..).mpr rfl⟩
    exact ⟨_, .wallP x z d, (ord_wall ..).mpr (on_through f d).1,
      (ord_wall ..).mpr (on_through f d).2⟩
  · exact ⟨_, .stackP x b,(ord_stack ..).mpr rfl,(tip_stack ..).mpr rfl⟩
  · exact ⟨_, .stackP z a,(tip_stack ..).mpr rfl,(ord_stack ..).mpr rfl⟩
  · by_cases e : a = b
    · subst b; exact ⟨_, .stackP 0 a,(tip_stack ..).mpr rfl,(tip_stack ..).mpr rfl⟩
    exact ⟨_, .two 0 0 a b e,by simp [tip], by simp [tip]⟩

theorem proper {H : Set (Pt K)} (p : Plane f H) : H ≠ univ := by
  intro e
  have all (u : Pt K) : u ∈ H := by rw [e]; trivial
  cases p with
  | wallP => exact tip_wall 0 _ (all _)
  | graphP _ _ c => simpa using (tip_graph ..).mp (all (tip (c+1)))
  | stackP _ c => simpa using (tip_stack ..).mp (all (tip (c+1)))
  | two x y _ _ _ => simpa [tip,ord] using all (ord (x+1) y)
  | three => simpa [tip,ord] using all (ord 0 0)

def Large {E : Type} (P : Set E → Prop) (H : Set E) :=
  ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, ∀ T, P T → x ∈ T → y ∈ T → z ∈ T → T = H

theorem large {H : Set (Pt K)} (p : Plane f H) : Large (Plane f) H := by
  cases p with
  | wallP x z d =>
    obtain ⟨m,n⟩ := on_through f d
    refine ⟨ord x 0,by simp [m],ord x 1,by simp [m],ord z 0,by simp [n],?_⟩
    intro T P L R M
    rcases vertical f zero_ne_one T P L R with ⟨u,v,rfl,A⟩ | ⟨c,rfl⟩
    · rw [through_unique f d A ((ord_wall ..).mp M)]
    exact (d ((ord_stack ..).mp M).symm).elim
  | graphP a b c =>
    let g (x : K) := a+b*x+c*f x
    have e (x : K) : ord x (g x) ∈ graph f a b c := (ord_graph ..).mpr rfl
    have u := unique_tip f (show ord 0 (g 0) ≠ ord 1 (g 1) by simp [ord]) c
    exact ⟨_,e 0,_,e 1,tip c,by simp,fun _ q l r m => u.unique
      ⟨q,l,r,m⟩ ⟨.graphP ..,e 0,e 1,by simp⟩⟩
  | stackP x c =>
    have u := unique_tip f (show ord x 0 ≠ ord x 1 by simp [ord]) c
    exact ⟨ord x 0,by simp,ord x 1,by simp,tip c,by simp,
      fun _ q l r m => u.unique ⟨q,l,r,m⟩ ⟨.stackP ..,by simp,by simp,by simp⟩⟩
  | two x y c d h =>
    have u := unique_tips f h (w := ord x y) (by simp [ord,tip]) (by simp [ord,tip])
    exact ⟨tip c,by simp,tip d,by simp,ord x y,by simp,
      fun _ q l r m => u.unique ⟨q,l,r,m⟩ ⟨.two _ _ _ _ h,by simp,by simp,by simp⟩⟩
  | three c d e h i j =>
    have u := unique_tips f j (w := tip c) (by simp [tip,h]) (by simp [tip,i])
    exact ⟨tip d,by simp,tip e,by simp,tip c,by simp,
      fun _ q l r m => u.unique ⟨q,l,r,m⟩ ⟨.three _ _ _ h i j,by simp,by simp,by simp⟩⟩

end
end BinderVecchiRefinedHodgeRoots.Example
