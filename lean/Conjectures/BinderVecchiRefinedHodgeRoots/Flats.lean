import Conjectures.BinderVecchiRefinedHodgeRoots.Geometry

/-! Graded flat axioms for simple matroids on the full finite carrier.
The one-point extension must be least, not just minimal: so the covers of
a flat partition its complement. Together with grading this already gives
intersection closure (see meet below). -/
namespace BinderVecchiRefinedHodgeRoots.Example
noncomputable section
open Classical Function Set
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E : Type}

structure Flats (E : Type) (r : ℕ) where
  has : Set E → ℕ → Prop
  bot : has ∅ 0
  top : has univ r
  point : ∀ a, has {a} 1
  grade : ∀ {A B i j}, has A i → has B j → A ⊆ B → i < j ∨ i = j ∧ A = B
  span : ∀ {A i}, has A i → ∀ {a : E}, a ∉ A →
    ∃ B, has B (i+1) ∧ A ⊆ B ∧ a ∈ B ∧ ∀ {C k}, has C k → A ⊆ C → a ∈ C → B ⊆ C

variable {r : ℕ} (M : Flats E r)

def Flats.flat (A : Set E) := ∃ i, M.has A i
theorem Flats.bound {A : Set E} {i} (h : M.has A i) : i ≤ r :=
  (M.grade h M.top (subset_univ _)).elim le_of_lt (fun e => e.1.le)

theorem Flats.meet {A B : Set E} (h : M.flat A) (k : M.flat B) : M.flat (A ∩ B) := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,k⟩ := k
  suffices ∀ d n C, M.has C n → n + d = r → C ⊆ A ∩ B → M.flat (A ∩ B) from
    this r 0 _ M.bot (by simp) (empty_subset _)
  intro d
  induction d with
  | zero =>
    intro n C m e s
    have t := M.grade m M.top (subset_univ _)
    have hC : C = univ := t.resolve_left (by omega) |>.2
    exact ⟨n,by rw [← Subset.antisymm s (show A ∩ B ⊆ C by rw [hC]; exact subset_univ _)]; exact m⟩
  | succ d ih =>
    intro n C m e s
    by_cases sub : A ∩ B ⊆ C
    · exact ⟨n,by rw [Subset.antisymm sub s]; exact m⟩
    obtain ⟨x,hx,u⟩ := not_subset.mp sub
    obtain ⟨D,l,_,_,least⟩ := M.span m u
    exact ih _ D l (by omega) (subset_inter (least h (s.trans inter_subset_left) hx.1)
      (least k (s.trans inter_subset_right) hx.2))

variable (P : Set E → Prop)

def joinLine (x y : E) : Set E := {z | ∀ H, P H → x ∈ H → y ∈ H → z ∈ H}
theorem jl (x y : E) : x ∈ joinLine P x y := fun _ _ h _ => h
theorem jr (x y : E) : y ∈ joinLine P x y := fun _ _ _ h => h

def IsLine (L : Set E) := ∃ x y, x ≠ y ∧ L = joinLine P x y

inductive Layer : Set E → ℕ → Prop
| bot : Layer ∅ 0
| pt (x : E) : Layer {x} 1
| ln (x y : E) (h : x ≠ y) : Layer (joinLine P x y) 2
| pl {H : Set E} (h : P H) : Layer H 3
| top : Layer univ 4

structure Design : Prop where
  cover : ∀ x y, ∃ H, P H ∧ x ∈ H ∧ y ∈ H
  proper : ∀ {H}, P H → H ≠ univ
  large : ∀ {H}, P H → Large P H
  triple : ∀ x y z, x ≠ y → AllOrOne P x y z

variable {P} (D : Design P)

private theorem outside {A : Set E} (h : A ≠ univ) : ∃ x, x ∉ A := by
  by_contra! e
  exact h (univ_subset_iff.mp (fun x _ => e x))

include D
theorem apart {x y : E} (h : x ≠ y) {H} (p : P H) :
    ∃ T, P T ∧ x ∈ T ∧ y ∈ T ∧ T ≠ H := by
  obtain ⟨U,q,l,r⟩ := D.cover x y
  by_cases e : U = H
  · subst U
    obtain ⟨z,m⟩ := outside (D.proper p)
    rcases D.triple x y z h with a | b
    · exact (m (a H p l r)).elim
    obtain ⟨T,⟨t,i,j,k⟩,_⟩ := b
    exact ⟨T,t,i,j,fun g => m (g ▸ k)⟩
  exact ⟨U,q,l,r,e⟩

theorem line_rev {x y u v : E} (h : x ≠ y) (i : u ≠ v)
    (l : u ∈ joinLine P x y) (r' : v ∈ joinLine P x y) :
    joinLine P x y ⊆ joinLine P u v := by
  have back (w : E) (m : w ∈ joinLine P x y) : w ∈ joinLine P u v := by
    rcases D.triple u v w i with a | b
    · exact a
    obtain ⟨H,p,j,k⟩ := D.cover x y
    obtain ⟨T,t,A,B,N⟩ := apart D h p
    exact (N (b.unique ⟨t,l T t A B,r' T t A B,m T t A B⟩
      ⟨p,l H p j k,r' H p j k,m H p j k⟩)).elim
  exact fun _ m => back _ m

theorem not_plane_line {H} (p : P H) {x y : E} (h : x ≠ y) :
    ¬ H ⊆ joinLine P x y := by
  intro s
  obtain ⟨T,t,l,r',n⟩ := apart D h p
  obtain ⟨a,i,b,j,c,k,u⟩ := D.large p
  exact n (u T t (s i T t l r') (s j T t l r') (s k T t l r'))

theorem plane_grade {H B} {j} (p : P H) (q : Layer P B j) (s : H ⊆ B) :
    3 < j ∨ 3 = j ∧ H = B := by
  cases q with
  | top => exact .inl (by decide)
  | pl t =>
    obtain ⟨a,i,b,l,c,k,u⟩ := D.large p
    exact .inr ⟨rfl,(u _ t (s i) (s l) (s k)).symm⟩
  | ln _ _ h => exact (not_plane_line D p h s).elim
  | bot =>
    obtain ⟨a,i,_⟩ := D.large p
    exact False.elim (s i)
  | pt x =>
    obtain ⟨a,i,b,l,c,k,u⟩ := D.large p
    obtain ⟨y,m⟩ := outside (D.proper p)
    have h : x ≠ y := by
      have e : a = x := s i
      exact fun g => m ((e.trans g) ▸ i)
    exact (not_plane_line D p h (s.trans (singleton_subset_iff.mpr (jl P x y)))).elim

theorem layer_grade [Nonempty E] {A B i j} (p : Layer P A i) (q : Layer P B j) (s : A ⊆ B) :
    i < j ∨ i = j ∧ A = B := by
  cases p with
  | pl t => exact plane_grade D t q s
  | bot => cases q <;> simp
  | pt x =>
    have k := singleton_subset_iff.mp s
    cases q with
    | bot => exact False.elim k
    | pt y => exact .inr ⟨rfl,by rw [show x = y from k]⟩
    | ln | pl | top => exact .inl (by decide)
  | ln x y h =>
    have l := s (jl P x y)
    have m := s (jr P x y)
    cases q with
    | bot => exact l.elim
    | pt z => exact (h ((show x = z from l).trans (show y = z from m).symm)).elim
    | ln u v g => exact .inr ⟨rfl,Subset.antisymm s (line_rev D g h l m)⟩
    | pl | top => exact .inl (by decide)
  | top =>
    have e : B = univ := univ_subset_iff.mp s
    obtain ⟨x⟩ := ‹Nonempty E›
    obtain ⟨H,p,_⟩ := D.cover x x
    have g := plane_grade D p q (by rw [e]; exact subset_univ _)
    rcases g with g | ⟨_,rfl⟩
    · exact .inr ⟨by cases q <;> omega,e.symm⟩
    exact (D.proper p e).elim

omit D
def toFlats [Nonempty E] (D : Design P) : Flats E 4 where
  has := Layer P
  bot := .bot
  top := .top
  point := .pt
  grade := layer_grade D
  span := by
    intro A i p x h
    cases p with
    | bot => exact ⟨_, .pt x, empty_subset _, rfl, by intro C k l s a; exact singleton_subset_iff.mpr a⟩
    | top => exact (h trivial).elim
    | pt y =>
      have d : y ≠ x := (show x ≠ y from h).symm
      refine ⟨_,.ln y x d,singleton_subset_iff.mpr (jl P y x),jr P y x,?_⟩
      intro C k q s m
      have l := singleton_subset_iff.mp s
      cases q with
      | bot => exact False.elim m
      | pt z => exact (d ((show y = z from l).trans (show x = z from m).symm)).elim
      | ln u v g => exact fun _ w _ t a b => w _ t (l _ t a b) (m _ t a b)
      | pl t => exact fun _ w => w _ t l m
      | top => exact subset_univ _
    | ln u v g =>
      obtain ⟨H,⟨t,l,m,w⟩,uniq⟩ := (D.triple u v x g).resolve_left h
      refine ⟨_,.pl t,fun _ e => e _ t l m,w,?_⟩
      intro C k q s e
      rcases layer_grade D (.ln u v g) q s with lt | ⟨_,eq⟩
      · cases q with
        | pl a => exact (uniq _ ⟨a,s (jl P u v),s (jr P u v),e⟩).symm.subset
        | top => exact subset_univ _
        | _ => omega
      exact (h (eq.symm ▸ e)).elim
    | pl t =>
      refine ⟨_,.top,subset_univ _,trivial,?_⟩
      intro C k q s e
      rcases plane_grade D t q s with lt | ⟨_,eq⟩
      · cases q <;> first | omega | exact Subset.rfl
      exact (h (eq.symm ▸ e)).elim

variable {K : Type} [Field K] (f : K →+* K)

theorem design : Design (Plane f) :=
  ⟨covered f,proper f,large f,triple f⟩
def geo : Flats (Pt K) 4 := toFlats (design f)

end
end BinderVecchiRefinedHodgeRoots.Example
