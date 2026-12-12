import Conjectures.QFanoPacking.Polarity
noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]

/-! Quotient incidence, working with inverse images of subspaces throughout. -/
def fiber (R P : Space E) := vs P \ vs R
def points (R U : Space E) := univ.filter (fun P : Space E => R ≤ P ∧ d P = d R + 1 ∧ P ≤ U)
def on (D : Finset (Space E)) (P : Space E) := D.filter (P ≤ ·)

variable {R P Q U F A B C : Space E} {x : E} {D : Finset (Space E)} {b : Form E}
@[simp] lemma mf : x ∈ fiber R P ↔ x ∈ P ∧ x ∉ R := by simp [fiber]
@[simp] lemma mq : P ∈ points R U ↔ R ≤ P ∧ d P = d R + 1 ∧ P ≤ U := by simp [points]
@[simp] lemma mon : U ∈ on D P ↔ U ∈ D ∧ P ≤ U := mem_filter
lemma cf (u : R ≤ U) : #(fiber R U) = 2^d U - 2^d R := by
  rw [fiber,card_sdiff_of_subset (fun _ hx => mv.mpr (u (mv.mp hx))),cv,cv]

lemma project (p : P ∈ points R F) (h : x ∈ fiber R P) : R ⊔ pt x = P := by
  obtain ⟨r,e,_⟩ := mq.mp p
  obtain ⟨m,n⟩ := mf.mp h
  exact de (sup_le r (ptl m)) (by rw [plus n,e])
lemma fiber_ct (p : P ∈ points R F) : #(fiber R P) = 2^d R := by
  rw [cf (mq.mp p).1,(mq.mp p).2.1,pow_succ]; omega
lemma proj (u : R ≤ U) (x : E) (h : x ∈ fiber R U) : R ⊔ pt x ∈ points R U := by
  obtain ⟨m,n⟩ := mf.mp h
  exact mq.mpr ⟨le_sup_left,plus n,sup_le u (ptl m)⟩

lemma uniq {α : Type*} {s : Finset α} {p : α → Prop} :
    cnt s p = 1 ↔ ∃! a, a ∈ s ∧ p a := by
  constructor
  · intro h
    obtain ⟨x,u,v⟩ := cpos.mp (show 0 < cnt s p by omega)
    exact ⟨x,⟨u,v⟩,fun y r => cle.mp h.le y r.1 r.2 x u v⟩
  · rintro ⟨x,⟨u,v⟩,w⟩
    exact le_antisymm (cle.mpr fun y i j z l m => (w _ ⟨i,j⟩).trans (w _ ⟨l,m⟩).symm)
      (cpos.mpr ⟨x,u,v⟩)

lemma fiber_sum (u : R ≤ U) (s : Finset E) (m : s ⊆ fiber R U) :
    ∑ P ∈ points R U, cnt s (· ∈ P) = #s := by
  rw [← flip s (points R U) (fun x P => x ∈ P)]
  have w : ∀ x ∈ s, cnt (points R U) (x ∈ ·) = 1 := by
    intro x hx
    refine uniq.mpr ⟨_,⟨proj u x (m hx),(le_sup_right : pt x ≤ R ⊔ pt x) (self x)⟩,?_⟩
    rintro P ⟨p,h⟩
    exact (project p (mf.mpr ⟨h,(mf.mp (m hx)).2⟩)).symm
  rw [se w,mul_one]

lemma inter_count (R A B : Space E) : cnt (fiber R A) (· ∈ B) = #(fiber R (A ⊓ B)) := by
  rw [cnt]; congr 1; ext; simp; tauto
lemma cq (u : R ≤ U) {i : ℕ} (e : d U = d R + i) : #(points R U) = 2^i-1 := by
  have t := fiber_sum u _ (Subset.refl (fiber R U))
  have w : ∀ P ∈ points R U, cnt (fiber R U) (· ∈ P) = 2^d R := by
    intro P p
    rw [inter_count,inf_eq_right.mpr (mq.mp p).2.2, fiber_ct p]
  rw [se w,cf u,e,pow_add,mul_comm (2^d R),← Nat.sub_one_mul] at t
  exact Nat.eq_of_mul_eq_mul_right (by positivity) t

lemma qmono (h : A ≤ B) : points R A ⊆ points R B := by
  intro P p
  exact mq.mpr ⟨(mq.mp p).1,(mq.mp p).2.1,(mq.mp p).2.2.trans h⟩
lemma join_dim (p : P ∈ points R F) (a : R ≤ A) (n : ¬P ≤ A) :
    d (A ⊔ P) = d A + 1 := by
  obtain ⟨u,e,_⟩ := mq.mp p
  have := dm (le_inf a u)
  have := strict (inf_le_right : A ⊓ P ≤ P) (fun w => n (inf_eq_right.mp w))
  have := df A P; omega
lemma join2 (p : P ∈ points R F) (q : Q ∈ points R F) (n : P ≠ Q) :
    d (P ⊔ Q) = d R + 2 := by
  have h : ¬ Q ≤ P := fun u => n (de u (by rw [(mq.mp p).2.1,(mq.mp q).2.1])).symm
  rw [join_dim q (mq.mp p).1 h,(mq.mp p).2.1]
lemma tie (p : P ∈ points R F) (q : Q ∈ points R F) (n : P ≠ Q)
    (u : P ≤ U) (v : Q ≤ U) (e : d U = d R+2) : P ⊔ Q = U :=
  de (sup_le u v) (by rw [join2 p q n,e])

structure Quad (b : Form E) (R F : Space E) : Prop where
  alt : Alt b F
  rad : orth b F F = R
  dim : d F = d R + 4

def node (b : Form E) (R F : Space E) (U : Space E) :=
  R ≤ U ∧ U ≤ F ∧ d U = d R + 2 ∧ TI b U

namespace Quad
variable (w : Quad b R F)
include w
lemma sub : R ≤ F := w.rad ▸ (inf_le_left : orth b F F ≤ F)
lemma vanish (hx : x ∈ R) : ∀ y ∈ F, b x y = 0 :=
  (mo.mp (w.rad.symm ▸ hx : x ∈ orth b F F)).2
lemma self_perp (t : TI b A) (a : A ≤ F) (e : d A = d R + 2) :
    orth b F A = A := by
  obtain ⟨B,h,_,_,r,g⟩ := w.alt.lagrange a t
  rw [w.rad,w.dim] at g
  rwa [← de h (by omega)] at r
lemma of_ti (t : TI b A) (a : A ≤ F) (e : d A = d R + 2) :
    node b R F A := by
  refine ⟨?_,a,e,t⟩
  intro x h
  rw [← w.self_perp t a e]
  exact mo.mpr ⟨w.sub h,fun _ hy => w.vanish h _ (a hy)⟩
lemma edge_ti (p : P ∈ points R F) : TI b P := by
  obtain ⟨x,h⟩ := card_pos.mp (show 0 < #(fiber R P) by rw [fiber_ct p]; positivity)
  have m := (mq.mp p).2.2 (mf.mp h).1
  have r : x ∈ orth b F R := mo.mpr ⟨m,fun y hy => by rw [w.alt.sym m (w.sub hy),w.vanish hy _ m]⟩
  rw [← project p h]
  exact w.alt.extend w.sub (fun _ hx _ hy => w.vanish hx _ (w.sub hy)) r
lemma perp (p : P ∈ points R F) :
    d (orth b F P) = d R + 3 := by
  have l := w.alt.dim le_rfl (mq.mp p).2.2
  have r : orth b P F = R := by
    refine le_antisymm ?_ (fun _ hx => mo.mpr ⟨(mq.mp p).1 hx,w.vanish hx⟩)
    intro x h
    rw [← w.rad]
    exact mo.mpr ⟨(mq.mp p).2.2 (mo.mp h).1,(mo.mp h).2⟩
  rw [r,w.dim,(mq.mp p).2.1] at l; omega

lemma degree (p : P ∈ points R F) :
    #{L : Space E | node b R F L ∧ P ≤ L} = 3 := by
  let T := univ.filter (fun L => node b R F L ∧ P ≤ L)
  let M := orth b F P
  have u : P ≤ M := fun _ hx => mo.mpr ⟨(mq.mp p).2.2 hx,fun _ hy => w.edge_ti p hx hy⟩
  have c := flip (fiber P M) T (fun x L => x ∈ L)
  have i : ∀ x ∈ fiber P M, cnt T (x ∈ ·) = 1 := by
    intro x hx
    obtain ⟨m,n⟩ := mf.mp hx
    have e : d (P ⊔ pt x) = d R+2 := by rw [plus n,(mq.mp p).2.1]
    have t := w.of_ti (w.alt.extend (mq.mp p).2.2 (w.edge_ti p) m)
      (sup_le (mq.mp p).2.2 (ptl (mo.mp m).1)) e
    refine uniq.mpr ⟨_,⟨mem_filter.mpr ⟨mem_univ _,t,le_sup_left⟩,
      (le_sup_right : pt x ≤ P ⊔ pt x) (self x)⟩,?_⟩
    rintro L ⟨v,j⟩
    obtain ⟨l,a⟩ := (mem_filter.mp v).2
    exact (de (sup_le a (ptl j)) (by rw [e,l.2.2.1])).symm
  have j : ∀ L ∈ T, cnt (fiber P M) (· ∈ L) = 2^d P := by
    intro L v
    obtain ⟨l,a⟩ := (mem_filter.mp v).2
    have r : L ≤ M := fun _ h => mo.mpr ⟨l.2.1 h,fun _ hy => l.2.2.2 h (a hy)⟩
    rw [inter_count, inf_eq_right.mpr r,cf a,l.2.2.1,(mq.mp p).2.1,pow_succ _ (d R+1)]
    omega
  rw [se i,se j,cf u,mul_one,show d M = _ from w.perp p,(mq.mp p).2.1,
    show d R + 3 = d R + 1 + 2 by omega,pow_add] at c
  change #T = 3
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^(d R+1) by positivity); omega
end Quad
end QFanoPacking
