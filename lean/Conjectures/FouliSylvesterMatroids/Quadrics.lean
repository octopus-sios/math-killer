import Conjectures.FouliSylvesterMatroids.Base
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace FouliSylvesterMatroids
noncomputable section
open MvPolynomial

abbrev S := MvPolynomial Point ℚ
abbrev var (i : Point) : S := X i

/-- Choose one squarefree monomial on each line; zero is represented by zero. -/
def ends : Row → Point × Point
  | .zeroProduct => (0,0)
  | .infinity => (8,9)
  | .secant x y => (Fin.ofNat 15 x, Fin.ofNat 15 y)

def pairRep (L : Row) : S :=
  if L = .zeroProduct then 0 else var (ends L).1 * var (ends L).2

theorem ends_spec : ∀ a b : Point, a ≠ b →
    let L := through a b
    L ≠ .zeroProduct ∧ (ends L).1 ≠ (ends L).2 ∧ through (ends L).1 (ends L).2 = L := by decide +kernel

def relation (a b : Point) := var a * var b - pairRep (through a b)

/-- Distinct nonzero straightening quadrics (one per square or nonstandard monomial). -/
abbrev Generator := {f : S // f ≠ 0 ∧ ∃ a b, f = relation a b}

abbrev F := Generator →₀ S

def differential : F →ₗ[S] S := Finsupp.linearCombination S (fun g : Generator => g.val)

@[simp] theorem differential_single (g : Generator) (p : S) :
    differential (Finsupp.single g p) = p * g.val :=
  Finsupp.linearCombination_single _ _ _

def linearTerms : Submodule ℚ F := Submodule.span ℚ
  {s | ∃ (i : Point) (g : Generator), s = Finsupp.single g (var i)}

def quadraticTerms : Submodule ℚ F := Submodule.span ℚ
  {s | ∃ (i j : Point) (g : Generator), s = Finsupp.single g (var i * var j)}

def cubicRels : Submodule ℚ S := linearTerms.map (differential.restrictScalars ℚ)
def quadrics : Ideal S := Ideal.span (Set.range (fun g : Generator => g.val))

theorem cubic_mem_ideal {p : S} (h : p ∈ cubicRels) : p ∈ quadrics := by
  obtain ⟨s,hs,rfl⟩ := h
  change differential s ∈ quadrics
  apply Submodule.span_induction (s := {s : F | ∃ (i : Point) (g : Generator),
    s = Finsupp.single g (var i)}) (p := fun s _ => differential s ∈ quadrics) _ _ _ _ hs
  · rintro _ ⟨i,g,rfl⟩; rw [differential_single]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g,rfl⟩)
  · simp
  · intro x y _ _ hx hy; simpa using quadrics.add_mem hx hy
  · intro q s _ h; rw [← LinearMap.restrictScalars_apply ℚ differential, map_smul]
    exact (quadrics.restrictScalars ℚ).smul_mem q h

private theorem multiple_mem (a b i : Point) : var i * relation a b ∈ cubicRels := by
  classical
  by_cases h : relation a b = 0
  · simp [h]
  let g : Generator := ⟨relation a b,h,a,b,rfl⟩
  exact ⟨Finsupp.single g (var i),Submodule.subset_span ⟨i,g,rfl⟩,differential_single g _⟩

private abbrev C := S ⧸ cubicRels
private def cube (a b c : Point) : C := cubicRels.mkQ (var a * var b * var c)

private theorem cube_move {a b x y : Point} (h : through a b = through x y) (c : Point) :
    cube a b c = cube x y c := by
  apply (Submodule.Quotient.eq cubicRels).mpr
  have hh := cubicRels.sub_mem (multiple_mem a b c) (multiple_mem x y c)
  unfold relation at hh
  rw [h] at hh
  convert hh using 1 <;> ring

private theorem cube_square (a c : Point) : cube a a c = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  simpa [relation, through, pairRep, mul_comm (var c)] using multiple_mem a a c

private abbrev Tri := Point × Point × Point

private def sorted (a b c : Point) : Tri :=
  if a ≤ b then
    if b ≤ c then (a,b,c) else if a ≤ c then (a,c,b) else (c,a,b)
  else if a ≤ c then (b,a,c) else if b ≤ c then (b,c,a) else (c,b,a)

private def cubic (t : Tri) := cube t.1 t.2.1 t.2.2

private theorem cubic_sorted (a b c : Point) : cubic (sorted a b c) = cube a b c := by
  unfold sorted
  split_ifs <;> simp only [cubic,cube] <;> congr 1 <;> ring

-- A step replaces one pair, then sorts. The unreplaced factor is chosen
-- by slot (0, 1 or 2). A repeated-factor triple is left unchanged.
private def plan (a b c : Point) : Nat × Point × Point :=
  if a = b ∨ b = c then (2,a,b)
  else if b.val < 8 then (2,a,Fin.ofNat 15 (7 + Nat.xor a.val b.val))
  else if 8 ≤ a.val then (0,a,if a = 8 then 9 else 8)
  else if a = 0 then (0,8,9)
  else
    let h : Point := Fin.ofNat 15 (7+a.val)
    if b = h then (2,0,h)
    else if c = h then (1,0,h)
    else (0,h,if h = 8 then 9 else 8)

private def orient (k : Nat) (a b c : Point) : Tri :=
  if k = 0 then (b,c,a) else if k = 1 then (a,c,b) else (a,b,c)

private theorem cubic_orient (n : Nat) (a b c : Point) : cubic (orient n a b c) = cube a b c := by
  unfold orient
  split_ifs <;> simp only [cubic,cube] <;> congr 1 <;> ring

private def next (t : Tri) : Tri :=
  let (a,b,c) := sorted t.1 t.2.1 t.2.2
  let (k,x,y) := plan a b c
  sorted x y (orient k a b c).2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem legal : ∀ a b c : Point, a ≤ b → b ≤ c →
    let m := plan a b c
    let t := orient m.1 a b c
    through t.1 t.2.1 = through m.2.1 m.2.2 := by decide +kernel

private theorem cubic_next (t : Tri) : cubic (next t) = cubic t := by
  rcases t with ⟨a,b,c⟩
  generalize h : sorted a b c = s
  rcases s with ⟨x,y,z⟩
  have hsort : x ≤ y ∧ y ≤ z := by
    have hh : ∀ i j k : Point, (sorted i j k).1 ≤ (sorted i j k).2.1 ∧
        (sorted i j k).2.1 ≤ (sorted i j k).2.2 := by decide +kernel
    simpa [h] using hh a b c
  have he := legal x y z hsort.1 hsort.2
  let p := plan x y z
  let o := orient p.1 x y z
  unfold next
  simp only [h]
  change cubic (sorted p.2.1 p.2.2 o.2.2) = cube a b c
  rw [cubic_sorted, ← cube_move he, ← cubic_sorted a b c, h]
  exact cubic_orient p.1 x y z

private def steps : Nat → Tri → Tri
  | 0,t => t
  | n+1,t => steps n (next t)

private theorem cubic_steps (n : Nat) (t : Tri) : cubic (steps n t) = cubic t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact (ih (next t)).trans (cubic_next t)

private def done (a b c : Point) : Prop :=
  let t := steps 5 (a,b,c)
  if outside (through a b) c = 0 then t.1 = t.2.1 ∨ t.2.1 = t.2.2
  else t = (0,8,9)
private instance (a b c : Point) : Decidable (done a b c) := by unfold done; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem finished : ∀ a b c : Point, done a b c := by decide +kernel

def topMon : S := var 0 * var 8 * var 9

private theorem cubic_repeated (t : Tri) (h : t.1 = t.2.1 ∨ t.2.1 = t.2.2) :
    cubic t = 0 := by
  rcases t with ⟨x,y,z⟩
  change x = y ∨ y = z at h
  rcases h with h | h
  · subst y; exact cube_square x z
  · subst z
    calc
      cube x y y = cube y y x := congrArg cubicRels.mkQ (by ring)
      _ = 0 := cube_square y x

/-- Every cubic straightens by *linear* multiples of the specified quadrics. -/
theorem straighten (a b c : Point) :
    var a * var b * var c - (if outside (through a b) c = 0 then 0 else topMon) ∈ cubicRels := by
  apply (Submodule.Quotient.eq cubicRels).mp
  change cubic (a,b,c) = cubicRels.mkQ _
  rw [← cubic_steps 5]
  have hd := finished a b c
  unfold done at hd
  by_cases h : outside (through a b) c = 0
  · rw [if_pos h, map_zero]
    exact cubic_repeated _ (by simpa only [if_pos h] using hd)
  · have ht : steps 5 (a,b,c) = (0,8,9) := by simpa only [if_neg h] using hd
    rw [ht,if_neg h]; rfl

end
end FouliSylvesterMatroids
